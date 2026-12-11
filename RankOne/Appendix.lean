import Mathlib

/-! 附录 A。正交约束、加权配方和命题 4.2 的双向误差传递。 -/
namespace RankOne.Appendix

open scoped BigOperators Matrix

/-- 附录 A 第 1 步 (a)。把反对称矩阵加到单位阵上，列 Gram 矩阵多出一个平方项。 -/
theorem skew_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : S.transpose = -S) :
    (1 + S).transpose * (1 + S) = 1 + S.transpose * S := by
  simp only [Matrix.transpose_add, Matrix.transpose_one, add_mul, mul_add, one_mul, mul_one]
  rw [hS]
  abel

/-- 附录 A 读法提示。若 R=S 且 I+R 正交，则反对称矩阵 S 必为零。 -/
theorem skew_increment_orthogonal_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : S.transpose = -S) :
    (1 + S).transpose * (1 + S) = 1 ↔ S = 0 := by
  constructor
  · intro h
    rw [skew_gram S hS] at h
    have hz : S.transpose * S = 0 := add_left_cancel
      (show 1 + S.transpose * S = 1 + 0 by simpa using h)
    ext i j
    have hj := congrArg (fun A : Matrix ι ι ℝ => A j j) hz
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hj
    have hij : S i j * S i j ≤ ∑ k, S k j * S k j :=
      Finset.single_le_sum (fun k _ => mul_self_nonneg (S k j)) (Finset.mem_univ i)
    change S i j = 0
    rw [hj] at hij
    exact (mul_eq_zero.mp (le_antisymm hij (mul_self_nonneg _))).elim id id
  · rintro rfl
    simp

/-- 附录 A 第 1 步 (a) (1)。在行、列平方和均为一时，主迹项之差等于加权交换子平方和的一半。 -/
theorem commutator_penalty {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (v : Matrix ι ι ℝ)
    (hrow : ∀ i, ∑ j, (v i j)^2 = 1) (hcol : ∀ j, ∑ i, (v i j)^2 = 1) :
    (∑ i, (d i)^2) - (∑ i, ∑ j, d i * d j * (v i j)^2) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, (d i - d j)^2 * (v i j)^2 := by
  classical
  have row : (∑ i, ∑ j, (d i)^2 * (v i j)^2) = ∑ i, (d i)^2 := by
    simp_rw [← Finset.mul_sum, hrow, mul_one]
  have col : (∑ i, ∑ j, (d j)^2 * (v i j)^2) = ∑ j, (d j)^2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hcol, mul_one]
  have term (i j : ι) : (d i - d j)^2 * (v i j)^2 =
      (d i)^2 * (v i j)^2 + (d j)^2 * (v i j)^2 -
        2 * (d i * d j * (v i j)^2) := by ring
  have expand : (∑ i, ∑ j, (d i - d j)^2 * (v i j)^2) =
      (∑ i, ∑ j, (d i)^2 * (v i j)^2) + (∑ i, ∑ j, (d j)^2 * (v i j)^2) -
        2 * (∑ i, ∑ j, d i * d j * (v i j)^2) := by
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [expand, row, col]
  ring

/-- 附录 A 第 1 步 (a) (1)。对真正的正交矩阵 V，主迹项与对角基准的差等于交换子的加权平方和。 -/
theorem diagonal_trace_penalty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (V : Matrix ι ι ℝ) (hV : V.transpose * V = 1) :
    ((Matrix.diagonal d)^2).trace -
      (Matrix.diagonal d * V * Matrix.diagonal d * V.transpose).trace =
      (1 / 2 : ℝ) * ∑ i, ∑ j, (d i - d j)^2 * (V i j)^2 := by
  classical
  have hr : V * V.transpose = 1 := Matrix.mul_eq_one_comm.mp hV
  have rows (i : ι) : ∑ j, (V i j)^2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two]
      using congrArg (fun A : Matrix ι ι ℝ => A i i) hr
  have cols (j : ι) : ∑ i, (V i j)^2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two]
      using congrArg (fun A : Matrix ι ι ℝ => A j j) hV
  have hdiag : ((Matrix.diagonal d)^2).trace = ∑ i, (d i)^2 := by
    change (∑ i, ((Matrix.diagonal d)^2) i i) = _
    simp [pow_two, Matrix.diagonal_mul_diagonal]
  have htrace : (Matrix.diagonal d * V * Matrix.diagonal d * V.transpose).trace =
      ∑ i, ∑ j, d i * d j * (V i j)^2 := by
    change (∑ i, (Matrix.diagonal d * V * Matrix.diagonal d * V.transpose) i i) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
    ring
  rw [hdiag, htrace]
  exact commutator_penalty d V rows cols

/-- 附录 A 第 1 步 (a) (3)。按非对角块的所有元素求和，加权惩罚与线性项可以精确配方。 -/
theorem complete_penalty {ι : Type*} (s : Finset ι)
    (w r z g : ι → ℝ) (hg : ∀ i ∈ s, g i = -w i * z i) :
    (∑ i ∈ s, w i * (r i - z i)^2 / 2) =
      (∑ i ∈ s, w i * (r i)^2 / 2) + (∑ i ∈ s, g i * r i) +
        (∑ i ∈ s, w i * (z i)^2 / 2) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hg i hi]
  ring

/-- 附录 A 第 1 步 (b)。相对误差至多 η pen(R) 时，配方损失至多 2η pen(S)。 -/
theorem lower_penalty (fY fQ penS penR penDiff ω η : ℝ)
    (hId : fY - fQ + penS = penDiff + ω) (hω : |ω| ≤ η * penR)
    (hsplit : penR ≤ 2 * penDiff + 2 * penS)
    (hη : 0 ≤ η) (hhalf : η ≤ 1/2) (hdiff : 0 ≤ penDiff) :
    fQ - penS - 2 * η * penS ≤ fY := by
  have he := (abs_le.mp hω).1
  have hp := mul_le_mul_of_nonneg_left hsplit hη
  have hd := mul_nonneg (show 0 ≤ 1 - 2 * η by linarith) hdiff
  linarith

/-- 附录 A 第 1 步 (c)。以原文 S/2 作 X，给定 I−X 的右逆，Cayley 构造得到正交矩阵。 -/
theorem cayley_orthogonal_of_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X W : Matrix ι ι ℝ) (hX : X.transpose = -X) (hinv : (1 - X) * W = 1) :
    ((1 + X) * W).transpose * ((1 + X) * W) = 1 := by
  have hn : (-X).transpose = -(-X) := by simp [hX]
  have gram : (1 + X).transpose * (1 + X) = (1 - X).transpose * (1 - X) := by
    rw [sub_eq_add_neg, skew_gram X hX, skew_gram (-X) hn]
    simp
  calc
    _ = W.transpose * ((1 + X).transpose * (1 + X)) * W := by
      simp only [Matrix.transpose_mul, mul_assoc]
    _ = W.transpose * ((1 - X).transpose * (1 - X)) * W := by rw [gram]
    _ = ((1 - X) * W).transpose * ((1 - X) * W) := by
      simp only [Matrix.transpose_mul, mul_assoc]
    _ = 1 := by rw [hinv]; simp

/-- 附录 A 第 1 步 (c)。反对称 X 使 I−X 具有真正的矩阵右逆。 -/
theorem cayley_inverse_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) (hX : X.transpose = -X) :
    (1 - X) * (1 - X)⁻¹ = 1 := by
  have hn : (-X).transpose = -(-X) := by simp [hX]
  have hps : ((-X).transpose * (-X)).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (-X)
  have hpd : ((1 - X).transpose * (1 - X)).PosDef := by
    rw [sub_eq_add_neg, skew_gram (-X) hn]
    exact Matrix.PosDef.one.add_posSemidef hps
  have hdet := hpd.det_pos
  rw [Matrix.det_mul, Matrix.det_transpose] at hdet
  have hne : (1 - X).det ≠ 0 := by
    intro hz
    rw [hz] at hdet
    norm_num at hdet
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hne)

/-- 附录 A 第 1 步 (c)。对任意实反对称 X，原文使用的 Cayley 矩阵确实正交。 -/
theorem cayley_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) (hX : X.transpose = -X) :
    ((1 + X) * (1 - X)⁻¹).transpose * ((1 + X) * (1 - X)⁻¹) = 1 :=
  cayley_orthogonal_of_inverse X _ hX (cayley_inverse_right X hX)

/-- 附录 A 第 2 步。逐对合并常数、一次项和二次项，得到 vαvβ/2。 -/
theorem pair_affine_identity (x y : ℝ) :
    (4*x + 3)*(4*y + 3)/2 = 8*x*y + 6*(x+y) + 9/2 := by ring

/-- 附录 A 第 2 步末。在原文条件下，两个传递误差之和至多 L²⁰/T³。 -/
theorem error_budget (L T : ℝ) (hL : 16 ≤ L) (hT : L^20 ≤ T) :
    8 * L^12 / T^4 + L^18 / T^3 ≤ L^20 / T^3 := by
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hT1 : 1 ≤ T := (one_le_pow₀ hL1).trans hT
  have hTp : 0 < T := by linarith
  have hpow : L^12 ≤ L^18 := calc
    L^12 = L^12 * 1 := by ring
    _ ≤ L^12 * L^6 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by positivity)
    _ = L^18 := by ring
  have hsq : (9:ℝ) ≤ L^2 := by nlinarith [sq_nonneg (L-16)]
  have hd : 8 * L^12 / T ≤ 8 * L^12 := div_le_self (by positivity) hT1
  calc
    _ = (8 * L^12 / T + L^18) / T^3 := by field_simp [ne_of_gt hTp] <;> ring
    _ ≤ (9 * L^18) / T^3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (L^2 * L^18) / T^3 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsq (by positivity)) (by positivity)
    _ = _ := by ring

/-- §4.5 命题 4.2、附录 A 第 2 步末。从两次矩阵比较、M 的替换界和块上恒等式推出命题 4.2 的精确误差。 -/
theorem proposition4_of_comparisons {Y Q : Type*} (f : Y → ℝ)
    (block M M₀ Φ : Q → ℝ) (C L T fmin Φmin : ℝ) (hL : 16 ≤ L)
    (hT : L^20 ≤ T) (hf : IsLeast (Set.range f) fmin)
    (hΦ : IsLeast (Set.range Φ) Φmin)
    (lower : ∀ y, ∃ q, block q - M q / T^2 - L^18/T^3 ≤ f y)
    (upper : ∀ q, ∃ y, f y ≤ block q - M q / T^2 + L^18/T^3)
    (replaceM : ∀ q, |M q - M₀ q| ≤ 8*L^12/T^2)
    (blockValue : ∀ q, block q - M₀ q/T^2 = C + Φ q) :
    |fmin - C - Φmin| ≤ L^20/T^3 := by
  have hTp : 0 < T := lt_of_lt_of_le (pow_pos (show 0 < L by linarith) 20) hT
  have hscaled (q : Q) : |M q/T^2 - M₀ q/T^2| ≤ 8*L^12/T^4 := calc
    _ = |M q - M₀ q| / T^2 := by rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < T^2)]
    _ ≤ (8*L^12/T^2) / T^2 := div_le_div_of_nonneg_right (replaceM q) (sq_nonneg T)
    _ = _ := by field_simp [ne_of_gt hTp] <;> ring
  have hbudget := error_budget L T hL hT
  apply abs_le.mpr
  constructor
  · obtain ⟨y, hy⟩ := hf.1
    obtain ⟨q, hq⟩ := lower y
    have hΦq := hΦ.2 (Set.mem_range_self q)
    have he := (abs_le.mp (hscaled q)).2
    linarith [blockValue q]
  · obtain ⟨q, hq⟩ := hΦ.1
    obtain ⟨y, hy⟩ := upper q
    have hfy := hf.2 (Set.mem_range_self y)
    have he := (abs_le.mp (hscaled q)).1
    linarith [blockValue q]

#print axioms skew_gram
#print axioms skew_increment_orthogonal_iff
#print axioms commutator_penalty
#print axioms diagonal_trace_penalty
#print axioms complete_penalty
#print axioms lower_penalty
#print axioms cayley_orthogonal_of_inverse
#print axioms cayley_inverse_right
#print axioms cayley_orthogonal
#print axioms pair_affine_identity
#print axioms error_budget
#print axioms proposition4_of_comparisons

end RankOne.Appendix
