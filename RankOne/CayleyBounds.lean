import RankOne.Appendix

/-! 附录 A 第 1 步 (c)。由正交性和 Cayley 恒等式直接控制 Frobenius 范数。 -/
namespace RankOne.CayleyBounds

open Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 附录 A 第 1 步 (c)。右乘正交矩阵保持 Frobenius 范数。 -/
theorem frobenius_mul_orthogonal (A V : Matrix ι ι ℝ) (hV : Vᵀ*V=1) :
    ‖A*V‖ = ‖A‖ := by
  have hrow : V*Vᵀ=1 := mul_eq_one_comm.mp hV
  have diag (X : Matrix ι ι ℝ) : (∑ i, ∑ j, (X i j)^2) = (X*Xᵀ).trace := by
    simp [Matrix.trace, Matrix.mul_apply, pow_two]
  have gram : (A*V)*(A*V)ᵀ = A*Aᵀ := by
    calc
      _ = A*(V*Vᵀ)*Aᵀ := by simp [Matrix.transpose_mul, mul_assoc]
      _ = _ := by rw [hrow, mul_one]
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, diag, gram]

/-- 附录 A 第 1 步 (c)。给定斜对称 S，按原式构造 V 并令 R=V−I。 -/
def rotation (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1+(1/2:ℝ) • S)*(1-(1/2:ℝ) • S)⁻¹

/-- 附录 A 第 1 步 (c)。原文的 Cayley 增量满足 ‖R‖F≤ρ 及 ‖R−S‖F≤ρ²/2。 -/
theorem cayley_norm_bounds (S : Matrix ι ι ℝ) (hS : Sᵀ = -S) (ρ : ℝ) (hρ : ‖S‖ ≤ ρ) :
    ‖rotation S - 1‖ ≤ ρ ∧ ‖(rotation S - 1) - S‖ ≤ ρ^2/2 := by
  let X := (1/2:ℝ) • S
  let W := (1-X)⁻¹
  let V := rotation S
  let R := V-1
  have hX : Xᵀ = -X := by simp [X, Matrix.transpose_smul, hS]
  have hinv : W-X*W=1 := by
    simpa only [sub_mul, one_mul, W] using Appendix.cayley_inverse_right X hX
  have hV : Vᵀ * V=1 := Appendix.cayley_orthogonal X hX
  have hV' : V = W + X*W := by change (1+X)*W = _; rw [add_mul, one_mul]
  have hsum : V+1 = W+W := by rw [hV', ← hinv]; abel
  have hdiff : R = X*W+X*W := by dsimp only [R]; rw [hV', ← hinv]; abel
  have identity : R = X*(V+1) := by rw [hsum, hdiff, mul_add]
  have midpoint : R = (1/2:ℝ) • (S*V+S) := by
    rw [identity]
    simp [X, smul_mul_assoc, mul_add]
  have residual : R-S = (1/2:ℝ) • (S*R) := by
    calc
      R-S = (1/2:ℝ) • (S*V+S) - S := by rw [midpoint]
      _ = (1/2:ℝ) • (S*R) := by
        dsimp only [R]
        rw [mul_sub, mul_one]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
  have hhalf : ‖(1/2 : ℝ)‖ = 1/2 := by norm_num [Real.norm_eq_abs]
  have hR : ‖R‖ ≤ ‖S‖ := by
    have h := norm_add_le (S*V) S
    rw [frobenius_mul_orthogonal S V hV] at h
    rw [midpoint, norm_smul, hhalf]
    linarith
  change ‖R‖ ≤ ρ ∧ ‖R-S‖ ≤ ρ^2/2
  refine ⟨hR.trans hρ, ?_⟩
  rw [residual, norm_smul, hhalf]
  have hmul := (Matrix.frobenius_norm_mul S R).trans
    (mul_le_mul hρ (hR.trans hρ) (norm_nonneg R) ((norm_nonneg S).trans hρ))
  nlinarith only [hmul]

/-- 附录 A 第 1 步 (c)。代入 ρ=L⁶/T²，原文两项可行扰动损失的和不超过 L¹⁸/T³。 -/
theorem upper_budget (L T : ℝ) (hL : 16 ≤ L) (hT : L^20 ≤ T) :
    (1/2)*L^2*T^2*(L^6/T^2)^4 + 2*L^4*T*(L^6/T^2)^2 ≤ L^18/T^3 := by
  have hL1 : 1 ≤ L := by linarith
  have hT1 : 1 ≤ T := (one_le_pow₀ hL1).trans hT
  have hTp : 0 < T := by linarith
  have h8 : L^8 ≤ T^3 := calc
    _ ≤ L^20 := pow_le_pow_right₀ hL1 (by norm_num)
    _ ≤ T := hT
    _ ≤ T^3 := by simpa using pow_le_pow_right₀ hT1 (by norm_num : 1≤3)
  have hfour : (4:ℝ) ≤ L^2 := by
    calc
      _ ≤ (16:ℝ)^2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hL _
  have hfirst : L^26/T^3 ≤ L^18 := by
    apply (div_le_iff₀ (by positivity : 0<T^3)).mpr
    calc
      L^26 = L^18*L^8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)
  have hsecond := mul_le_mul_of_nonneg_right hfour (show 0 ≤ L^16 by positivity)
  calc
    _ = ((L^26/T^3)/2 + 2*L^16)/T^3 := by field_simp [ne_of_gt hTp] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [hfirst,hsecond]) (by positivity)

/-- 附录 A 第 1 步 (c)。由关键恒等式、对角块与惩罚的原始大小界推出 f_T(VQ) 的比较上界。 -/
theorem upper_from_key_identity (L T fVQ fQ M P ω Rnorm Dnorm : ℝ)
    (hL : 16 ≤ L) (hT : L^20 ≤ T) (hR0 : 0 ≤ Rnorm)
    (hR : Rnorm ≤ L^6/T^2) (hD : Dnorm ≤ (L^6/T^2)^2/2)
    (hP : P ≤ (1/2)*L^2*T^2*(L^6/T^2)^4)
    (hω : |ω| ≤ L^4*T*(Dnorm+Rnorm^2))
    (hkey : fVQ-fQ+M/T^2 = P+ω) :
    fVQ ≤ fQ-M/T^2 + L^18/T^3 := by
  have hTp := (pow_pos (show 0<L by linarith) 20).trans_le hT
  have hs := pow_le_pow_left₀ hR0 hR 2
  have ha : ω ≤ 2*L^4*T*(L^6/T^2)^2 := calc
    _ ≤ |ω| := le_abs_self _
    _ ≤ _ := hω
    _ ≤ L^4*T*(2*(L^6/T^2)^2) := mul_le_mul_of_nonneg_left (by nlinarith only [hD,hs,sq_nonneg (L^6/T^2)]) (by positivity)
    _ = _ := by ring
  linarith [upper_budget L T hL hT]

#print axioms frobenius_mul_orthogonal
#print axioms cayley_norm_bounds
#print axioms upper_budget
#print axioms upper_from_key_identity

/-- 附录 A，R_d。把跨块条目置零，保留每个块的全部内部坐标。 -/
def diagonalBlocks {n : ℕ} (A : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℝ) :
    Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℝ :=
  fun p q => if p.1 = q.1 then A p q else 0

/-- 附录 A，pen(A)。依原文用不同块位置的距离平方对矩阵元素平方加权。 -/
def penalty {n : ℕ} (t : Fin n → ℝ) (T : ℝ)
    (A : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℝ) : ℝ :=
  (1/2)*T^2 * ∑ p, ∑ q, (t p.1-t q.1)^2 * (A p q)^2

/-- 附录 A。Frobenius 范数的平方等于全部条目平方和。 -/
theorem sum_sq (A : Matrix ι ι ℝ) : (∑ i, ∑ j, (A i j)^2) = ‖A‖^2 := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow]
  exact (Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j))).symm

/-- 附录 A 第 1 步 (c)。保留对角块至多保留原有的 Frobenius 范数。 -/
theorem diagonalBlocks_norm {n : ℕ} (A : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℝ) :
    ‖diagonalBlocks A‖ ≤ ‖A‖ := by
  have hs : ‖diagonalBlocks A‖^2 ≤ ‖A‖^2 := by
    rw [← sum_sq, ← sum_sq]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases h : i.1 = j.1
    · simp [diagonalBlocks,h]
    · simp [diagonalBlocks,h,sq_nonneg]
  exact le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (norm_nonneg _) hs

/-- 附录 A 第 1 步 (c)。加权惩罚由 2L 的最大距离和 Frobenius 范数平方控制。 -/
theorem penalty_upper {n : ℕ} (t : Fin n → ℝ) (T L : ℝ) (ht : ∀ i, |t i| ≤ L)
    (A : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℝ) :
    penalty t T A ≤ (1/2)*T^2*(2*L)^2*‖A‖^2 := by
  have gap (i j : Fin n) : (t i-t j)^2 ≤ (2*L)^2 := by
    have h : |t i-t j| ≤ 2*L := by
      calc
        _ ≤ |t i|+|t j| := abs_sub _ _
        _ ≤ _ := by linarith [ht i,ht j]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  unfold penalty
  rw [← sum_sq, mul_assoc ((1/2:ℝ)*T^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_right (gap p.1 q.1) (sq_nonneg _))

/-- 附录 A 第 1 步 (c)。对原始块和原始惩罚，仅用关键恒等式及其中的余项界得到可行点比较上界。 -/
theorem upper_for_cayley {n : ℕ} (t : Fin n → ℝ)
    (S : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℝ) (L T fVQ fQ M ω : ℝ)
    (hL : 16 ≤ L) (hT : L^20 ≤ T) (ht : ∀ i, |t i| ≤ L) (hS : Sᵀ = -S)
    (hdiag : ∀ i j : Fin n × Fin 3, i.1=j.1 → S i j=0) (hsize : ‖S‖ ≤ L^6/T^2)
    (hω : |ω| ≤ L^4*T*(‖diagonalBlocks (rotation S - 1)‖ + ‖rotation S - 1‖^2))
    (hkey : fVQ-fQ+M/T^2 = penalty t T ((rotation S-1)-S)+ω) :
    fVQ ≤ fQ-M/T^2+L^18/T^3 := by
  let R := rotation S - 1
  let ρ := L^6/T^2
  obtain ⟨hR,hRS⟩ := cayley_norm_bounds S hS ρ hsize
  have hd : diagonalBlocks R = diagonalBlocks (R-S) := by
    ext i j
    by_cases h : i.1=j.1 <;> simp [diagonalBlocks,h,hdiag]
  have hdr : ‖diagonalBlocks R‖ ≤ ρ^2/2 := by
    rw [hd]
    exact (diagonalBlocks_norm _).trans hRS
  have hp : penalty t T (R-S) ≤ (1/2)*L^2*T^2*ρ^4 := by
    calc
      _ ≤ (1/2)*T^2*(2*L)^2*‖R-S‖^2 := penalty_upper t T L ht _
      _ ≤ (1/2)*T^2*(2*L)^2*(ρ^2/2)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hRS 2) (by positivity)
      _ = _ := by ring
  exact upper_from_key_identity L T fVQ fQ M (penalty t T (R-S)) ω ‖R‖ ‖diagonalBlocks R‖
    hL hT (norm_nonneg _) hR hdr hp hω hkey

#print axioms diagonalBlocks_norm
#print axioms penalty_upper
#print axioms upper_for_cayley

end
end RankOne.CayleyBounds
