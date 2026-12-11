import RankOne.GradientBlock

/-! 附录 A 第 2 步的式 (A.6)。使用真实梯度块的两个秩一项直接计算。 -/
namespace RankOne.AppendixError

open scoped BigOperators Matrix
open Matrix
noncomputable section

variable {n : ℕ}

private def amp (t u : Fin n → ℝ) (T : ℝ) (i : Fin n) : ℝ := Spectrum.a t u T (i,0)

/-- 附录 A 第 2 步。三阶正交块的首列平方和为 1。 -/
private theorem col_norm (q : MatrixBridge.O3) : ∑ r, (q.1 r 0)^2 = 1 := by
  have h : q.1.transpose * q.1 = 1 := q.2
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using
    congrArg (fun A : Template.M3 => A 0 0) h

/-- 附录 A 第 2 步。直接展开 G 块的范数，交叉项只涉及两个正交块的首元素。 -/
private theorem G_sq (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3) (i j : Fin n) :
    (∑ r, ∑ s, (G t u T Q i j r s)^2) =
      (amp t u T i)^2 * (u j)^2 + (amp t u T j)^2 * (u i)^2 -
      2*amp t u T i*amp t u T j*u i*u j*(Q i).1 0 0*(Q j).1 0 0 := by
  have entry (r s : Fin 3) : G t u T Q i j r s =
      (if r = 0 then amp t u T i * u j * (Q j).1 s 0 else 0) -
      (if s = 0 then amp t u T j * u i * (Q i).1 r 0 else 0) := by
    unfold G
    rw [AppendixBlock.packed_mulVec, AppendixBlock.packed_mulVec]
    by_cases hr : r=0 <;> by_cases hs : s=0 <;>
      simp [amp, Spectrum.a, hr, hs] <;> ring
  have hi := col_norm (Q i)
  have hj := col_norm (Q j)
  simp only [entry]
  norm_num [Fin.sum_univ_succ] at hi hj ⊢
  linear_combination (amp t u T j)^2*(u i)^2*hi + (amp t u T i)^2*(u j)^2*hj

/-- 附录 A 第 2 步。两个首分量从 2 变化至多 e 时，乘积相对 4 的误差至多 5e。 -/
private theorem amp_product {a b e : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hb' : b ≤ 3)
    (hea : a-2 ≤ e) (heb : b-2 ≤ e) : |a*b-4| ≤ 5*e := by
  have h₁ : 0 ≤ (a-2)*b := mul_nonneg (by linarith) (by linarith)
  have h₂ : (a-2)*b ≤ e*3 := mul_le_mul hea hb' (by linarith) (by linarith)
  rw [abs_of_nonneg (by nlinarith [h₁] : 0 ≤ a*b-4)]
  linarith

/-- 附录 A 第 2 步。把三个系数误差乘回电量与首坐标，控制一个块的范数平方差。 -/
private theorem single_error {a b v w x y L e : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ha' : a ≤ 3) (hb' : b ≤ 3) (hea : a-2 ≤ e) (heb : b-2 ≤ e)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hvL : v ≤ L) (hwL : w ≤ L)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |a^2*w^2+b^2*v^2-2*a*b*v*w*x*y - 4*(v^2+w^2-2*v*w*x*y)| ≤ 20*e*L^2 := by
  have ha2 : |a^2-4| ≤ 5*e := by simpa [pow_two] using amp_product ha ha ha' hea hea
  have hb2 : |b^2-4| ≤ 5*e := by simpa [pow_two] using amp_product hb hb hb' heb heb
  have hab := amp_product ha hb hb' hea heb
  have hL : 0 ≤ L := hv.trans hvL
  have he : 0 ≤ e := by linarith
  have v2 := pow_le_pow_left₀ hv hvL 2
  have w2 := pow_le_pow_left₀ hw hwL 2
  have hu : |(a^2-4)*w^2| ≤ 5*e*L^2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg w)]
    exact mul_le_mul ha2 w2 (sq_nonneg _) (by positivity)
  have hvv : |(b^2-4)*v^2| ≤ 5*e*L^2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
    exact mul_le_mul hb2 v2 (sq_nonneg _) (by positivity)
  have hz : |2*(a*b-4)*v*w*x*y| ≤ 10*e*L^2 := by
    simp only [abs_mul, abs_of_nonneg hv, abs_of_nonneg hw, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    calc
      _ ≤ 2*(5*e)*L*L*1*1 := by gcongr
      _ = _ := by ring
  have heq : a^2*w^2+b^2*v^2-2*a*b*v*w*x*y - 4*(v^2+w^2-2*v*w*x*y) =
      ((a^2-4)*w^2+(b^2-4)*v^2) - 2*(a*b-4)*v*w*x*y := by ring
  rw [heq]
  have h₁ := abs_add_le ((a^2-4)*w^2+(b^2-4)*v^2) (-(2*(a*b-4)*v*w*x*y))
  simp only [← sub_eq_add_neg, abs_neg] at h₁
  have h₂ := abs_add_le ((a^2-4)*w^2) ((b^2-4)*v^2)
  linarith

/-- 附录 A 第 2 步，式 (A.6)。对实际 a、b、Q 和点数据证明原文的 8L¹²/T² 替换误差。 -/
theorem replacement (t u : Fin n → ℝ) (L T : ℝ) (Q : Fin n → MatrixBridge.O3)
    (hL : 16 ≤ L) (hn : 3*(n:ℝ) ≤ L) (hT : L^20 ≤ T) (hu : ∀ i, 0 ≤ u i)
    (huL : ∀ i, u i ≤ L) (hs : ∀ i j, i ≠ j → |t i-t j|⁻¹ ≤ L) :
    |M t u T Q - AppendixBlock.M₀ t u Q| ≤ 8*L^12/T^2 := by
  classical
  let e := 3*L^4/T^2
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hn' : (n:ℝ) ≤ L := by linarith
  have hTp : 0 < T := (pow_pos hLp _).trans_le hT
  have hT2 : 0 < T^2 := sq_pos_of_pos hTp
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := by
    apply (div_le_iff₀ hT2).mpr
    have ht3 : L^3 ≤ T := (pow_le_pow_right₀ hL1 (by norm_num : 3≤20)).trans hT
    have ht6 := pow_le_pow_left₀ (by positivity : 0 ≤ L^3) ht3 2
    have h3 : (3:ℝ) ≤ L^2 := by nlinarith [sq_nonneg (L-16)]
    have hh := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ L^4)
    nlinarith only [hh, ht6]
  have gap (i j : Fin n) : ((t i-t j)^2)⁻¹ ≤ L^2 := by
    by_cases h : i=j
    · subst j; simp [sq_nonneg]
    · simpa only [inv_pow, sq_abs] using
        pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg (t i-t j))) (hs i j h) 2
  have aBound (i : Fin n) : 2 ≤ amp t u T i ∧ amp t u T i - 2 ≤ e := by
    have hsum : (∑ j ∈ Finset.univ.erase i, u j/(t i-t j)^2) ≤ L^4 := calc
      _ ≤ ∑ j : Fin n, u j/(t i-t j)^2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun j _ _ => div_nonneg (hu j) (sq_nonneg _))
      _ ≤ ∑ _j : Fin n, L^3 := Finset.sum_le_sum (fun j _ => by
        rw [div_eq_mul_inv]
        calc
          _ ≤ L*L^2 := mul_le_mul (huL j) (gap i j) (inv_nonneg.mpr (sq_nonneg _)) hLp.le
          _ = _ := by ring)
      _ = (n:ℝ)*L^3 := by simp
      _ ≤ L^4 := by nlinarith only [mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ L^3)]
    have hsum0 : 0 ≤ ∑ j ∈ Finset.univ.erase i, u j/(t i-t j)^2 :=
      Finset.sum_nonneg (fun j _ => div_nonneg (hu j) (sq_nonneg _))
    change (2:ℝ) ≤ 2 + 3/T^2 * (∑ j ∈ Finset.univ.erase i, u j/(t i-t j)^2) ∧
      2 + 3/T^2 * (∑ j ∈ Finset.univ.erase i, u j/(t i-t j)^2) - 2 ≤ e
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) hsum0)
    · have hh := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 3/T^2)
      dsimp [e]
      rw [show 3*L^4/T^2 = (3/T^2)*L^4 by ring]
      linarith only [hh]
  have xBound (q : MatrixBridge.O3) : |q.1 0 0| ≤ 1 := by
    have h : (q.1 0 0)^2 ≤ ∑ r, (q.1 r 0)^2 :=
      Finset.single_le_sum (fun r _ => sq_nonneg (q.1 r 0)) (Finset.mem_univ 0)
    rw [col_norm] at h
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (q.1 0 0+1)], by nlinarith [sq_nonneg (q.1 0 0-1)]⟩
  let diff := fun i j => ((∑ r, ∑ s, (G t u T Q i j r s)^2) -
    (∑ r, ∑ s, (AppendixBlock.G₀ u Q i j r s)^2))/(t i-t j)^2
  have bound (i j : Fin n) : |diff i j| ≤ 20*e*L^4 := by
    obtain ⟨ha, hea⟩ := aBound i
    obtain ⟨hb, heb⟩ := aBound j
    have h := single_error ha hb (by linarith : amp t u T i ≤ 3) (by linarith : amp t u T j ≤ 3)
      hea heb (hu i) (hu j) (huL i) (huL j) (xBound (Q i)) (xBound (Q j))
    dsimp [diff]
    rw [G_sq, AppendixBlock.G₀_norm_sq, abs_div, abs_of_nonneg (sq_nonneg (t i-t j)), div_eq_mul_inv]
    calc
      _ ≤ (20*e*L^2)*L^2 := mul_le_mul h (gap i j) (inv_nonneg.mpr (sq_nonneg _)) (by positivity)
      _ = _ := by ring
  have eq : M t u T Q - AppendixBlock.M₀ t u Q =
      ∑ i, ∑ j, if i<j then diff i j else 0 := by
    change (∑ i : Fin n, ∑ j : Fin n, if i<j then
      (∑ r, ∑ s, (G t u T Q i j r s)^2)/(t i-t j)^2 else 0) -
      (∑ i : Fin n, ∑ j : Fin n, if i<j then
        (∑ r, ∑ s, (AppendixBlock.G₀ u Q i j r s)^2)/(t i-t j)^2 else 0) = _
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i<j <;> simp [h, diff, sub_div]
  rw [eq]
  have hb : 0 ≤ 20*e*L^4 := by positivity
  calc
    _ ≤ ∑ i : Fin n, ∑ _j : Fin n, 20*e*L^4 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      by_cases h : i<j <;> simp [h, bound, hb]
    _ = (n:ℝ)*((n:ℝ)*(20*e*L^4)) := by simp
    _ ≤ L*(L*(20*e*L^4)) := by gcongr
    _ = 60*L^10/T^2 := by dsimp [e]; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hT2.le
      have h8 : (60:ℝ) ≤ 8*L^2 := by nlinarith [sq_nonneg (L-16)]
      nlinarith only [mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ L^10)]

#print axioms replacement

end
end RankOne.AppendixError
