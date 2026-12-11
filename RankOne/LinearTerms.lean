import RankOne.LinearBasic
import RankOne.AppendixKey
import RankOne.AppendixCayleyData

namespace RankOne.LinearRemainder
open Matrix AppendixKey
open scoped BigOperators Matrix
noncomputable section
variable {n : ℕ}

/-- 附录 A 第 1 步 (a)。逐项估计实际梯度与对角块的内积，保留原文系数 4L³。 -/
theorem diagonal_error (t u : Fin n → ℝ) (L T : ℝ) (Q : Fin n → MatrixBridge.O3)
    (R : M n) (hL : 16 ≤ L) (hn : 3*(n:ℝ) ≤ L) (hT : L^20 ≤ T)
    (hu : ∀ i, 0 ≤ u i) (huL : ∀ i, u i ≤ L) (hs : ∀ i j, i ≠ j → |t i-t j|⁻¹ ≤ L) :
    |innerDiag (grad t u T Q) R| ≤ 4*L^3*frob (diagPart R) := by
  have hLp : 0 ≤ L := by linarith
  obtain ⟨ha,hb⟩ := AppendixCayley.coefficient_bounds t u L T Q hL hn hT hu huL hs
  have hg (p q : I n) : |grad t u T Q p q| ≤ 2*L^2 := by
    rcases p with ⟨i,r⟩
    rcases q with ⟨j,s⟩
    unfold grad AppendixError.G
    apply (abs_sub _ _).trans
    simp only [abs_mul]
    have h₁ := mul_le_mul (ha i r) (hb j s) (abs_nonneg _) hLp
    have h₂ := mul_le_mul (hb i r) (ha j s) (abs_nonneg _) hLp
    nlinarith only [h₁,h₂]
  have hpt (p q : I n) :
      |if p.1=q.1 then grad t u T Q p q * R p q else 0| ≤
        2*L^2 * |diagPart R p q| := by
    by_cases h : p.1=q.1
    · simp only [if_pos h,diagPart,abs_mul]
      exact mul_le_mul_of_nonneg_right (hg p q) (abs_nonneg _)
    · simp [h,diagPart]
  have hc : 2*L^2*(3*(n:ℝ)) ≤ 4*L^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*L^2 by positivity),
      pow_nonneg hLp 3]
  unfold innerDiag
  calc
    _ ≤ ∑ p, ∑ q, 2*L^2 * |diagPart R p q| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro p _
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => hpt p q)
    _ = 2*L^2 * ∑ p, ∑ q, |diagPart R p q| := by simp only [Finset.mul_sum]
    _ ≤ 2*L^2 * ((3*(n:ℝ))*frob (diagPart R)) :=
      mul_le_mul_of_nonneg_left (LinearBasic.entry_sum _) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)

/-- 附录 A 第 1 步 (a)。将一般二次余项界用于原文 a 与 Qb，得到系数 2L³。 -/
theorem quadratic_error (t u : Fin n → ℝ) (L T : ℝ) (Q : Fin n → MatrixBridge.O3)
    (R : M n) (hL : 16 ≤ L) (hn : 3*(n:ℝ) ≤ L) (hT : L^20 ≤ T)
    (hu : ∀ i, 0 ≤ u i) (huL : ∀ i, u i ≤ L) (hs : ∀ i j, i ≠ j → |t i-t j|⁻¹ ≤ L) :
    |Spectrum.a t u T ⬝ᵥ ((R*Rᵀ) *ᵥ (AppendixBlock.pack Q *ᵥ Spectrum.b u))| ≤
      2*L^3*(frob R)^2 := by
  obtain ⟨ha,hb⟩ := AppendixCayley.coefficient_bounds t u L T Q hL hn hT hu huL hs
  have h := LinearBasic.quadratic_error_general (Spectrum.a t u T) (AppendixBlock.pack Q *ᵥ Spectrum.b u)
    R L (by linarith) (fun p => ha p.1 p.2) (fun p => hb p.1 p.2)
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg L),
    pow_nonneg (show 0 ≤ L by linarith) 3]

#print axioms diagonal_error
#print axioms quadratic_error

end
end RankOne.LinearRemainder
