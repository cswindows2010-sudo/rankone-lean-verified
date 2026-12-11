import RankOne.AppendixCayleyData

/-! 附录 A 第 1 步 (c)中的实际斜对称扰动与可行上界。 -/
namespace RankOne.AppendixCayley

open Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius
noncomputable section
variable {n : ℕ}

/-- 附录 A 第 1 步 (a)、(c)。把关键恒等式里唯一的余项写成真实 Cayley 候选的目标差。 -/
def localError (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3) : ℝ :=
  let S := step t u T Q
  let R := CayleyBounds.rotation S-1
  AppendixError.objective t u T (candidate t u T Q).1 -
    AppendixError.objective t u T (AppendixBlock.pack Q) + AppendixError.M t u T Q/T^2 -
    CayleyBounds.penalty t T (R-S)

/-- 附录 A 第 1 步 (c)。对原文的目标函数、Q、G 和 S，仅剩式 (A.1) 的余项界即可推出上比较。 -/
theorem comparison_of_local_error (t u : Fin n → ℝ) (L T : ℝ)
    (hL : 16 ≤ L) (hn : 3*(n:ℝ) ≤ L) (hT : L^20 ≤ T)
    (hu : ∀ i, 0 ≤ u i) (huL : ∀ i, u i ≤ L)
    (ht : ∀ i, |t i| ≤ L) (hsep : ∀ i j, i≠j → |t i-t j|⁻¹ ≤ L)
    (herr : ∀ Q, let R := CayleyBounds.rotation (step t u T Q)-1
      |localError t u T Q| ≤ L^4*T*(‖CayleyBounds.diagonalBlocks R‖+‖R‖^2)) :
    ∀ Q, ∃ Y : AppendixError.Feasible n,
      AppendixError.objective t u T Y.1 ≤ AppendixError.corrected t u T Q+L^18/T^3 := by
  intro Q
  let S := step t u T Q
  let Y := candidate t u T Q
  refine ⟨Y, ?_⟩
  apply CayleyBounds.upper_for_cayley t S L T _ _ _ (localError t u T Q) hL hT ht
    (step_skew t u T Q) (fun i j h => by simp [S,step,h]) (step_norm t u L T Q hL hn hT hu huL hsep)
    (herr Q)
  dsimp only [localError,Y,S]
  ring

#print axioms comparison_of_local_error

end
end RankOne.AppendixCayley
