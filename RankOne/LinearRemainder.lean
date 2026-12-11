import RankOne.AppendixKey
import RankOne.LinearTerms
import RankOne.AppendixTraceBound

namespace RankOne.LinearRemainder
open Matrix AppendixKey
open scoped BigOperators Matrix
noncomputable section
variable {n : ℕ}

/-- 附录 A，式 (A.2) 的余项界。在原文数据界下，合并两个线性项和三个迹差，无需额外的矩阵估计。 -/
theorem omega_bound (t u : Fin n → ℝ) (L T : ℝ) (Q : Fin n → MatrixBridge.O3)
    (V : M n) (hL : 16 ≤ L) (hn : 3*(n:ℝ) ≤ L) (hT : L^20 ≤ T)
    (ht : ∀ i, |t i| ≤ L) (hu : ∀ i, 0 ≤ u i) (huL : ∀ i, u i ≤ L)
    (hs : ∀ i j, i ≠ j → |t i-t j|⁻¹ ≤ L) :
    |omega t u T Q V| ≤ L^4*T*(frob (diagPart (V-1))+(frob (V-1))^2) := by
  obtain ⟨hDB,hAD,hAB⟩ := AppendixTraceBound.three_traces t u L hL hn ht hu huL Q V
  exact omega_bound_of_terms t u L T hL hT Q V
    (diagonal_error t u L T Q (V-1) hL hn hT hu huL hs)
    (quadratic_error t u L T Q (V-1) hL hn hT hu huL hs) hDB hAD hAB

#print axioms omega_bound

end
end RankOne.LinearRemainder
