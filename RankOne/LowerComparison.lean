import RankOne.LinearRemainder
import RankOne.PolarBlock
import RankOne.LowerBounds

/-! 附录 A 第 1 步 (b)。从非对角能量控制真实目标的下比较。 -/
namespace RankOne.LowerComparison

open scoped BigOperators Matrix
open Matrix AppendixKey StepPenalty
noncomputable section
variable {n : ℕ}

/-- 附录 A 第 1 步 (b)，式 (A.3)。对任意原问题可行矩阵，实际极分解产生满足 L¹⁸/T³ 下比较的块矩阵。 -/
theorem comparison (t u : Fin n → ℝ) (L T : ℝ)
    (hL : 16 ≤ L) (hn : 3*(n:ℝ) ≤ L) (hT : L^20 ≤ T) (ht : ∀ i, |t i| ≤ L)
    (hinj : Function.Injective t) (hu : ∀ i, 0 ≤ u i) (huL : ∀ i, u i ≤ L)
    (hs : ∀ i j, i≠j → |t i-t j|⁻¹ ≤ L) :
    ∀ Y : AppendixError.Feasible n, ∃ Q : Fin n → MatrixBridge.O3,
      AppendixError.corrected t u T Q - L^18/T^3 ≤ AppendixError.objective t u T Y.1 := by
  intro Y
  obtain ⟨Q,V,hY,hV,hdiag,hR⟩ := PolarBlock.polar_witness Y
  refine ⟨Q,?_⟩
  let R := V-1
  let A := S t u T Q
  let ω := omega t u T Q V
  let η := 6*L^6/T
  have hLp : 0<L := by linarith
  have hL1 : 1≤L := by linarith
  have hTp : 0<T := (pow_pos hLp _).trans_le hT
  have hη : 0≤η := by dsimp [η]; positivity
  have half : η ≤ 1/2 := by
    apply (div_le_iff₀ hTp).mpr
    have h7 : L^7 ≤ T := (pow_le_pow_right₀ hL1 (by norm_num : 7≤20)).trans hT
    have h12 := mul_nonneg (show 0 ≤ L-12 by linarith) (show 0 ≤ L^6 by positivity)
    nlinarith only [h7,h12]
  have hω := LinearRemainder.omega_bound t u L T Q V hL hn hT ht hu huL hs
  have habs : |ω| ≤ η*pen t T R := by
    have hκ : |ω| ≤ 3*L^4*T*PolarDeficit.offEnergy V := hω.trans (by
      have h := mul_le_mul_of_nonneg_left (add_le_add hdiag hR) (show 0 ≤ L^4*T by positivity)
      linarith only [h])
    have hpen := off_le_pen t T L V hinj hs
    have hpen' := mul_le_mul_of_nonneg_left hpen (show 0 ≤ 3*L^4/T by positivity)
    calc
      _ ≤ 3*L^4*T*PolarDeficit.offEnergy V := hκ
      _ = (3*L^4/T)*(T^2*PolarDeficit.offEnergy V) := by field_simp [hTp.ne'] <;> ring
      _ ≤ _ := hpen'
      _ = _ := by dsimp [η,R]; ring
  have hd : 0 ≤ pen t T (R-A) := by unfold pen; positivity
  have hkey := AppendixKey.key_identity t u T hTp.ne' hinj Q V hV
  have hlow := Appendix.lower_penalty
    (AppendixError.objective t u T (V*AppendixBlock.pack Q))
    (AppendixError.objective t u T (AppendixBlock.pack Q))
    (pen t T A) (pen t T R) (pen t T (R-A)) ω η
    hkey habs (split_pen t T R A) hη half hd
  have hAs : pen t T A = AppendixError.M t u T Q/T^2 := pen_step t u T hinj hTp.ne' Q
  have hbig := M_bound t u L T Q hL hn hT hu huL hs
  have loss : 2*η*(AppendixError.M t u T Q/T^2) ≤ L^18/T^3 := by
    have h96 : (96:ℝ) ≤ L^4 := (by norm_num : (96:ℝ)≤16^4).trans
      (pow_le_pow_left₀ (by norm_num) hL 4)
    have hh := mul_le_mul_of_nonneg_left hbig (show 0 ≤ 12*L^6 by positivity)
    have hp := mul_le_mul_of_nonneg_right h96 (show 0 ≤ L^14 by positivity)
    calc
      _ = (12*L^6*AppendixError.M t u T Q)/T^3 := by dsimp [η]; field_simp [hTp.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [hh,hp]) (by positivity)
  rw [hAs] at hlow
  rw [hY]
  unfold AppendixError.corrected
  linarith

#print axioms comparison

end
end RankOne.LowerComparison

