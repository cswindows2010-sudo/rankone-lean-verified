import RankOne.AppendixBlock
import RankOne.Appendix
import RankOne.Replacement

/-! 附录 A 第 2 步的式 (A.6)。使用真实梯度块的两个秩一项直接计算。 -/
namespace RankOne.AppendixError

open scoped BigOperators Matrix
open Matrix
noncomputable section

variable {n : ℕ}

/-- 附录 A 第 2 步末。由实际能量的逐项界，证明块目标有下界。 -/
private theorem block_bdd (t u : Fin n → ℝ) (T : ℝ) (hu : ∀ i, 0 ≤ u i) :
    BddBelow (Set.range (Bridge.blockObjective u t T (fun q : MatrixBridge.O3 => Template.v q.1)
      (fun q => Template.phi q.1))) := by
  let J := Bridge.coupling u t
  let B := ∑ i, ∑ j, 49 * |J i j|
  refine ⟨-B/(2*T^2), ?_⟩
  rintro _ ⟨q, rfl⟩
  have hφ : 0 ≤ ∑ i, u i*Template.phi (q i).1 := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hu i) ((div_nonneg (sq_nonneg _) (by norm_num)).trans
      (Template.template_distance_bound (q i).1 (q i).2)))
  have hE : -B ≤ Bridge.energy J (fun i => Template.v (q i).1) := by
    simp only [B, Bridge.energy, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases h : i<j
    · rw [if_pos h]
      have hval : |J i j * Template.v (q i).1 * Template.v (q j).1| ≤ 49*|J i j| := by
        simp only [abs_mul]
        calc
          _ ≤ |J i j| * 7 * 7 := mul_le_mul
            (mul_le_mul_of_nonneg_left (Template.abs_v_le (q i).1 (q i).2) (abs_nonneg _))
            (Template.abs_v_le (q j).1 (q j).2) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      exact (abs_le.mp hval).1
    · rw [if_neg h]
      have := abs_nonneg (J i j)
      linarith
  change _ ≤ (∑ i, u i*Template.phi (q i).1) + Bridge.energy J _/(2*T^2)
  linarith [div_le_div_of_nonneg_right hE (by positivity : 0 ≤ 2*T^2)]

/-- §4.5 命题 4.2、附录 A。对实际极值只保留极分解下界和 Cayley 上界两条逐矩阵比较。 -/
theorem matrixProposition4_of_polar_cayley
    (t u : Fin n → ℝ) (L T : ℝ) (hL : 16 ≤ L) (hn : 3*(n:ℝ) ≤ L)
    (hT : L^20 ≤ T) (hu : ∀ i, 0 ≤ u i) (huL : ∀ i, u i ≤ L)
    (hs : ∀ i j, i ≠ j → |t i-t j|⁻¹ ≤ L)
    (polar : ∀ Y : Feasible n, ∃ Q : Fin n → MatrixBridge.O3,
      corrected t u T Q - L^18/T^3 ≤ objective t u T Y.1)
    (cayley : ∀ Q : Fin n → MatrixBridge.O3, ∃ Y : Feasible n,
      objective t u T Y.1 ≤ corrected t u T Q + L^18/T^3) :
    |MatrixBridge.matrixOpt u t T - MatrixBridge.offset u t T - MatrixBridge.blockOpt u t T|
      ≤ L^20/T^3 := by
  let f := fun Y : Feasible n => objective t u T Y.1
  let Φ := Bridge.blockObjective u t T (fun q : MatrixBridge.O3 => Template.v q.1)
    (fun q => Template.phi q.1)
  let C := MatrixBridge.offset u t T
  have hp : 0 < T := (pow_pos (by linarith : 0 < L) 20).trans_le hT
  have budget := Appendix.error_budget L T hL hT
  have hB : BddBelow (Set.range Φ) := block_bdd t u T hu
  have hbQ : (Set.range Φ).Nonempty :=
    ⟨_, fun _ => (⟨1, by simp [Template.Orthogonal]⟩ : MatrixBridge.O3), rfl⟩
  have hbY : (Set.range f).Nonempty := ⟨_, (⟨1, by simp⟩ : Feasible n), rfl⟩
  have diff (Q : Fin n → MatrixBridge.O3) :
      |corrected t u T Q - (C+Φ Q)| ≤ 8*L^12/T^4 := by
    have hv := AppendixBlock.block_value t u T Q
    change objective t u T (AppendixBlock.pack Q) - AppendixBlock.M₀ t u Q / T^2 = C+Φ Q at hv
    rw [← hv]
    unfold corrected
    rw [show objective t u T (AppendixBlock.pack Q) - M t u T Q/T^2 -
      (objective t u T (AppendixBlock.pack Q) - AppendixBlock.M₀ t u Q/T^2) =
      -(M t u T Q - AppendixBlock.M₀ t u Q)/T^2 by ring, abs_div, abs_neg,
      abs_of_nonneg (sq_nonneg T)]
    calc
      _ ≤ (8*L^12/T^2)/T^2 := div_le_div_of_nonneg_right
        (replacement t u L T Q hL hn hT hu huL hs) (sq_nonneg T)
      _ = _ := by field_simp [ne_of_gt hp] <;> ring
  have lo (Y : Feasible n) : C + sInf (Set.range Φ) - L^20/T^3 ≤ f Y := by
    obtain ⟨Q,hQ⟩ := polar Y
    have hΦ := csInf_le hB (Set.mem_range_self Q)
    have he := (abs_le.mp (diff Q)).1
    change _ ≤ objective t u T Y.1
    linarith
  have hfB : BddBelow (Set.range f) := ⟨_, by rintro _ ⟨Y,rfl⟩; exact lo Y⟩
  have h₁ : C+sInf (Set.range Φ)-L^20/T^3 ≤ sInf (Set.range f) :=
    le_csInf hbY (by rintro _ ⟨Y,rfl⟩; exact lo Y)
  have h₂ : sInf (Set.range f)-C-L^20/T^3 ≤ sInf (Set.range Φ) := by
    apply le_csInf hbQ
    rintro _ ⟨Q,rfl⟩
    obtain ⟨Y,hY⟩ := cayley Q
    have hY' : sInf (Set.range f) ≤ objective t u T Y.1 := csInf_le hfB (Set.mem_range_self Y)
    have he := (abs_le.mp (diff Q)).2
    linarith
  change |sInf (Set.range f)-C-sInf (Set.range Φ)| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms matrixProposition4_of_polar_cayley

end
end RankOne.AppendixError
