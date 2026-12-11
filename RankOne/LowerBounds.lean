import RankOne.AppendixCayleyData
import RankOne.PolarDeficit
import RankOne.StepPenalty

/-! 附录 A 第 1 步 (b)。从非对角能量控制真实目标的下比较。 -/
namespace RankOne.LowerComparison

open scoped BigOperators Matrix
open Matrix AppendixKey StepPenalty
noncomputable section
variable {n : ℕ}

/-- 附录 A。点对间距的倒数平方至多为 L²，包括约定除零为零的对角项。 -/
private theorem gap_inv (t : Fin n → ℝ) (L : ℝ)
    (hs : ∀ i j, i≠j → |t i-t j|⁻¹ ≤ L) (i j : Fin n) : ((t i-t j)^2)⁻¹ ≤ L^2 := by
  by_cases h : i=j
  · subst j; simp [sq_nonneg]
  · simpa only [inv_pow,sq_abs] using
      pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) (hs i j h) 2

/-- 附录 A。实际 G 的坐标界结合 3n≤L 推出原文的 M(Q)≤8L⁸。 -/
theorem M_bound (t u : Fin n → ℝ) (L T : ℝ) (Q : Fin n → MatrixBridge.O3)
    (hL : 16 ≤ L) (hn : 3*(n:ℝ) ≤ L) (hT : L^20 ≤ T) (hu : ∀ i, 0 ≤ u i)
    (huL : ∀ i, u i ≤ L) (hs : ∀ i j, i≠j → |t i-t j|⁻¹ ≤ L) :
    AppendixError.M t u T Q ≤ 8*L^8 := by
  obtain ⟨ha,hb⟩ := AppendixCayley.coefficient_bounds t u L T Q hL hn hT hu huL hs
  have hLp : 0 ≤ L := by linarith
  have hG (i j : Fin n) (r s : Fin 3) : (AppendixError.G t u T Q i j r s)^2 ≤ 4*L^4 := by
    have hh : |AppendixError.G t u T Q i j r s| ≤ 2*L^2 := by
      dsimp [AppendixError.G]
      calc
        _ ≤ _ := abs_sub _ _
        _ ≤ L*L+L*L := by
          simp only [abs_mul]
          exact add_le_add (mul_le_mul (ha i r) (hb j s) (abs_nonneg _) hLp)
            (mul_le_mul (hb i r) (ha j s) (abs_nonneg _) hLp)
        _ = _ := by ring
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hh'
    nlinarith only [hh']
  have hw (i j : Fin n) : W t u T Q i j ≤ 36*L^6 := by
    have hg : (∑ r, ∑ s, (AppendixError.G t u T Q i j r s)^2) ≤ 36*L^4 := calc
      _ ≤ ∑ _r : Fin 3, ∑ _s : Fin 3, 4*L^4 :=
        Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun s _ => hG i j r s))
      _ = _ := by simp [nsmul_eq_mul] <;> ring
    dsimp only [W]
    rw [div_eq_mul_inv]
    calc
      _ ≤ (36*L^4)*L^2 := mul_le_mul hg (gap_inv t L hs i j) (inv_nonneg.mpr (sq_nonneg _)) (by positivity)
      _ = _ := by ring
  change (∑ i, ∑ j, if i<j then W t u T Q i j else 0) ≤ _
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, 36*L^6 := Finset.sum_le_sum (fun i _ =>
      Finset.sum_le_sum (fun j _ => by split_ifs; exact hw i j; positivity))
    _ = (3*(n:ℝ))^2*(4*L^6) := by simp [nsmul_eq_mul] <;> ring
    _ ≤ L^2*(4*L^6) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn 2) (by positivity)
    _ ≤ _ := by nlinarith only [show 0 ≤ L^8 by positivity]

/-- 附录 A 第 1 步 (b)。按条目比较非负加权平方和，分解 R=(R−S)+S。 -/
theorem split_pen (t : Fin n → ℝ) (T : ℝ) (R A : M n) :
    pen t T R ≤ 2*pen t T (R-A)+2*pen t T A := by
  unfold pen
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro q _
  rw [Matrix.sub_apply]
  have h := mul_nonneg (by positivity : 0 ≤ T^2*(t p.1-t q.1)^2) (sq_nonneg (R p q-2*A p q))
  nlinarith only [h]

/-- 附录 A 第 1 步 (b)。由点间距下界，非对角块能量乘 T² 至多为 2L² pen(V−I)。 -/
theorem off_le_pen (t : Fin n → ℝ) (T L : ℝ) (V : M n) (ht : Function.Injective t)
    (hs : ∀ i j, i≠j → |t i-t j|⁻¹ ≤ L) :
    T^2*PolarDeficit.offEnergy V ≤ 2*L^2*pen t T (V-1) := by
  classical
  have term (i j : Fin n) (r s : Fin 3) (h : j≠i) :
      T^2*(V (i,r) (j,s))^2 ≤
        2*L^2*(T^2*(t i-t j)^2*((V-1) (i,r) (j,s))^2/2) := by
    have hg : 0 < (t i-t j)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (fun he => h (ht he).symm))
    have ho : 1 ≤ L^2*(t i-t j)^2 := (div_le_iff₀ hg).mp (by simpa [one_div] using gap_inv t L hs i j)
    have hh := mul_le_mul_of_nonneg_right ho (show 0 ≤ T^2*(V (i,r) (j,s))^2 by positivity)
    simp [Matrix.sub_apply, Matrix.one_apply, Ne.symm h] 
    <;> nlinarith only [hh]
  unfold PolarDeficit.offEnergy pen
  rw [group_blocks]
  simp only [Finset.mul_sum, PolarDeficit.frobSq]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, ∑ r : Fin 3, ∑ s : Fin 3,
        2*L^2*(T^2*(t i-t j)^2*((V-1) (i,r) (j,s))^2/2) := by
      apply Finset.sum_le_sum
      intro j hj
      exact Finset.sum_le_sum (fun r _ => Finset.sum_le_sum
        (fun s _ => term i j r s (Finset.mem_erase.mp hj).1))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)

#print axioms M_bound
#print axioms off_le_pen
#print axioms split_pen

end
end RankOne.LowerComparison
