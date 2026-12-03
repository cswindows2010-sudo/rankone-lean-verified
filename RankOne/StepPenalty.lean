import RankOne.KeyData

namespace RankOne.StepPenalty
open scoped BigOperators Matrix
open Matrix AppendixKey
noncomputable section
variable {n : ℕ}

/-- 附录 A。用块号作为外层指标重排一个方阵的全部元素。 -/
theorem group_blocks (f : I n → I n → ℝ) :
    (∑ p, ∑ q, f p q) = ∑ i, ∑ j, ∑ r, ∑ s, f (i,r) (j,s) := by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

def W (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3) (i j : Fin n) :=
  (∑ r, ∑ s, (AppendixError.G t u T Q i j r s)^2)/(t i-t j)^2

/-- 附录 A，惩罚的精确值。S 的实际惩罚等于无序点对修正项 M(Q)/T²。 -/
theorem pen_step (t u : Fin n → ℝ) (T : ℝ) (ht : Function.Injective t) (hT : T≠0)
    (Q : Fin n → MatrixBridge.O3) : pen t T (S t u T Q) = AppendixError.M t u T Q / T^2 := by
  let F := W t u T Q
  have hdiag (i : Fin n) : F i i = 0 := by simp [F,W]
  have symm (i j : Fin n) : F j i = F i j := by
    dsimp only [F,W]
    rw [show (t j-t i)^2=(t i-t j)^2 by ring, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    unfold AppendixError.G
    ring
  have double : (∑ i, ∑ j, F i j) = 2 * AppendixError.M t u T Q := by
    rw [AppendixBlock.directed_pairs F hdiag]
    change (∑ i, ∑ j, if i<j then F i j + F j i else 0) =
      2*(∑ i, ∑ j, if i<j then F i j else 0)
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i<j <;> simp [hij,symm i j] <;> ring
  have term (i j : Fin n) (r s : Fin 3) :
      T^2*(t i-t j)^2*((S t u T Q) (i,r) (j,s))^2/2 =
      ((AppendixError.G t u T Q i j r s)^2/(t i-t j)^2)/(2*T^2) := by
    by_cases h : i=j
    · subst j; simp
    · simp only [S,grad,if_neg h]
      field_simp [hT, sub_ne_zero.mpr (fun he => h (ht he))] <;> ring
  calc
    _ = (∑ i, ∑ j, F i j)/(2*T^2) := by
      unfold pen
      rw [group_blocks]
      simp only [term, F, W, Finset.sum_div]
    _ = _ := by rw [double]; field_simp [hT] <;> ring

#print axioms group_blocks
#print axioms pen_step

end
end RankOne.StepPenalty
