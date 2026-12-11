import RankOne.MatrixBridge

/-! 附录 A 的共同输入。块矩阵与目标在各项估计中使用相同定义。 -/
noncomputable section
open Matrix
open scoped Matrix BigOperators

namespace RankOne.AppendixBlock
variable {n : ℕ}

/-- 附录 A，块对角正交矩阵。块内编号为 0、1、2。 -/
def pack (Q : Fin n → MatrixBridge.O3) : Forms.Mat (Fin n × Fin 3) :=
  fun p q => if p.1 = q.1 then (Q p.1).1 p.2 q.2 else 0

/-- 附录 A。每个三阶块正交保证拼成的大矩阵在原问题的可行集中。 -/
theorem pack_orthogonal (Q : Fin n → MatrixBridge.O3) :
    (pack Q).transpose * pack Q = 1 := by
  classical
  ext p q
  rcases p with ⟨i,r⟩
  rcases q with ⟨j,s⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      have hc : (Q i).1.transpose * (Q i).1 = 1 := (Q i).2
      simpa [pack, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrArg (fun A : Template.M3 => A r s) hc
    · simp [pack, Matrix.transpose_apply, Matrix.one_apply, h]
  · intro k _ hki
    simp [pack, Matrix.transpose_apply, hki]
  · simp

/-- 附录 A 第 2 步。将实际的 b 乘上块对角矩阵得到各块的第一列乘以电量。 -/
theorem packed_mulVec (u : Fin n → ℝ) (Q : Fin n → MatrixBridge.O3)
    (i : Fin n) (r : Fin 3) :
    ((pack Q).mulVec (Spectrum.b u)) (i,r) = (Q i).1 r 0 * u i := by
  classical
  change (∑ p : Fin n × Fin 3, pack Q (i,r) p * Spectrum.b u p) = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [pack, Spectrum.b, Fin.sum_univ_succ]
  · intro j _ hji
    simp [pack, Ne.symm hji]
  · simp

/-- §2、附录 A。不重复地对每一对不同的点求和。 -/
def pairs (F : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then F i j else 0

/-- 附录 A 第 2 步。把一般有向点对的贡献归并到无序点对，方向交换只出现一次。 -/
theorem directed_pairs (F : Fin n → Fin n → ℝ) (h : ∀ i, F i i = 0) :
    (∑ i, ∑ j, F i j) = pairs (fun i j => F i j + F j i) := by
  classical
  have split (i j : Fin n) : F i j =
      (if i < j then F i j else 0) + (if j < i then F i j else 0) := by
    rcases lt_trichotomy i j with hl | rfl | hg
    · simp [hl, not_lt_of_gt hl]
    · simp [h]
    · simp [hg, not_lt_of_gt hg]
  have flip : (∑ i, ∑ j, if j < i then F i j else 0) =
      ∑ i, ∑ j, if i < j then F j i else 0 := by rw [Finset.sum_comm]
  calc
    _ = (∑ i, ∑ j, if i < j then F i j else 0) +
        (∑ i, ∑ j, if j < i then F i j else 0) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => split i j))
    _ = _ := by
      rw [flip]
      simp only [pairs, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j <;> simp [hij]

#print axioms directed_pairs
#print axioms packed_mulVec
#print axioms pack_orthogonal
end RankOne.AppendixBlock

end
