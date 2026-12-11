import Mathlib

/-! §6.1. 新增的一维坐标采用 `Unit ⊕ ι` 编号。`Sum.inl ()` 是原文的第一坐标。 -/

namespace RankOne.Forms

noncomputable section

open Matrix
open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℝ

def col (a : ι → ℝ) : Matrix ι Unit ℝ := fun i _ => a i

def augmented (H : Mat ι) (a : ι → ℝ) : Mat (Unit ⊕ ι) :=
  Matrix.fromBlocks 0 (col a)ᵀ (col a) H

def liftY (Y : Mat ι) : Mat (Unit ⊕ ι) :=
  Matrix.fromBlocks (1 : Mat Unit) 0 0 Y

def q : Unit ⊕ ι → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)

def formOne (H K : Mat ι) (a b : ι → ℝ) (Y : Mat ι) : ℝ :=
  (H * Y * K * Yᵀ).trace + 2 * (a ⬝ᵥ (Y *ᵥ b))

def formTwo (H K : Mat ι) (a b : ι → ℝ) (X : Mat (Unit ⊕ ι)) : ℝ :=
  (augmented H a * X * augmented K b * Xᵀ).trace

/-- §6.1，形式二的输入。对称的原矩阵加上相同的边向量后仍然对称。 -/
theorem augmented_symmetric (H : Mat ι) (a : ι → ℝ) (hH : Hᵀ = H) :
    (augmented H a)ᵀ = augmented H a := by
  simp [augmented, Matrix.fromBlocks_transpose, hH]

/-- §6.1，固定向量。新增坐标的向量与自身的内积等于一。 -/
theorem q_dot_q : (q (ι := ι)) ⬝ᵥ q = 1 := by
  simp [q, dotProduct, Fintype.sum_sum_type]

/-- §6.1，从形式一到形式二。把正交矩阵补成固定第一坐标的正交矩阵。 -/
theorem lift_feasible (Y : Mat ι) (hY : Yᵀ * Y = 1) :
    (liftY Y)ᵀ * liftY Y = 1 ∧ liftY Y *ᵥ q = q := by
  constructor
  · simp [liftY, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hY]
  · funext i
    cases i with
    | inl i => cases i; simp [liftY, q, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    | inr i => simp [liftY, q, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- §6.1，从形式二到形式一。固定首列的正交性迫使首行其余分量为零。 -/
theorem fixed_decomposition (X : Mat (Unit ⊕ ι)) (hX : Xᵀ * X = 1)
    (hfix : X *ᵥ q = q) : ∃ Y : Mat ι, Yᵀ * Y = 1 ∧ X = liftY Y := by
  have hcol (i : Unit ⊕ ι) : X i (Sum.inl ()) = q i := by
    simpa [Matrix.mulVec, dotProduct, q, Fintype.sum_sum_type] using congrFun hfix i
  have hrow (j : ι) : X (Sum.inl ()) (.inr j) = 0 := by
    have h := congrFun (congrFun hX (Sum.inl ())) (Sum.inr j)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, hcol, q, Fintype.sum_sum_type,
      Matrix.one_apply] using h
  let Y : Mat ι := fun i j => X (.inr i) (.inr j)
  refine ⟨Y, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun hX (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_sum_type,
      hrow, Y] using h
  · ext i j
    rcases i with i | i <;> rcases j with j | j
    · cases i; cases j; simpa [liftY, q] using hcol (.inl ())
    · cases i; simpa [liftY] using hrow j
    · cases j; simpa [liftY, q] using hcol (.inr i)
    · rfl

/-- §6.1，分块迹计算。新增的一阶对角块给出一次双线性项。 -/
theorem scalar_trace (a b : ι → ℝ) (Y : Mat ι) :
    ((col a)ᵀ * Y * col b).trace = a ⬝ᵥ (Y *ᵥ b) := by
  rw [Matrix.mul_assoc]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, col,
    Matrix.mulVec, dotProduct]

/-- §6.1，分块迹计算。另一个对角块中的秩一项有相同的迹。 -/
theorem other_trace (a b : ι → ℝ) (Y : Mat ι) :
    (col a * (col b)ᵀ * Yᵀ).trace = a ⬝ᵥ (Y *ᵥ b) := by
  calc
    _ = ((col a * (col b)ᵀ * Yᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = ((Y * col b) * (col a)ᵀ).trace := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ((col a)ᵀ * (Y * col b)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simpa only [Matrix.mul_assoc] using scalar_trace a b Y

/-- §6.1，分块迹计算。把增阶矩阵的对角元分为新增坐标和原坐标两组。 -/
theorem trace_blocks (A : Mat Unit) (B : Matrix Unit ι ℝ) (C : Matrix ι Unit ℝ) (D : Mat ι) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

/-- §6.1，目标值恒等式。两块的迹之和恰为原迹项加两倍双线性项。 -/
theorem lift_objective (H K : Mat ι) (a b : ι → ℝ) (Y : Mat ι) :
    formTwo H K a b (liftY Y) = formOne H K a b Y := by
  simp [formTwo, formOne, liftY, augmented, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, trace_blocks, add_mul, Matrix.trace_add,
    scalar_trace, other_trace] <;> ring

/-- §6.1，双向对应。两种优化问题的所有可行目标值组成同一个集合。 -/
theorem feasible_values_eq (H K : Mat ι) (a b : ι → ℝ) :
    {r : ℝ | ∃ Y : Mat ι, Yᵀ * Y = 1 ∧ formOne H K a b Y = r} =
    {r : ℝ | ∃ X : Mat (Unit ⊕ ι), Xᵀ * X = 1 ∧ X *ᵥ q = q ∧ formTwo H K a b X = r} := by
  ext r
  constructor
  · rintro ⟨Y, hY, hr⟩
    exact ⟨liftY Y, (lift_feasible Y hY).1, (lift_feasible Y hY).2,
      (lift_objective H K a b Y).trans hr⟩
  · rintro ⟨X, hX, hfix, hr⟩
    obtain ⟨Y, hY, rfl⟩ := fixed_decomposition X hX hfix
    exact ⟨Y, hY, (lift_objective H K a b Y).symm.trans hr⟩

/-- §6.1，实际取到的最小值。任一实数在形式一是最小值，当且仅当它在形式二是最小值。 -/
theorem attained_minimum_iff (H K : Mat ι) (a b : ι → ℝ) (v : ℝ) :
    IsLeast {r : ℝ | ∃ Y : Mat ι, Yᵀ * Y = 1 ∧ formOne H K a b Y = r} v ↔
    IsLeast {r : ℝ | ∃ X : Mat (Unit ⊕ ι), Xᵀ * X = 1 ∧ X *ᵥ q = q ∧ formTwo H K a b X = r} v := by
  rw [feasible_values_eq H K a b]

/-- §6.1，两种形式的最优值。对同一可行值集合取下确界，得到 opt₁ = opt₂。 -/
theorem opt_one_eq_opt_two (H K : Mat ι) (a b : ι → ℝ) :
    sInf {r : ℝ | ∃ Y : Mat ι, Yᵀ * Y = 1 ∧ formOne H K a b Y = r} =
    sInf {r : ℝ | ∃ X : Mat (Unit ⊕ ι), Xᵀ * X = 1 ∧ X *ᵥ q = q ∧ formTwo H K a b X = r} :=
  congrArg sInf (feasible_values_eq H K a b)

/-- §6.1. For an orthogonal matrix, the first entry is one iff the first column
is the first basis vector. -/
theorem entry_one_iff_fixed (X : Mat (Unit ⊕ ι)) (hX : Xᵀ * X = 1) :
    X (.inl ()) (.inl ()) = 1 ↔ X *ᵥ q = q := by
  have hcol (i : Unit ⊕ ι) : (X *ᵥ q) i = X i (.inl ()) := by
    simp [Matrix.mulVec, dotProduct, q, Fintype.sum_sum_type]
  constructor
  · intro h
    have hsum : X (.inl ()) (.inl ()) ^ 2 + ∑ i : ι, X (.inr i) (.inl ()) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, pow_two]
        using congrFun (congrFun hX (.inl ())) (.inl ())
    rw [h] at hsum
    funext i
    rw [hcol]
    rcases i with i | i
    · cases i
      exact h
    · have hi : X (.inr i) (.inl ()) ^ 2 ≤ ∑ j : ι, X (.inr j) (.inl ()) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (X (.inr j) (.inl ()))) (Finset.mem_univ i)
      change X (.inr i) (.inl ()) = 0
      nlinarith
  · intro h
    simpa only [hcol] using congrFun h (.inl ())

/-- Corollary 1.2, (6.2). The bordered trace objective with the first entry fixed
has the original minimum. -/
theorem fixed_entry_minimum (H K : Mat ι) (a b : ι → ℝ) :
    sInf {r : ℝ | ∃ X : Mat (Unit ⊕ ι), Xᵀ * X = 1 ∧
      X (.inl ()) (.inl ()) = 1 ∧ formTwo H K a b X = r} =
    sInf {r : ℝ | ∃ Y : Mat ι, Yᵀ * Y = 1 ∧ formOne H K a b Y = r} := by
  rw [opt_one_eq_opt_two]
  congr 1
  ext r
  constructor
  · rintro ⟨X, hX, hfix, hr⟩
    exact ⟨X, hX, (entry_one_iff_fixed X hX).mp hfix, hr⟩
  · rintro ⟨X, hX, hfix, hr⟩
    exact ⟨X, hX, (entry_one_iff_fixed X hX).mpr hfix, hr⟩

/-- §1、§6.1，正交可行集的紧致性。每个分量属于闭区间 [-1,1]，正交等式给出闭子集。 -/
theorem orthogonal_compact : IsCompact {Y : Mat ι | Yᵀ * Y = 1} := by
  classical
  let box : Set (Mat ι) :=
    Set.univ.pi (fun _ : ι => Set.univ.pi (fun _ : ι => Set.Icc (-1 : ℝ) 1))
  have hc : IsCompact box :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  have hclosed : IsClosed {Y : Mat ι | Yᵀ * Y = 1} :=
    isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  apply hc.of_isClosed_subset hclosed
  intro Y hY i _ j _
  change Yᵀ * Y = 1 at hY
  have hsum : ∑ k, (Y k j) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using congrFun (congrFun hY j) j
  have hle : (Y i j) ^ 2 ≤ ∑ k, (Y k j) ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (Y k j)) (Finset.mem_univ i)
  rw [hsum] at hle
  exact ⟨by nlinarith [sq_nonneg (Y i j + 1)], by nlinarith [sq_nonneg (Y i j - 1)]⟩

/-- §1、§6.1，极值定理。实正交矩阵上的连续函数在可行点取到其下确界。 -/
theorem orthogonal_minimum (g : Mat ι → ℝ) (hg : Continuous g) :
    IsLeast (g '' {Y : Mat ι | Yᵀ * Y = 1}) (sInf (g '' {Y : Mat ι | Yᵀ * Y = 1})) := by
  have hne : ({Y : Mat ι | Yᵀ * Y = 1} : Set _).Nonempty := ⟨1, by simp⟩
  exact ((orthogonal_compact (ι := ι)).image hg).isLeast_sInf (hne.image g)

/-- §1、§6.1，目标的连续性。两个迹项均是矩阵元素的多项式。 -/
theorem form_one_continuous (H K : Mat ι) (a b : ι → ℝ) :
    Continuous (formOne H K a b) := by
  have htr : Continuous (fun Y : Mat ι => (H * Y * K * Yᵀ).trace) :=
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_mul
      continuous_id.matrix_transpose).matrix_trace
  have hbil : Continuous (fun Y : Mat ι => ((col a)ᵀ * Y * col b).trace) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_trace
  have hdot : Continuous (fun Y : Mat ι => a ⬝ᵥ (Y *ᵥ b)) := by
    simpa only [scalar_trace] using hbil
  exact htr.add (continuous_const.mul hdot)

/-- §1、§6.1，形式一最小值存在。可行值集合的下确界由一个正交矩阵实现。 -/
theorem form_one_attained (H K : Mat ι) (a b : ι → ℝ) :
    let S := {r : ℝ | ∃ Y : Mat ι, Yᵀ * Y = 1 ∧ formOne H K a b Y = r}
    IsLeast S (sInf S) :=
  orthogonal_minimum (formOne H K a b) (form_one_continuous H K a b)

/-- §6.1，形式二最小值存在。两种形式相同的可行值集合拥有同一个可取到的最小值。 -/
theorem form_two_attained (H K : Mat ι) (a b : ι → ℝ) :
    let S := {r : ℝ | ∃ X : Mat (Unit ⊕ ι), Xᵀ * X = 1 ∧ X *ᵥ q = q ∧ formTwo H K a b X = r}
    IsLeast S (sInf S) := by
  dsimp only
  rw [← feasible_values_eq H K a b]
  exact form_one_attained H K a b

#print axioms augmented_symmetric
#print axioms q_dot_q
#print axioms lift_feasible
#print axioms fixed_decomposition
#print axioms scalar_trace
#print axioms other_trace
#print axioms trace_blocks
#print axioms lift_objective
#print axioms feasible_values_eq
#print axioms attained_minimum_iff
#print axioms opt_one_eq_opt_two
#print axioms entry_one_iff_fixed
#print axioms fixed_entry_minimum
#print axioms orthogonal_compact
#print axioms orthogonal_minimum
#print axioms form_one_continuous
#print axioms form_one_attained
#print axioms form_two_attained

end

end RankOne.Forms
