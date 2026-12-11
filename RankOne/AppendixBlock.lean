import RankOne.GradientBlock

/-! 附录 A 第 2 步的逐块计算。大矩阵与 §4.1 共用同一坐标和目标函数。 -/
namespace RankOne.AppendixBlock

open scoped BigOperators Matrix
open Matrix

noncomputable section
variable {n : ℕ}

/-- 附录 A 第 2 步。计算两端为对角阵的二次迹项，得到各个条目平方的加权和。 -/
private theorem trace_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h k : ι → ℝ) (Y : Forms.Mat ι) :
    (diagonal h * Y * diagonal k * Y.transpose).trace =
      ∑ i, ∑ j, h i * k j * (Y i j)^2 := by
  change (∑ i, (diagonal h * Y * diagonal k * Y.transpose) i i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  ring

/-- 附录 A 第 2 步。单个三阶块的迹贡献分解为两个常数项和块内模板项。 -/
theorem trace_one_block (q : MatrixBridge.O3) (z u : ℝ) :
    (∑ p : Fin 3, ∑ r : Fin 3,
      (z + (p.val : ℝ) * u) * (-z + (r.val : ℝ)) * (q.1 p r)^2) =
    -3*z^2 + 3*z*(1-u) + u*(Template.phi q.1 - 4*q.1 0 0) := by
  have h₀ := rowSquares q 0
  have h₁ := rowSquares q 1
  have h₂ := rowSquares q 2
  have k₁ := colSquares q 1
  have k₂ := colSquares q 2
  rw [Template.phi_entries]
  norm_num [Fin.sum_univ_succ] at h₀ h₁ h₂ k₁ k₂ ⊢
  linear_combination (-z^2) * h₀ + (-z^2 - z*u) * h₁ +
    (-z^2 - 2*z*u) * h₂ + z * k₁ + (2*z) * k₂

/-- 附录 A 第 2 步。在 §4.1 的 H、K 上评价实际块对角矩阵的完整迹项。 -/
theorem packed_trace (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3) :
    (Spectrum.H t u T * pack Q * Spectrum.K t T * (pack Q).transpose).trace =
      ∑ i, (-3*(T*t i)^2 + 3*(T*t i)*(1-u i) +
        u i*(Template.phi (Q i).1 - 4*(Q i).1 0 0)) := by
  classical
  unfold Spectrum.H Spectrum.K
  rw [trace_entries]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← trace_one_block (Q i) (T*t i) (u i)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single i]
  · simp [pack, Spectrum.hDiag, Spectrum.kDiag]
  · intro j _ hji
    simp [pack, Ne.symm hji]
  · simp

/-- 附录 A 第 2 步。按§4.1 定义的 a、b 逐块展开一次项。 -/
theorem packed_linear (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3) :
    2 * (Spectrum.a t u T ⬝ᵥ ((pack Q).mulVec (Spectrum.b u))) =
      ∑ i, 2 * (2 + 3 / T^2 * ∑ j ∈ Finset.univ.erase i, u j/(t i-t j)^2) *
        u i * (Q i).1 0 0 := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Spectrum.a, packed_mulVec, Fin.sum_univ_succ]
  <;> ring

/-- 附录 A 第 2 步。一次项的 T⁻² 修正按无序点对重排后，两端的首项相加。 -/
private theorem packed_linear_pairs (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3) :
    2 * (Spectrum.a t u T ⬝ᵥ ((pack Q).mulVec (Spectrum.b u))) =
      (∑ i, 4 * u i * (Q i).1 0 0) +
        (6/T^2) * pairs (fun i j => Bridge.coupling u t i j * ((Q i).1 0 0 + (Q j).1 0 0)) := by
  classical
  let F := fun i j => Bridge.coupling u t i j * (Q i).1 0 0
  have hre (i : Fin n) : (∑ j ∈ Finset.univ.erase i, u j/(t i - t j)^2) =
      ∑ j, u j/(t i-t j)^2 := by
    simpa using Finset.sum_erase_add Finset.univ (fun j => u j/(t i-t j)^2) (Finset.mem_univ i)
  have hi (i : Fin n) :
      2*(2+3/T^2*(∑ j ∈ Finset.univ.erase i, u j/(t i-t j)^2))*u i*(Q i).1 0 0 =
      4*u i*(Q i).1 0 0 + (6/T^2) * ∑ j, F i j := by
    rw [hre]
    have scale : (u i * (Q i).1 0 0) * (∑ j, u j/(t i-t j)^2) = ∑ j, F i j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [F, Bridge.coupling]
      ring
    rw [← scale]
    ring
  have symmJ (i j : Fin n) : Bridge.coupling u t j i = Bridge.coupling u t i j := by
    unfold Bridge.coupling
    rw [show (t j - t i)^2 = (t i - t j)^2 by ring]
    ring
  have hp : (∑ i, ∑ j, F i j) =
      pairs (fun i j => Bridge.coupling u t i j * ((Q i).1 0 0 + (Q j).1 0 0)) := by
    rw [directed_pairs F (by intro i; simp [F, Bridge.coupling])]
    apply congrArg pairs
    funext i j
    dsimp [F]
    rw [symmJ i j]
    ring
  rw [packed_linear]
  simp only [hi, Finset.sum_add_distrib, ← Finset.mul_sum, hp]

/-- 附录 A 第 2 步。直接计算 C_T 中两个与 Q 无关的迹。 -/
private theorem offset_entries (t u : Fin n → ℝ) (T : ℝ) :
    MatrixBridge.offset u t T =
      (∑ i, (-3*(T*t i)^2 + 3*(T*t i)*(1-u i))) -
      (1/T^2) * pairs (fun i j =>
        (4*(u i^2+u j^2)+(9/2)*u i*u j)/(t i-t j)^2) := by
  let d := fun p : Fin n × Fin 3 => t p.1
  let a := fun p : Fin n × Fin 3 => u p.1*(p.2.val:ℝ)
  let b := fun p : Fin n × Fin 3 => (p.2.val:ℝ)
  have hd : ((diagonal d)^2).trace = ∑ i, 3 * (t i)^2 := by
    change (∑ p, ((diagonal d)^2) p p) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp [d, pow_two, Matrix.diagonal_mul_diagonal, Fin.sum_univ_succ]
    <;> ring
  have hab : (diagonal d * (diagonal b - diagonal a)).trace = ∑ i, 3*t i*(1-u i) := by
    change (∑ p, (diagonal d * (diagonal b - diagonal a)) p p) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp [d, a, b, Matrix.diagonal_mul, Matrix.sub_apply, Fin.sum_univ_succ]
    <;> ring
  change -(T^2) * ((diagonal d)^2).trace + T * (diagonal d * (diagonal b - diagonal a)).trace -
    (1/T^2)*pairs _ = _
  rw [hd, hab]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- 附录 A 第 2 步，式 (A.7)。在同一实际块矩阵上，原目标扣除 M⁽⁰⁾/T² 后严格等于 C_T+Ψ_T。 -/
theorem block_value (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3) :
    Forms.formOne (Spectrum.H t u T) (Spectrum.K t T)
      (Spectrum.a t u T) (Spectrum.b u) (pack Q) - M₀ t u Q / T^2 =
    MatrixBridge.offset u t T + Bridge.blockObjective u t T
      (fun q : MatrixBridge.O3 => Template.v q.1) (fun q => Template.phi q.1) Q := by
  classical
  let x := fun i => (Q i).1 0 0
  let base := fun i => -3*(T*t i)^2 + 3*(T*t i)*(1-u i)
  let lin := fun i j => Bridge.coupling u t i j * (x i + x j)
  let cst := fun i j => (4*(u i^2+u j^2)+(9/2)*u i*u j)/(t i-t j)^2
  let quad := fun i j => Bridge.coupling u t i j * Template.v (Q i).1 * Template.v (Q j).1
  have hnode : (∑ i, (base i + u i*(Template.phi (Q i).1 - 4*x i))) +
      (∑ i, 4*u i*x i) = (∑ i, base i) + ∑ i, u i*Template.phi (Q i).1 := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hpair : 6 * pairs lin - M₀ t u Q = -(pairs cst) + (1/2)*pairs quad := by
    unfold M₀ pairs
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j
    · simp only [if_pos h, G₀_norm_sq]
      dsimp [lin, cst, quad, x, Bridge.coupling, Template.v]
      ring
    · simp [h]
  have hf : Forms.formOne (Spectrum.H t u T) (Spectrum.K t T) (Spectrum.a t u T)
      (Spectrum.b u) (pack Q) =
      ((∑ i, base i) + ∑ i, u i*Template.phi (Q i).1) + 6/T^2 * pairs lin := by
    unfold Forms.formOne
    rw [packed_trace, packed_linear_pairs]
    change (∑ i, (base i + u i*(Template.phi (Q i).1 - 4*x i))) +
      ((∑ i, 4*u i*x i) + 6/T^2 * pairs lin) = _
    rw [← add_assoc, hnode]
  rw [hf, offset_entries]
  change _ = ((∑ i, base i) - 1/T^2 * pairs cst) +
    ((∑ i, u i*Template.phi (Q i).1) + pairs quad/(2*T^2))
  simp only [div_eq_mul_inv, _root_.mul_inv_rev] at hpair ⊢
  linear_combination (T^2)⁻¹ * hpair

#print axioms trace_one_block
#print axioms packed_trace
#print axioms packed_linear
#print axioms block_value

end
end RankOne.AppendixBlock
