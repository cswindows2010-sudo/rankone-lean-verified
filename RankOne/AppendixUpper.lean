import RankOne.LinearRemainder
import RankOne.AppendixCayley
import RankOne.StepPenalty

/-! 附录 A 第 1 步 (c)。把通用 Cayley 可行扰动、真实的关键恒等式和余项界接到原矩阵目标。 -/
namespace RankOne.AppendixUpper

open Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius
open AppendixKey
noncomputable section
variable {n : ℕ}

/-- 附录 A，范数记号。展开定义的平方和开根等于矩阵的 Frobenius 范数。 -/
theorem frob_eq_norm (A : M n) : frob A = ‖A‖ := by
  rw [frob,CayleyBounds.sum_sq,Real.sqrt_sq (norm_nonneg _)]

/-- 附录 A，惩罚记号。分配求和外的系数，两个表述的加权惩罚逐项相同。 -/
theorem penalty_eq (t : Fin n → ℝ) (T : ℝ) (A : M n) :
    CayleyBounds.penalty t T A = pen t T A := by
  simp only [CayleyBounds.penalty,pen,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- 附录 A 第 1 步 (a)、(c)。对原式构造的 S，其惩罚恰为原文的 M(Q)/T²。 -/
theorem pen_step (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3)
    (hT : T ≠ 0) (hinj : Function.Injective t) : pen t T (S t u T Q) = AppendixError.M t u T Q/T^2 :=
  StepPenalty.pen_step t u T hinj hT Q

/-- 附录 A 第 1 步 (c)。实际 Cayley 候选的目标余项恰为式 (A.1)中的 ω。 -/
theorem localError_eq (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3)
    (hT : T≠0) (hinj : Function.Injective t) :
    AppendixCayley.localError t u T Q = omega t u T Q (CayleyBounds.rotation (AppendixCayley.step t u T Q)) := by
  let S' := AppendixCayley.step t u T Q
  let V := CayleyBounds.rotation S'
  have hS : S'ᵀ = -S' := AppendixCayley.step_skew t u T Q
  have hX : ((1/2:ℝ) • S')ᵀ = -((1/2:ℝ) • S') := by simp [Matrix.transpose_smul,hS]
  have hV : Vᵀ*V=1 := Appendix.cayley_orthogonal _ hX
  have he := key_identity t u T hT hinj Q V hV
  rw [pen_step t u T Q hT hinj] at he
  change AppendixError.objective t u T (V*AppendixBlock.pack Q) -
    AppendixError.objective t u T (AppendixBlock.pack Q) + AppendixError.M t u T Q/T^2 -
    CayleyBounds.penalty t T ((V-1)-S') = omega t u T Q V
  rw [penalty_eq]
  change _ = pen t T ((V-1)-S') + omega t u T Q V at he
  linarith

/-- 附录 A 第 1 步 (c)，式 (A.4) 的逐点上界。每个块正交点都有实际正交可行点使目标至多增加 L¹⁸/T³。 -/
theorem upper (t u : Fin n → ℝ) (L T : ℝ)
    (hL : 16 ≤ L) (hn : 3*(n:ℝ) ≤ L) (hT : L^20 ≤ T)
    (ht : ∀ i, |t i| ≤ L) (hu : ∀ i, 0 ≤ u i) (huL : ∀ i, u i ≤ L)
    (hs : ∀ i j, i≠j → |t i-t j|⁻¹ ≤ L) (hinj : Function.Injective t) :
    ∀ Q, ∃ Y : AppendixError.Feasible n,
      AppendixError.objective t u T Y.1 ≤ AppendixError.corrected t u T Q + L^18/T^3 := by
  apply AppendixCayley.comparison_of_local_error t u L T hL hn hT hu huL ht hs
  intro Q
  let V := CayleyBounds.rotation (AppendixCayley.step t u T Q)
  have hTp := (pow_pos (show 0<L by linarith) 20).trans_le hT
  have h := LinearRemainder.omega_bound t u L T Q V hL hn hT ht hu huL hs
  change |AppendixCayley.localError t u T Q| ≤ L^4*T*(‖CayleyBounds.diagonalBlocks (V-1)‖+‖V-1‖^2)
  rw [localError_eq t u T Q (ne_of_gt hTp) hinj]
  simpa only [frob_eq_norm,diagPart,CayleyBounds.diagonalBlocks] using h

#print axioms frob_eq_norm
#print axioms penalty_eq
#print axioms pen_step
#print axioms localError_eq
#print axioms upper

end
end RankOne.AppendixUpper
