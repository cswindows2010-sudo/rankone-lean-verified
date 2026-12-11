import Mathlib

/-! 附录 A 第 1 步 (b)。证明实方阵左极分解中正交因子的存在，包括奇异块。
在正平方根的像空间上先定义一个等距映射，再把它延拓到整个空间。 -/
noncomputable section
open Matrix
open scoped Matrix MatrixOrder
namespace RankOne.Polar

/-- 附录 A，极分解的像空间步骤。具有相同逐向量范数的线性映射通过一个全空间等距映射相连。 -/
theorem extend_from_range {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f g : E →ₗ[ℝ] E) (hn : ∀ x, ‖f x‖ = ‖g x‖) :
    ∃ l : E →ₗᵢ[ℝ] E, ∀ x, l (g x) = f x := by
  classical
  have fiber {x y : E} (hxy : g x = g y) : f x = f y := by
    have h := hn (x-y)
    simpa [map_sub, hxy, sub_eq_zero] using h
  let pick (z : LinearMap.range g) : E := z.property.choose
  have pick_eq (z : LinearMap.range g) : g (pick z) = z := z.property.choose_spec
  let p : LinearMap.range g →ₗᵢ[ℝ] E := {
    toFun := fun z => f (pick z)
    map_add' := by
      intro z y
      rw [← map_add]
      apply fiber
      rw [map_add, pick_eq, pick_eq, pick_eq] <;> rfl
    map_smul' := by
      intro a z
      change f (pick (a • z)) = a • f (pick z)
      rw [← map_smul]
      apply fiber
      rw [map_smul, pick_eq, pick_eq] <;> rfl
    norm_map' := by
      intro z
      change ‖f (pick z)‖ = ‖z‖
      rw [hn, pick_eq] <;> rfl }
  refine ⟨p.extend, fun x => ?_⟩
  let z : LinearMap.range g := ⟨g x, ⟨x,rfl⟩⟩
  change p.extend z = f x
  rw [p.extend_apply]
  exact fiber (pick_eq z)

variable {n : Type*} [Fintype n] [DecidableEq n]
private abbrev M (n : Type*) := Matrix n n ℝ
private abbrev V (n : Type*) := EuclideanSpace ℝ n

/-- 附录 A，矩阵算子乘法。欧氏坐标下矩阵乘法作用于向量等于复合。 -/
private theorem lin_mul (A B : M n) (x : V n) :
    (A*B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]

/-- 附录 A，Gram 矩阵。两个像向量的内积由 AᵀA 给出。 -/
private theorem gram_inner (A : M n) (x y : V n) :
    inner ℝ (A.toEuclideanLin x) (A.toEuclideanLin y) =
    inner ℝ x ((A.conjTranspose*A).toEuclideanLin y) := by
  rw [lin_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- 附录 A，等 Gram 矩阵。实方阵具有相同的列内积时，其中一个是另一个左乘正交矩阵。 -/
theorem equal_gram (A B : M n) (h : A.conjTranspose*A = B.conjTranspose*B) :
    ∃ U : M n, U.conjTranspose*U = 1 ∧ U*B = A := by
  have hn (x : V n) : ‖A.toEuclideanLin x‖ = ‖B.toEuclideanLin x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, gram_inner, gram_inner, h]
  obtain ⟨L,hL⟩ := extend_from_range A.toEuclideanLin B.toEuclideanLin hn
  let U : M n := Matrix.toEuclideanLin.symm L.toLinearMap
  have hU : U.toEuclideanLin = L.toLinearMap := LinearEquiv.apply_symm_apply _ _
  refine ⟨U, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℝ
    intro y
    calc
      inner ℝ y ((U.conjTranspose*U).toEuclideanLin x) =
          inner ℝ (U.toEuclideanLin y) (U.toEuclideanLin x) := (gram_inner U y x).symm
      _ = inner ℝ y x := by rw [hU]; exact L.inner_map_map _ _
      _ = _ := by simp [Matrix.toEuclideanLin_apply]
  · apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    rw [lin_mul, hU]
    exact hL x

/-- 附录 A 第 1 步 (b)的左极分解。任一实方阵 Y 写成 (YYᵀ) 的正平方根乘一个正交矩阵。 -/
theorem left_polar (Y : M n) :
    ∃ Q : M n, Q.transpose * Q = 1 ∧
      Y = CFC.sqrt (Y * Y.transpose) * Q ∧ (CFC.sqrt (Y * Y.transpose)).PosSemidef := by
  let P := CFC.sqrt (Y*Y.conjTranspose)
  have hpos : (Y*Y.conjTranspose).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Y
  have hP : P.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hP2 : P*P = Y*Y.conjTranspose :=
    CFC.sqrt_mul_sqrt_self _ hpos.nonneg
  have htr : P.conjTranspose = P := hP.isHermitian
  obtain ⟨U,hu,hey⟩ := equal_gram Y.conjTranspose P (by rw [conjTranspose_conjTranspose, htr, hP2])
  have he := congrArg Matrix.conjTranspose hey
  have hy : Y = P*U.conjTranspose := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, htr] using he.symm
  have hqo : U*U.conjTranspose = 1 := mul_eq_one_comm.mp hu
  refine ⟨U.conjTranspose, ?_, ?_, ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_transpose] using hqo
  · simpa only [P, Matrix.conjTranspose_eq_transpose_of_trivial] using hy
  · simpa only [P, Matrix.conjTranspose_eq_transpose_of_trivial] using hP

#print axioms extend_from_range
#print axioms equal_gram
#print axioms left_polar

end RankOne.Polar
