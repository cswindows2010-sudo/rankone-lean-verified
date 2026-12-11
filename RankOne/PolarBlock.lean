import RankOne.Polar
import RankOne.PolarDeficit
import RankOne.KeyData

/-! 附录 A 第 1 步 (b)，把每个真实对角块的极分解拼回论文的同一个块矩阵。 -/
noncomputable section
open Matrix
open scoped BigOperators Matrix MatrixOrder
namespace RankOne.PolarBlock
open RankOne.PolarDeficit

variable {n : ℕ}
abbrev Full (n : ℕ) := Forms.Mat (Fin n × Fin 3)

/-- 附录 A 第 1 步 (b)。右乘块对角正交矩阵的转置，只在每个块的右侧乘相应的三阶矩阵。 -/
theorem block_packed_right (Y : Full n) (Q : Fin n → MatrixBridge.O3) (i j : Fin n) :
    block (Y*(AppendixBlock.pack Q).transpose) i j = block Y i j*(Q j).1.transpose := by
  classical
  ext a b
  change (Y*(AppendixBlock.pack Q).transpose) (i,a) (j,b) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp [block, AppendixBlock.pack, Matrix.mul_apply, Matrix.transpose_apply]
  · intro k _ hkj
    simp [AppendixBlock.pack, Matrix.transpose_apply, Ne.symm hkj]
  · simp

/-- 附录 A 第 1 步 (b)。每个可行 Y 都有一组极分解正交块，使 V=YQᵀ 的对角块半正定并满足两个误差界。 -/
theorem exists_polar_blocks (Y : Full n) (hY : Y.transpose*Y=1) :
    ∃ Q : Fin n → MatrixBridge.O3,
      let V := Y*(AppendixBlock.pack Q).transpose
      V*V.transpose=1 ∧ (∀ i, (block V i i).PosSemidef) ∧
      Real.sqrt (∑ i, frobSq (block V i i-1)) ≤ offEnergy V ∧
        frobSq (V-1) ≤ 2*offEnergy V := by
  classical
  choose q ho hy hp using fun i : Fin n => Polar.left_polar (block Y i i)
  let Q (i : Fin n) : MatrixBridge.O3 := ⟨q i, ho i⟩
  let V := Y*(AppendixBlock.pack Q).transpose
  have hV : V*V.transpose=1 := by
    let K := AppendixBlock.pack Q
    have hk : K.transpose*K=1 := AppendixBlock.pack_orthogonal Q
    change (Y*K.transpose)*(Y*K.transpose).transpose=1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      _ = Y*(K.transpose*K)*Y.transpose := by noncomm_ring
      _ = 1 := by rw [hk, mul_one]; exact mul_eq_one_comm.mp hY
  have hpos (i : Fin n) : (block V i i).PosSemidef := by
    rw [show block V i i = block Y i i*(q i).transpose from block_packed_right Y Q i i]
    let P := CFC.sqrt (block Y i i*(block Y i i).transpose)
    have he : block Y i i*(q i).transpose = P := by
      calc
        _ = (P*q i)*(q i).transpose := congrArg (fun M : Template.M3 => M*(q i).transpose) (hy i)
        _ = P := by rw [mul_assoc, mul_eq_one_comm.mp (ho i), mul_one]
    rw [he]
    exact hp i
  exact ⟨Q,hV,hpos,block_remainder_bounds V hV hpos⟩

/-- 附录 A 第 1 步 (b)。论文中 R 的对角块部分范数等于逐块平方求和后开方。 -/
theorem diagPart_norm (V : Full n) :
    AppendixKey.frob (AppendixKey.diagPart (V-1)) =
      Real.sqrt (∑ i, frobSq (block V i i-1)) := by
  classical
  unfold AppendixKey.frob
  apply congrArg Real.sqrt
  simp only [AppendixKey.I, Fintype.sum_prod_type, frobSq]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single i]
  · simp [AppendixKey.diagPart, block, Matrix.one_apply]
  · intro j _ hji
    simp [AppendixKey.diagPart, Ne.symm hji]
  · simp

/-- 附录 A，下界所用的实际见证。任意原问题可行解 Y 都产生分解 Y=VQ 与两个原文范数界。 -/
theorem polar_witness (Y : AppendixError.Feasible n) :
    ∃ Q : Fin n → MatrixBridge.O3, ∃ V : AppendixKey.M n,
      Y.1 = V*AppendixBlock.pack Q ∧ V.transpose*V=1 ∧
      AppendixKey.frob (AppendixKey.diagPart (V-1)) ≤ offEnergy V ∧
      (AppendixKey.frob (V-1))^2 ≤ 2*offEnergy V := by
  obtain ⟨Q,hV,_hP,hdiag,hall⟩ := exists_polar_blocks Y.1 Y.2
  let V := Y.1*(AppendixBlock.pack Q).transpose
  refine ⟨Q,V,?_,mul_eq_one_comm.mp hV,?_,?_⟩
  · change Y.1 = (Y.1*(AppendixBlock.pack Q).transpose)*AppendixBlock.pack Q
    rw [mul_assoc,AppendixBlock.pack_orthogonal,mul_one]
  · rwa [diagPart_norm]
  · change (Real.sqrt (frobSq (V-1)))^2 ≤ 2*offEnergy V
    have hnonneg : 0 ≤ frobSq (V-1) :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg ((V-1) i j)))
    rw [Real.sq_sqrt hnonneg]
    exact hall

#print axioms block_packed_right
#print axioms exists_polar_blocks
#print axioms diagPart_norm
#print axioms polar_witness

end RankOne.PolarBlock
