import RankOne.AppendixData

/-! 附录 A 第 2 步。真实梯度块和按首列计算的 Frobenius 范数。 -/
namespace RankOne.AppendixBlock

open scoped BigOperators Matrix
open Matrix

noncomputable section
variable {n : ℕ}

/-- 附录 A 第 2 步。G⁽⁰⁾ 的一个三阶块由两个外积之差给出。 -/
def G₀ (u : Fin n → ℝ) (Q : Fin n → MatrixBridge.O3) (i j : Fin n) : Template.M3 :=
  fun r s => (if r = 0 then 2 * u j * (Q j).1 s 0 else 0)
    - (if s = 0 then 2 * u i * (Q i).1 r 0 else 0)

/-- 附录 A 第 2 步。由正交约束取得某一列的平方和。 -/
theorem colSquares (q : MatrixBridge.O3) (j : Fin 3) :
    ∑ i, (q.1 i j)^2 = 1 := by
  have hc : q.1.transpose * q.1 = 1 := q.2
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two]
    using congrArg (fun A : Template.M3 => A j j) hc

/-- 附录 A 第 2 步。由正交约束取得某一行的平方和。 -/
theorem rowSquares (q : MatrixBridge.O3) (i : Fin 3) :
    ∑ j, (q.1 i j)^2 = 1 := by
  have hc : q.1.transpose * q.1 = 1 := q.2
  have hr := Matrix.mul_eq_one_comm.mp hc
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two]
    using congrArg (fun A : Template.M3 => A i i) hr

/-- 附录 A 第 2 步。直接计算 G⁽⁰⁾ 的 Frobenius 范数平方，并保留交叉项的符号和系数。 -/
theorem G₀_norm_sq (u : Fin n → ℝ) (Q : Fin n → MatrixBridge.O3) (i j : Fin n) :
    (∑ r, ∑ s, (G₀ u Q i j r s)^2) =
      4 * (u i ^ 2 + u j ^ 2 - 2 * u i * u j * (Q i).1 0 0 * (Q j).1 0 0) := by
  have hi := colSquares (Q i) 0
  have hj := colSquares (Q j) 0
  norm_num [G₀, Fin.sum_univ_succ] at hi hj ⊢
  linear_combination 4 * (u i)^2 * hi + 4 * (u j)^2 * hj

/-- 附录 A 第 2 步。由 G⁽⁰⁾ 的实际条目平方定义 M⁽⁰⁾。 -/
def M₀ (t u : Fin n → ℝ) (Q : Fin n → MatrixBridge.O3) : ℝ :=
  pairs (fun i j => (∑ r, ∑ s, (G₀ u Q i j r s)^2)/(t i - t j)^2)

#print axioms colSquares
#print axioms rowSquares
#print axioms G₀_norm_sq

end
end RankOne.AppendixBlock
