import RankOne.Packed

noncomputable section
open Matrix
open scoped Matrix BigOperators

namespace RankOne.AppendixError
variable {n : ℕ}

/-- 附录 A，矩阵 G。以实际的 a 和 Qb 写出第 (i,j) 块的条目。 -/
def G (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3)
    (i j : Fin n) (r s : Fin 3) : ℝ :=
  Spectrum.a t u T (i,r) * ((AppendixBlock.pack Q).mulVec (Spectrum.b u)) (j,s) -
    ((AppendixBlock.pack Q).mulVec (Spectrum.b u)) (i,r) * Spectrum.a t u T (j,s)

/-- §4.1，可行域类型。维数按块表示为 n×3。 -/
abbrev Feasible (n : ℕ) := {Y : Forms.Mat (Fin n × Fin 3) // Y.transpose * Y = 1}

/-- §4.1，实际矩阵上的目标。 -/
def objective (t u : Fin n → ℝ) (T : ℝ) (Y : Forms.Mat (Fin n × Fin 3)) : ℝ :=
  Forms.formOne (Spectrum.H t u T) (Spectrum.K t T) (Spectrum.a t u T) (Spectrum.b u) Y

/-- 附录 A，M(Q)。非对角梯度块的 Frobenius 范数平方除以点对距离平方。 -/
def M (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3) : ℝ :=
  ∑ i, ∑ j, if i < j then (∑ r, ∑ s, (G t u T Q i j r s)^2) / (t i-t j)^2 else 0

/-- 附录 A 第二、三步比较的共同基准 f(Q)−M(Q)/T²。 -/
def corrected (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3) : ℝ :=
  objective t u T (AppendixBlock.pack Q) - M t u T Q / T^2

end RankOne.AppendixError
end
