import RankOne.AppendixData

namespace RankOne.AppendixKey
noncomputable section
open Matrix
open scoped Matrix BigOperators

variable {n : ℕ}
abbrev I (n : ℕ) := Fin n × Fin 3
abbrev M (n : ℕ) := Forms.Mat (I n)

def d (t : Fin n → ℝ) (p : I n) := t p.1
def da (u : Fin n → ℝ) (p : I n) := u p.1*(p.2.val : ℝ)
def db (p : I n) := (p.2.val : ℝ)
def trd (x y : I n → ℝ) (V : M n) := (diagonal x * V * diagonal y * Vᵀ).trace
def traceRest (t u : Fin n → ℝ) (T : ℝ) (V : M n) :=
  T * trd (d t) db V - T * trd (da u) (d t) V + trd (da u) db V

def pen (t : Fin n → ℝ) (T : ℝ) (V : M n) : ℝ :=
  ∑ p, ∑ q, T^2*(t p.1-t q.1)^2*(V p q)^2/2

def grad (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3) : M n :=
  fun p q => AppendixError.G t u T Q p.1 q.1 p.2 q.2

def S (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3) : M n :=
  fun p q => if p.1=q.1 then 0 else -(grad t u T Q p q)/(T^2*(t p.1-t q.1)^2)

def inner (A B : M n) := ∑ p, ∑ q, A p q*B p q
def innerDiag (A B : M n) := ∑ p, ∑ q, if p.1=q.1 then A p q*B p q else 0

def frob (A : M n) := Real.sqrt (∑ p, ∑ q, (A p q)^2)
def diagPart (A : M n) : M n := fun p q => if p.1=q.1 then A p q else 0

/-- 附录 A 第 1 步 (a) (1)。两个对角矩阵间的二次迹等于逐项的加权平方和。 -/
theorem trd_entries (x y : I n → ℝ) (V : M n) :
    trd x y V = ∑ i, ∑ j, x i*y j*(V i j)^2 := by
  change (∑ i, (diagonal x * V * diagonal y * Vᵀ) i i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.transpose_apply]
  ring

#print axioms trd_entries

end
end RankOne.AppendixKey
