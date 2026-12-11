import Mathlib

namespace RankOne.LinearBasic
open Matrix
open scoped BigOperators Matrix
noncomputable section

abbrev I (n : ℕ) := Fin n × Fin 3
abbrev M (n : ℕ) := Matrix (I n) (I n) ℝ
def frob {n : ℕ} (A : M n) := Real.sqrt (∑ p, ∑ q, (A p q)^2)
variable {n : ℕ}

/-- 附录 A 第 1 步 (a)。Frobenius 范数的平方是所有元素的平方和。 -/
theorem frob_sq (A : M n) : frob A ^ 2 = ∑ p, ∑ q, (A p q)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- 附录 A 第 1 步 (a)。三阶块坐标总数为 3N，两重求和的绝对值和至多是 3N 倍的 Frobenius 范数。 -/
theorem entry_sum (R : M n) :
    (∑ p, ∑ q, |R p q|) ≤ (3*(n:ℝ)) * frob R := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (I n × I n))
    (fun _ => (1:ℝ)) (fun z => |R z.1 z.2|)
  have hcard : (Fintype.card (I n × I n) : ℝ) = (3*(n:ℝ))^2 := by
    simp [I, Fintype.card_prod, pow_two]
    <;> ring
  simpa [Fintype.sum_prod_type, sq_abs, frob, hcard, Real.sqrt_sq (by positivity : 0 ≤ 3*(n:ℝ)), mul_comm]
    using h

/-- 附录 A 第 1 步 (a)。对同一列用 2|xy|≤x²+y²，求和得到二次余项的 Frobenius 范数界。 -/
theorem quadratic_error_general (a b : I n → ℝ) (R : M n) (L : ℝ) (hL : 0 ≤ L)
    (ha : ∀ i, |a i| ≤ L) (hb : ∀ i, |b i| ≤ L) :
    |a ⬝ᵥ ((R*Rᵀ) *ᵥ b)| ≤ (3*(n:ℝ))*L^2*(frob R)^2 := by
  classical
  have expand : a ⬝ᵥ ((R*Rᵀ) *ᵥ b) =
      ∑ i, ∑ j, ∑ k, (a i*R i k)*(b j*R j k) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have each (i j k : I n) :
      |(a i*R i k)*(b j*R j k)| ≤ L^2/2*((R i k)^2+(R j k)^2) := by
    have hc := mul_le_mul (ha i) (hb j) (abs_nonneg _) hL
    have hprod := mul_le_mul_of_nonneg_right hc (mul_nonneg (abs_nonneg (R i k)) (abs_nonneg (R j k)))
    have hd := mul_nonneg (sq_nonneg L) (sq_nonneg (|R i k|-|R j k|))
    simp only [abs_mul]
    nlinarith only [hprod,hd,
      congrArg (fun x : ℝ => L^2*x) (sq_abs (R i k)),
      congrArg (fun x : ℝ => L^2*x) (sq_abs (R j k))]
  rw [expand]
  calc
    _ ≤ ∑ i : I n, ∑ j : I n, ∑ k : I n, L^2/2*((R i k)^2+(R j k)^2) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun k _ => each i j k
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← frob_sq]
      simp [I, Fintype.card_prod, ← Finset.mul_sum, ← frob_sq]
      <;> ring

#print axioms entry_sum
#print axioms quadratic_error_general
end
end RankOne.LinearBasic
