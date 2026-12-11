import RankOne.Clusters

/-! §3.2，平方和恒等式。用 Horner 递归证明差商是总次数至多 deg(p)−1
的二元多项式，再对其平方逐项应用带符号二项矩。整数次数界允许零多项式取负界。 -/

namespace RankOne.SOSPolynomial

open scoped BigOperators
open RankOne.Clusters
open Polynomial
noncomputable section

private inductive Repr (D : ℤ) : (ℝ → ℝ → ℝ) → Prop
  | zero : Repr D (fun _ _ => 0)
  | term (a b : ℕ) (c : ℝ) (h : (a : ℤ) + (b : ℤ) ≤ D) :
      Repr D (fun x y => c * x ^ a * y ^ b)
  | add {f g : ℝ → ℝ → ℝ} : Repr D f → Repr D g → Repr D (fun x y => f x y + g x y)

/-- §3.2，引理 3.1。增大次数上界仍然覆盖同一多项式。 -/
private theorem widen {D E : ℤ} {f} (hf : Repr D f) (h : D ≤ E) : Repr E f := by
  induction hf with
  | zero => exact Repr.zero
  | term a b c hdeg => exact Repr.term a b c (hdeg.trans h)
  | add _ _ ih ig => exact Repr.add ih ig

/-- §3.2，引理 3.1。乘以单项式时，总次数上界增加两个指数之和。 -/
private theorem shift {D : ℤ} {f} (hf : Repr D f) (a b : ℕ) (c : ℝ) :
    Repr (D + a + b) (fun x y => f x y * (c * x^a * y^b)) := by
  induction hf with
  | zero => simpa only [zero_mul] using (Repr.zero (D := D + a + b))
  | term i j z h =>
    have hdeg : ((i+a : ℕ) : ℤ) + ((j+b : ℕ) : ℤ) ≤ D+a+b := by omega
    convert (Repr.term (D := D+a+b) (i+a) (j+b) (z*c) hdeg) using 1
    funext x y
    simp only [pow_add]
    ring
  | add _ _ ih ig => simpa only [add_mul] using Repr.add ih ig

/-- §3.2，引理 3.1。两个二元多项式的乘积次数至多为两个界之和。 -/
private theorem multiply {D E : ℤ} {f g} (hf : Repr D f) (hg : Repr E g) :
    Repr (D+E) (fun x y => f x y * g x y) := by
  induction hg with
  | zero => simpa only [mul_zero] using (Repr.zero (D := D+E))
  | term a b c h => exact widen (shift hf a b c) (by omega)
  | add _ _ ih ig => simpa only [mul_add] using Repr.add ih ig

/-- §3.2，引理 3.1。差商在对角线上定义为导数。 -/
private def dd (p : Polynomial ℝ) (x y : ℝ) : ℝ :=
  if x = y then p.derivative.eval x else (p.eval x - p.eval y) / (x-y)

/-- §3.2，引理 3.1。Horner 的加常数步骤保持差商。 -/
private theorem dd_add_constant (p : Polynomial ℝ) (c : ℝ) : dd (p+C c) = dd p := by
  funext x y
  by_cases h : x = y <;> simp [dd, h, derivative_add] <;> ring

/-- §3.2，引理 3.1。Horner 的乘 X 步骤把差商改为 p(x)+y·p[x,y]。 -/
private theorem dd_mul_variable (p : Polynomial ℝ) :
    dd (p * X) = fun x y => p.eval x + dd p x y * y := by
  funext x y
  by_cases h : x = y
  · subst y
    simp [dd, derivative_mul]
    <;> ring
  · simp [dd, h]
    <;> field_simp [sub_ne_zero.mpr h]
    <;> ring

/-- §3.2，引理 3.1。以二元函数表示 p(x) 和 p[x,y]，各自的总次数至多为 deg(p) 和 deg(p)−1。 -/
private theorem degree_bounds (p : Polynomial ℝ) :
    Repr p.natDegree (fun x _ => p.eval x) ∧ Repr ((p.natDegree : ℤ)-1) (dd p) := by
  apply Polynomial.recOnHorner
    (M := fun q : Polynomial ℝ =>
      Repr q.natDegree (fun x _ => q.eval x) ∧ Repr ((q.natDegree : ℤ)-1) (dd q)) p
  · constructor
    · simpa using (Repr.zero (D := 0))
    · have hz : dd 0 = fun _ _ => 0 := by funext x y; simp [dd]
      rw [hz]
      exact Repr.zero
  · intro q c _ _ ih
    rw [Polynomial.natDegree_add_C, dd_add_constant]
    refine ⟨?_, ih.2⟩
    have hc : Repr (q.natDegree : ℤ) (fun _ _ => c) := by
      simpa using (Repr.term (D := q.natDegree) 0 0 c (by omega))
    simpa only [Polynomial.eval_add, Polynomial.eval_C] using Repr.add ih.1 hc
  · intro q hq ih
    have hx : Repr 1 (fun x _ => x) := by
      simpa using (Repr.term (D := 1) 1 0 1 (by norm_num))
    have hy : Repr 1 (fun _ y => y) := by
      simpa using (Repr.term (D := 1) 0 1 1 (by norm_num))
    rw [Polynomial.natDegree_mul_X hq, dd_mul_variable]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    constructor
    · simpa only [eval_mul, eval_X] using multiply ih.1 hx
    · have ht : Repr (q.natDegree : ℤ) (fun x y => dd q x y * y) := by
        simpa using multiply ih.2 hy
      exact Repr.add ih.1 ht

/-- §3.2，引理 3.1。总次数至多 2k−2 的任一二元多项式的加权双重求和为零。 -/
private theorem weighted_zero (k : ℕ) {D : ℤ} {f} (hf : Repr D f)
    (hD : D+2 ≤ 2*(k : ℤ)) :
    (∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1), d k i * d k j * f i j) = 0 := by
  induction hf with
  | zero => simp
  | term a b c h =>
    have hv := vanishing_double_moment k a b (by omega)
    calc
      _ = c * (∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
          d k i * d k j * (i : ℝ)^a * (j : ℝ)^b) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hv, mul_zero]
  | add _ _ ih ig => simp only [mul_add, Finset.sum_add_distrib, ih, ig, add_zero]

/-- §3.2，引理 3.1。插值多项式的差商平方双重求和为零，包括全部对角导数项。 -/
theorem doubleSumZero (k : ℕ) (p : Polynomial ℝ) (hdeg : p.natDegree ≤ k) :
    (∑ i : Fin (k+1), ∑ j : Fin (k+1),
      d k i.val * d k j.val *
        (if i = j then p.derivative.eval (i.val : ℝ) else
          (p.eval (i.val : ℝ) - p.eval (j.val : ℝ)) / ((i.val : ℝ) - j.val))^2) = 0 := by
  let F := fun i j : ℕ => d k i * d k j * (dd p i j * dd p i j)
  have hsum : (∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1), F i j) = 0 :=
    weighted_zero k (multiply (degree_bounds p).2 (degree_bounds p).2) (by omega)
  calc
    _ = ∑ i : Fin (k+1), ∑ j : Fin (k+1), F i.val j.val := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j
        simp [F, dd, pow_two]
      · have hR : (i.val : ℝ) ≠ (j.val : ℝ) := by
          intro h
          apply hij
          apply Fin.ext
          exact_mod_cast h
        simp only [F, dd, if_neg hij, if_neg hR, pow_two]
    _ = ∑ i : Fin (k+1), ∑ j ∈ Finset.range (k+1), F i.val j :=
      Finset.sum_congr rfl (fun i _ => Fin.sum_univ_eq_sum_range (F i.val) _)
    _ = ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1), F i j :=
      Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range (k+1), F i j) _
    _ = 0 := hsum

/-- §3.2，引理 3.1。对原文的节点、符号与次数界，给出平方和恒等式。 -/
theorem sos_identity (k : ℕ) (z : Fin (k+1) → Bool) (p : Polynomial ℝ)
    (hdeg : p.natDegree ≤ k) (hp : ∀ i : Fin (k+1), p.eval (i.val : ℝ) = (signZ (z i) : ℝ)) :
    lambda k z = (1/4 : ℝ) * ∑ i : Fin (k+1), d k i.val ^ 2 * (p.derivative.eval (i.val : ℝ))^2 :=
  sos_of_double_sum k z p hp (doubleSumZero k p hdeg)

/-- §3.2，引理 3.1。符号不全相同时，Λ 至少为 1/(k!)²。 -/
theorem nonconstant_gap (k : ℕ) (z : Fin (k+1) → Bool) (hn : ¬∃ b : Bool, ∀ i, z i = b) :
    1/(k.factorial : ℝ)^2 ≤ lambda k z := by
  obtain ⟨p, ⟨hd, hp⟩, _⟩ := interpolation_existsUnique k z
  exact lambda_gap_of_sos k z p hd hp (sos_identity k z p hd hp) hn

#print axioms doubleSumZero
#print axioms sos_identity
#print axioms nonconstant_gap

end
end RankOne.SOSPolynomial
