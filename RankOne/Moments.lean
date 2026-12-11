import RankOne.Points

/-! §3.3，等距点的三个倒数矩及命题 3.4 使用的两个常数界。 -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace RankOne.Moments
open RankOne.Clusters RankOne.Points

private def sumPole (n : ℕ) (g : ℝ) (a : ℕ → ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), a j / (x+(j:ℝ)*g)^p

private def den (b : ℕ) (g x : ℝ) : ℝ := ∏ j ∈ Finset.range b, (x+(j:ℝ)*g)

/-- §3.3，式 (mu)。对分母的正整数次幂逐项求导，得到下一阶的倒数矩。 -/
private theorem sumPole_deriv (n p : ℕ) (g : ℝ) (a : ℕ → ℝ) {x : ℝ}
    (hg : 0 < g) (hx : 0 < x) :
    HasDerivAt (sumPole n g a (p+1))
      (-((p+1:ℕ):ℝ)*sumPole n g a (p+2) x) x := by
  unfold sumPole
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  have ht : 0 < x+(j:ℝ)*g := by positivity
  have hlin : HasDerivAt (fun t : ℝ => t+(j:ℝ)*g) 1 x := by
    simpa using (hasDerivAt_id x).add_const ((j:ℝ)*g)
  have hquot := (hasDerivAt_const x (a j)).fun_div (hlin.pow (p+1))
    (pow_ne_zero _ ht.ne')
  convert hquot using 1 <;>
    simp [pow_succ, Nat.cast_add, Nat.cast_one] <;>
    field_simp [ht.ne', pow_ne_zero p ht.ne'] <;> ring

/-- §3.3，式 (mu)。分母乘积的导数等于该乘积乘上各因子倒数之和。 -/
private theorem den_deriv (b : ℕ) (g : ℝ) {x : ℝ} (hg : 0 < g) (hx : 0 < x) :
    HasDerivAt (den b g)
      (den b g x * ∑ j ∈ Finset.range b, (x+(j:ℝ)*g)⁻¹) x := by
  induction b with
  | zero => simpa [den] using (hasDerivAt_const x (1:ℝ))
  | succ b ih =>
    have ht : 0 < x+(b:ℝ)*g := by positivity
    have hlin : HasDerivAt (fun t : ℝ => t+(b:ℝ)*g) 1 x := by
      simpa using (hasDerivAt_id x).add_const ((b:ℝ)*g)
    convert ih.fun_mul hlin using 1
    · funext t; simp [den, Finset.prod_range_succ]
    · rw [Finset.sum_range_succ]
      simp only [den, Finset.prod_range_succ, mul_one]
      field_simp [ht.ne'] <;> ring <;> simp [mul_comm]

/-- §3.3，式 (mu)。在任意正实数 x 处求值，给出第一、第二、第三倒数矩的闭式。 -/
private theorem moment_formula_at (n : ℕ) (g : ℝ) (hg : 0 < g) (x : ℝ) (hx : 0 < x) :
    sumPole n g (d n) 1 x = (n.factorial:ℝ)*g^n/den (n+1) g x ∧
    sumPole n g (d n) 2 x = sumPole n g (d n) 1 x * sumPole n g (fun _ => 1) 1 x ∧
    2*sumPole n g (d n) 3 x = sumPole n g (d n) 1 x *
      ((sumPole n g (fun _ => 1) 1 x)^2 + sumPole n g (fun _ => 1) 2 x) := by
  let A := (n.factorial:ℝ)*g^n
  let S := sumPole n g (d n)
  let V := sumPole n g (fun _ => 1)
  let D := den (n+1) g
  have hD (t : ℝ) (ht : 0 < t) : 0 < D t := Finset.prod_pos (fun j _ => by positivity)
  have form1 (t : ℝ) (ht : 0 < t) : S 1 t = A/D t := by
    have sep (j : ℕ) (_ : j ∈ Finset.range (n+1)) : t ≠ 0+(j:ℝ)*(-g) := by
      have hnn : 0 ≤ (j:ℝ)*g := by positivity
      linarith
    have hp := partial_fraction n 0 (-g) t (neg_ne_zero.mpr hg.ne') sep
    have hnum : (-1:ℝ)^n*(n.factorial:ℝ)*(-g)^n = A := by
      calc
        _ = (n.factorial:ℝ)*((-1)*(-g))^n := by rw [mul_pow]; ring
        _ = A := by simp [A]
    simpa only [S, sumPole, D, den, pow_one, sub_zero, mul_neg, sub_neg_eq_add, hnum] using hp
  have der1 (t : ℝ) (ht : 0 < t) (a : ℕ → ℝ) :
      HasDerivAt (sumPole n g a 1) (-(sumPole n g a 2 t)) t := by
    simpa using sumPole_deriv n 0 g a hg ht
  have form2 (t : ℝ) (ht : 0 < t) : S 2 t = S 1 t * V 1 t := by
    have hd : HasDerivAt D (D t*V 1 t) t := by
      simpa [D, V, sumPole, pow_one, one_div] using den_deriv (n+1) g hg ht
    have he : HasDerivAt (S 1) (-(A*(D t*V 1 t))/(D t)^2) t := by
      have hq := (hasDerivAt_const t A).fun_div hd (hD t ht).ne'
      apply (show HasDerivAt (fun z : ℝ => A/D z) (-(A*(D t*V 1 t))/(D t)^2) t by
        simpa using hq).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with z hz
      exact form1 z hz
    have eqn := (der1 t ht (d n)).unique he
    change -(S 2 t) = _ at eqn
    rw [neg_div] at eqn
    calc
      S 2 t = A*(D t*V 1 t)/(D t)^2 := neg_inj.mp eqn
      _ = S 1 t * V 1 t := by
        rw [form1 t ht]
        field_simp [(hD t ht).ne'] <;> ring
  refine ⟨form1 x hx, form2 x hx, ?_⟩
  have hprod := (der1 x hx (d n)).fun_mul (der1 x hx (fun _ => 1))
  have hs : HasDerivAt (S 2) (-(S 2 x)*V 1 x + S 1 x*(-V 2 x)) x := by
    apply hprod.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact form2 z hz
  have hnext := (sumPole_deriv n 1 g (d n) hg hx).unique hs
  change -((1+1:ℕ):ℝ)*S 3 x = -(S 2 x)*V 1 x + S 1 x*(-V 2 x) at hnext
  rw [form2 x hx] at hnext
  change 2*S 3 x = S 1 x*((V 1 x)^2+V 2 x)
  norm_num at hnext
  linear_combination -hnext

def nu {m : ℕ} (w : Fin m → ℕ) (p : ℕ) : ℝ := ∑ j : J m, 1 / (r w j)^p

/-- §3.3，式 (mu)。以论文的 r、h、μ、ν 表述三个倒数矩的等式。 -/
theorem moment_formulas {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i) :
    mu w 1 = ((k m).factorial:ℝ)*(h w)^(k m)/(∏ j : J m, r w j) ∧
    mu w 2 = mu w 1 * nu w 1 ∧
    mu w 3 = (1/2:ℝ) * mu w 1 * ((nu w 1)^2+nu w 2) := by
  have hS (p : ℕ) : mu w p = sumPole (k m) (h w) (d (k m)) p 1 :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ => d (k m) j / (1+(j:ℝ)*h w)^p) (k m+1)
  have hV (p : ℕ) : nu w p = sumPole (k m) (h w) (fun _ => 1) p 1 :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ => 1 / (1+(j:ℝ)*h w)^p) (k m+1)
  have hP : (∏ j : J m, r w j) = den (k m+1) (h w) 1 :=
    Fin.prod_univ_eq_prod_range (fun j : ℕ => 1+(j:ℝ)*h w) _
  obtain ⟨h1,h2,h3⟩ := moment_formula_at (k m) (h w) (spacing w hm hw).1 1 (by norm_num)
  simp only [hS, hV, hP]
  exact ⟨h1, h2, by linarith only [h3]⟩

/-- §3.3，式 (3.10)。γ 的两级显式下界及第三、第二倒数矩之比的上界。 -/
theorem gamma_bounds {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i) :
    ((((k m).factorial:ℝ)*(h w)^(k m)/(2:ℝ)^(k m+1))^2 * (((k m:ℝ)+1)/2)
      ≤ gamma w) ∧
    ((h w)^(2*k m) / (2:ℝ)^(2*k m+3) ≤
      ((((k m).factorial:ℝ)*(h w)^(k m)/(2:ℝ)^(k m+1))^2 * (((k m:ℝ)+1)/2))) ∧
    (0 < (h w)^(2*k m) / (2:ℝ)^(2*k m+3)) ∧
    (mu w 3 / mu w 2 ≤ ((k m:ℝ)+2)/2) := by
  obtain ⟨hh, hkh, _⟩ := spacing w hm hw
  obtain ⟨h1,h2,h3⟩ := moment_formulas w hm hw
  have hr (j : J m) : 1 ≤ r w j ∧ r w j ≤ 2 := by
    have hj : (j.val:ℝ) ≤ k m := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
    have hj0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) hh.le
    have hjk := mul_le_mul_of_nonneg_right hj hh.le
    dsimp [r]; constructor <;> linarith
  have hrt (j : J m) : 0 < r w j := lt_of_lt_of_le zero_lt_one (hr j).1
  have hp : 0 < ∏ j : J m, r w j := Finset.prod_pos (fun j _ => hrt j)
  have hp2 : (∏ j : J m, r w j) ≤ (2:ℝ)^(k m+1) := by
    calc
      _ ≤ ∏ _j : J m, (2:ℝ) := Finset.prod_le_prod (fun j _ => (hrt j).le) (fun j _ => (hr j).2)
      _ = _ := by simp [J]
  let A := ((k m).factorial:ℝ)*(h w)^(k m)
  have ha : 0 < A := by dsimp [A]; positivity
  have hm1 : 0 < mu w 1 := by rw [h1]; exact div_pos ha hp
  have hlow : A/(2:ℝ)^(k m+1) ≤ mu w 1 := by
    rw [h1]; exact div_le_div_of_nonneg_left ha.le hp hp2
  have hsep (j : J m) : (1/2:ℝ) ≤ 1/r w j := by
    apply (le_div_iff₀ (hrt j)).mpr
    linarith [(hr j).2]
  have hle1 (j : J m) : 1/r w j ≤ 1 := by
    rw [div_le_iff₀ (hrt j), one_mul]; exact (hr j).1
  have hle2 (j : J m) : 1/r w j^2 ≤ 1/r w j := by
    apply div_le_div_of_nonneg_left zero_le_one (hrt j)
    nlinarith only [mul_nonneg (hrt j).le (sub_nonneg.mpr (hr j).1)]
  have hνlo : ((k m:ℝ)+1)/2 ≤ nu w 1 := by
    calc
      _ = ∑ _j : J m, (1/2:ℝ) := by simp [J] <;> ring
      _ ≤ nu w 1 := by simpa [nu] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hsep j)
  have hνhi : nu w 1 ≤ (k m:ℝ)+1 := by
    calc
      _ ≤ ∑ _j : J m, (1:ℝ) := by simpa [nu] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hle1 j)
      _ = _ := by simp [J]
  have hν2 : nu w 2 ≤ nu w 1 := by
    simpa [nu] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hle2 j)
  have hνpos : 0 < nu w 1 := by linarith [Nat.cast_nonneg (α := ℝ) (k m)]
  have hm2 : 0 < mu w 2 := by rw [h2]; exact mul_pos hm1 hνpos
  have hg : gamma w = (mu w 1)^2 * nu w 1 := by
    unfold gamma; rw [h2]; ring
  have hfirst : (A/(2:ℝ)^(k m+1))^2 * (((k m:ℝ)+1)/2) ≤ gamma w := by
    rw [hg]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hlow 2) hνlo
      (by positivity) (sq_nonneg _)
  refine ⟨hfirst, ?_, by positivity, ?_⟩
  · have hf : 1 ≤ ((k m).factorial:ℝ) := by
      exact_mod_cast (show 1 ≤ (k m).factorial from Nat.factorial_pos _)
    have hsmall : (h w)^(k m) ≤ A := by
      dsimp [A]; nlinarith only [mul_nonneg (sub_nonneg.mpr hf) (pow_pos hh (k m)).le]
    calc
      (h w)^(2*k m)/(2:ℝ)^(2*k m+3) =
          ((h w)^(k m)/(2:ℝ)^(k m+1))^2 * (1/2) := by
            simp only [show 2*k m = k m+k m by omega, pow_add, pow_one]
            field_simp <;> ring
      _ ≤ (A/(2:ℝ)^(k m+1))^2 * (((k m:ℝ)+1)/2) := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right hsmall (by positivity)) 2) _ (by norm_num) (sq_nonneg _)
        linarith [Nat.cast_nonneg (α := ℝ) (k m)]
  · rw [div_le_iff₀ hm2, h2, h3]
    have hv := mul_nonneg (sub_nonneg.mpr hνhi) hνpos.le
    have hcomb : (nu w 1)^2+nu w 2 ≤ ((k m:ℝ)+2)*nu w 1 := by
      nlinarith only [hv, hν2]
    nlinarith only [mul_le_mul_of_nonneg_left hcomb hm1.le]

#print axioms moment_formulas
#print axioms gamma_bounds

end RankOne.Moments
