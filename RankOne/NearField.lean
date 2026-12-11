import RankOne.NearKernel
import RankOne.Moments
import RankOne.BinomialMass

/-! §3.3 命题 3.4 的远簇求和与原稿的最终跨簇误差界。 -/
noncomputable section
open scoped BigOperators
namespace RankOne.NearField
open RankOne.Clusters RankOne.Points RankOne.Moments

/-- §3.3，命题 3.4：乘上远簇的 P 并求和后，主项精确为 γ+μ₁μ₃/cₗ²。 -/
theorem far_main {m : ℕ} (w : Fin m → ℕ) (l : Fin m) (hc : c w l ≠ 0)
    (hr : ∀ j : J m, r w j ≠ 0) :
    (∑ j : J m, P w (l,j)*(mu w 1/t w (l,j)^2)) =
      gamma w + mu w 1 * mu w 3 / c w l^2 := by
  let A := mu w 1
  change _ = A*(∑ j : J m, d (k m) j.val/r w j^2) +
    A*(∑ j : J m, d (k m) j.val/r w j^3)/c w l^2
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change (d (k m) j.val*(c w l^2+1/r w j)) * (A/(c w l*r w j)^2) = _
  field_simp [hc, hr j] <;> ring

/-- §3.3，命题 3.4：将近簇各点先相加，再逐个乘以远簇电量。 -/
theorem pairCoeff_reorder {m : ℕ} (w : Fin m → ℕ) (i l : Fin m) :
    pairCoeff w i l = ∑ z : J m, P w (l,z) *
      ∑ j : J m, P w (i,j)/(t w (l,z)-t w (i,j))^2 := by
  unfold pairCoeff
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold kernel
  rw [show (t w (i,j)-t w (l,z))^2 = (t w (l,z)-t w (i,j))^2 by ring]
  ring

/-- §3.3，命题 3.4：对整个远簇求和时，近簇残差由 5(k+1)2^(4k+5)γh⁸ 控制。 -/
theorem near_sum_bound {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i)
    (i l : Fin m) (hil : i < l) :
    |pairCoeff w i l - (gamma w + mu w 1 * mu w 3/c w l^2)| ≤
      5*((k m:ℝ)+1)*2^(4*k m+5)*gamma w*h w^8 := by
  let n := k m
  let x := c w i
  let y := c w l
  let A : ℝ := 5*((n:ℝ)+1)*2^(n+1)
  obtain ⟨hh,hkh,hfour⟩ := spacing w hm hw
  have hr (j : J m) : 1 ≤ r w j ∧ r w j ≤ 2 := by
    dsimp [r]
    have hj : (j.val:ℝ) ≤ k m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    constructor
    · linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) hh.le]
    · linarith [mul_le_mul_of_nonneg_right hj hh.le]
  let b := (h w)⁻¹
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hc (a : Fin m) : c w a = b^(4*(a.val+1)) := by simp [c,b]
  have hx : 1 ≤ x := by rw [show x = c w i from rfl, hc]; exact one_le_pow₀ hb
  have hx0 : 0 < x := by linarith
  have hnum : 0 ≤ A*x^(n+2) := by dsimp [A]; positivity
  have hy : 1 ≤ y := by rw [show y = c w l from rfl, hc]; exact one_le_pow₀ hb
  have hy0 : 0 < y := by linarith
  have hsep : 4*x ≤ y := by
    calc
      4*x ≤ b*x := mul_le_mul_of_nonneg_right hfour (by linarith)
      _ = b^(4*(i.val+1)+1) := by dsimp [x]; rw [hc, pow_succ]; ring
      _ ≤ y := by
        change _ ≤ c w l
        rw [hc]
        apply pow_le_pow_right₀ hb
        change i.val < l.val at hil
        omega
  have ht (z : J m) : y ≤ t w (l,z) := by
    change y ≤ y*r w z
    simpa using mul_le_mul_of_nonneg_left (hr z).1 hy0.le
  let R (z : J m) := (∑ j : J m, P w (i,j)/(t w (l,z)-t w (i,j))^2) -
    mu w 1/(t w (l,z))^2
  have hR (z : J m) : |R z| ≤ A*x^(n+2)/y^(n+2) := by
    have hlocal := inner_error w i (t w (l,z)) hh hkh (factorial_times_step w hm hw) hx
      (hsep.trans (ht z))
    exact hlocal.trans (div_le_div_of_nonneg_left hnum
      (pow_pos hy0 _) (pow_le_pow_left₀ hy0.le (ht z) _))
  have habsP (z : J m) : |P w (l,z)| ≤ |d n z.val| * (2*y^2) := by
    have hrpos := lt_of_lt_of_le zero_lt_one (hr z).1
    have hinv : 1/r w z ≤ 1 := (div_le_iff₀ hrpos).mpr (by simpa using (hr z).1)
    change |d n z.val*(y^2+1/r w z)| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ y^2+1/r w z)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    nlinarith [sq_nonneg (y-1)]
  have hmass : (∑ z : J m, |P w (l,z)|) ≤ 2^(n+1)*y^2 := by
    refine (Finset.sum_le_sum (fun z _ => habsP z)).trans_eq ?_
    rw [← Finset.sum_mul, RankOne.LockBounds.mass, pow_succ]
    ring
  have hdiff : pairCoeff w i l - (gamma w + mu w 1*mu w 3/c w l^2) =
      ∑ z : J m, P w (l,z)*R z := by
    rw [pairCoeff_reorder, ← far_main w l hy0.ne' (fun j => by linarith [(hr j).1]),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [R]; ring
  have he : |pairCoeff w i l - (gamma w + mu w 1*mu w 3/c w l^2)| ≤
      (2^(n+1)*y^2)*(A*x^(n+2)/y^(n+2)) := by
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ z : J m, |P w (l,z)| * (A*x^(n+2)/y^(n+2)) := by
        apply Finset.sum_le_sum
        intro z _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hR z) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hmass (div_nonneg hnum (pow_nonneg hy0.le _))
  have hcenter := center_power_bound w hm hw i l hil
  have hgammaBounds := gamma_bounds w hm hw
  have hgam := hgammaBounds.2.1.trans hgammaBounds.1
  rw [div_le_iff₀ (by positivity)] at hgam
  calc
    _ ≤ _ := he
    _ = (5*((n:ℝ)+1)*2^(2*n+2))*(x^(n+2)/y^n) := by
      dsimp [A]
      rw [show 2*n+2 = (n+1)+(n+1) by omega, pow_add (2:ℝ) (n+1) (n+1), pow_add y n 2]
      field_simp [hy0.ne'] <;> ring
    _ ≤ (5*((n:ℝ)+1)*2^(2*n+2))*(h w^(2*n+8)) :=
      mul_le_mul_of_nonneg_left hcenter (by positivity)
    _ = (5*((n:ℝ)+1)*2^(2*n+2)) * ((h w^(2*n))*h w^8) := by rw [pow_add (h w)]
    _ ≤ (5*((n:ℝ)+1)*2^(2*n+2)) * ((gamma w*2^(2*n+3))*h w^8) := by
      gcongr
    _ = _ := by
      change _ = 5*((n:ℝ)+1)*2^(4*n+5)*gamma w*h w^8
      rw [show 4*n+5 = (2*n+2)+(2*n+3) by omega, pow_add (2:ℝ) (2*n+2) (2*n+3)]
      ring

/-- §3.3，命题 3.4：远簇主项中保留的 μ₁μ₃/cₗ² 至多为 (k+2)γh⁸/2。 -/
theorem far_correction_bound {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i)
    (l : Fin m) :
    |mu w 1 * mu w 3 / c w l^2| ≤ (((k m:ℝ)+2)/2)*gamma w*h w^8 := by
  obtain ⟨hh,_,hfour⟩ := spacing w hm hw
  obtain ⟨hm1,_,hm3⟩ := moment_formulas w hm hw
  have hgam := gamma_pos w hm hw
  have hratio := (gamma_bounds w hm hw).2.2.2
  have hr (j : J m) : 0 < r w j := by dsimp [r]; positivity
  have hm1pos : 0 < mu w 1 := by
    rw [hm1]
    exact div_pos (by positivity) (Finset.prod_pos (fun j _ => hr j))
  have hnu : 0 ≤ nu w 2 := Finset.sum_nonneg (fun j _ => by positivity)
  have hm3nn : 0 ≤ mu w 3 := by rw [hm3]; positivity
  have hmul : mu w 1 * mu w 2 ≠ 0 := hgam.ne'
  have hm2ne : mu w 2 ≠ 0 := right_ne_zero_of_mul hmul
  let b := (h w)⁻¹
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hbp : 0 < b := by linarith
  have hc : c w l = b^(4*(l.val+1)) := by simp [c,b]
  have hcp : 0 < c w l := by rw [hc]; positivity
  have hsize : b^8 ≤ c w l^2 := by
    rw [hc, ← pow_mul]
    apply pow_le_pow_right₀ hb
    omega
  have hstep : (c w l^2)⁻¹ ≤ h w^8 := by
    have h := one_div_le_one_div_of_le (pow_pos hbp 8) hsize
    simpa [one_div, b] using h
  have hform : mu w 1*mu w 3 = gamma w*(mu w 3/mu w 2) := by
    unfold gamma
    field_simp [hm2ne] <;> ring
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hm1pos.le hm3nn) (sq_nonneg _)), hform, div_eq_mul_inv]
  calc
    _ ≤ (gamma w*(((k m:ℝ)+2)/2))*h w^8 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hratio hgam.le) hstep (by positivity) (by positivity)
    _ = _ := by ring

/-- §3.3，命题 3.4：原稿构造的每一对跨簇系数满足 |γᵢₗ−γ|≤γ/(4W²)。 -/
theorem intercluster {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i) :
    PairEstimate w := by
  let a : Fin m := ⟨0, by omega⟩
  have ht : 0 < total w :=
    (hw a).trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ a))
  exact pairEstimate_of_two_errors w (gamma_pos w hm hw).le (step_bound_four w ht)
    (near_sum_bound w hm hw) (far_correction_bound w hm hw)

#print axioms far_main
#print axioms pairCoeff_reorder
#print axioms near_sum_bound
#print axioms far_correction_bound
#print axioms intercluster

end RankOne.NearField
