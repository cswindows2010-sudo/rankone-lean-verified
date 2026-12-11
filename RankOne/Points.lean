import RankOne.Clusters

/-! §3.1、§3.3：原文点坐标的分离、正电量与正能隙。 -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace RankOne.Points
open RankOne.Clusters

/-- §3.1，式 (3.1)。给定正整数划分输入，步长为正，簇宽不超过一倍，逆步长至少为四。 -/
theorem spacing {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i) :
    0 < h w ∧ (k m : ℝ) * h w ≤ 1 ∧ 4 ≤ (h w)⁻¹ := by
  let i : Fin m := ⟨0, by omega⟩
  have hsum : w i ≤ total w :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i)
  have htotN : 1 ≤ total w := (hw i).trans_le hsum
  have ht : (1 : ℝ) ≤ total w := by exact_mod_cast htotN
  have hfN : 1 ≤ (k m).factorial := Nat.factorial_pos (k m)
  have hf : (1 : ℝ) ≤ (k m).factorial := by exact_mod_cast hfN
  let D : ℝ := 2^(k m+3) * (total w : ℝ) * (k m).factorial
  have hD : (2:ℝ)^(k m+3) ≤ D := by
    calc
      (2:ℝ)^(k m+3) = (2:ℝ)^(k m+3)*1*1 := by ring
      _ ≤ D := by dsimp [D]; gcongr <;> first | assumption | positivity
  have hpow : 1 ≤ (2:ℝ)^k m := one_le_pow₀ (by norm_num)
  have hksN : k m < 2^k m := Nat.lt_pow_self (by decide : 1 < 2)
  have hks : (k m : ℝ) < (2:ℝ)^k m := by exact_mod_cast hksN
  rw [pow_add] at hD
  norm_num at hD
  have hDpos : 0 < D := by linarith
  change 0 < 1/D ∧ (k m : ℝ)*(1/D) ≤ 1 ∧ 4 ≤ (1/D)⁻¹
  refine ⟨by positivity, ?_, ?_⟩
  · rw [mul_one_div, div_le_iff₀ hDpos]
    linarith
  · rw [one_div, inv_inv]
    linarith

/-- §3.1，事实 (b)。具体位置 t 的每两个不同点具有不同坐标。 -/
theorem t_injective {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i) :
    Function.Injective (t w) := by
  obtain ⟨hh, hkh, hfour⟩ := spacing w hm hw
  let B := (h w)⁻¹
  have hB : 4 ≤ B := hfour
  have hBp : 0 < B := by linarith
  have hc (i : Fin m) : c w i = B^(4*(i.val+1)) := by simp [c, B]
  have hcp (i : Fin m) : 0 < c w i := by rw [hc]; exact pow_pos hBp _
  have hb (j : J m) : 1 ≤ r w j ∧ r w j ≤ 2 := by
    have hjN : j.val ≤ k m := Nat.le_of_lt_succ j.isLt
    have hjR : (j.val : ℝ) ≤ k m := by exact_mod_cast hjN
    have hmul := mul_le_mul_of_nonneg_right hjR hh.le
    dsimp [r]
    constructor
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) hh.le]
    · linarith
  have ordered (i l : Fin m) (hil : i.val < l.val) (j z : J m) :
      t w (i,j) < t w (l,z) := by
    have csep : 2*c w i < c w l := by
      calc
        2*c w i < B*c w i := mul_lt_mul_of_pos_right (by linarith) (hcp i)
        _ = B^(4*(i.val+1)+1) := by rw [hc, pow_succ B (4*(i.val+1))]; ring
        _ ≤ c w l := by
          rw [hc]
          exact pow_le_pow_right₀ (by linarith) (by omega)
    calc
      t w (i,j) = c w i * r w j := rfl
      _ ≤ 2*c w i := by nlinarith only [mul_le_mul_of_nonneg_left (hb j).2 (hcp i).le]
      _ < c w l := csep
      _ ≤ t w (l,z) := by
        change c w l ≤ c w l * r w z
        simpa using mul_le_mul_of_nonneg_left (hb z).1 (hcp l).le
  rintro ⟨i,j⟩ ⟨l,z⟩ he
  have hil : i = l := by
    apply Fin.ext
    rcases lt_trichotomy i.val l.val with hlt | heq | hgt
    · exact False.elim ((ordered i l hlt j z).ne he)
    · exact heq
    · exact False.elim ((ordered l i hgt z j).ne he.symm)
  subst l
  change c w i * r w j = c w i * r w z at he
  have hr := mul_left_cancel₀ (hcp i).ne' he
  have hj : (j.val : ℝ)*h w = (z.val : ℝ)*h w := by simpa [r] using hr
  have hz := mul_right_cancel₀ hh.ne' hj
  have hjz : j = z := Fin.ext (by exact_mod_cast hz)
  rw [hjz]

/-- §3.1，事实 (c)。每个点的电量大小严格为正。 -/
theorem u_pos {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i)
    (p : Point m) : 0 < u w p := by
  have hh := (spacing w hm hw).1
  have hr : 0 < r w p.2 := by dsimp [r]; positivity
  have hch : 0 < (k m).choose p.2.val := Nat.choose_pos (Nat.le_of_lt_succ p.2.isLt)
  have hcoef : d (k m) p.2.val ≠ 0 := by
    unfold d
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast hch.ne')
  have hq : 0 < c w p.1 ^ 2 + 1 / r w p.2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (one_div_pos.mpr hr)
  exact mul_pos (by exact_mod_cast hw p.1) (abs_pos.mpr (mul_ne_zero hcoef hq.ne'))

/-- §3.3，引理 3.3 的应用。在任意正步长下，前两个倒数矩的交错二项和都严格为正。 -/
theorem reciprocal_moments_pos (n : ℕ) (g : ℝ) (hg : 0 < g) :
    (0 < ∑ j ∈ Finset.range (n+1), d n j / (1+(j:ℝ)*g)) ∧
    (0 < ∑ j ∈ Finset.range (n+1), d n j / (1+(j:ℝ)*g)^2) := by
  let D (b : ℕ) (x : ℝ) := ∏ j ∈ Finset.range b, (x+(j:ℝ)*g)
  let A := (n.factorial : ℝ)*g^n
  let F (x : ℝ) := ∑ j ∈ Finset.range (n+1), d n j / (x+(j:ℝ)*g)
  have hA : 0 < A := by dsimp [A]; positivity
  have hD (b : ℕ) : 0 < D b 1 := Finset.prod_pos (fun j _ => by positivity)
  have heq (x : ℝ) (hx : 0 < x) : F x = A/D (n+1) x := by
    have hse (j : ℕ) (_ : j ∈ Finset.range (n+1)) : x ≠ 0+(j:ℝ)*(-g) := by
      have hnn : 0 ≤ (j:ℝ)*g := by positivity
      linarith
    have he := partial_fraction n 0 (-g) x (neg_ne_zero.mpr hg.ne') hse
    have hnum : (-1:ℝ)^n*(n.factorial:ℝ)*(-g)^n = A := by
      calc
        _ = (n.factorial:ℝ)*((-1)*(-g))^n := by rw [mul_pow]; ring
        _ = A := by simp [A]
    simpa only [F, D, sub_zero, mul_neg, sub_neg_eq_add, hnum] using he
  constructor
  · change 0 < F 1
    rw [heq 1 (by norm_num)]
    exact div_pos hA (hD _)
  · have factorDer (j : ℕ) : HasDerivAt (fun x : ℝ => x+(j:ℝ)*g) 1 1 := by
      simpa using (hasDerivAt_id (1:ℝ)).add_const ((j:ℝ)*g)
    have hrec (b : ℕ) {z : ℝ} (hz : HasDerivAt (D b) z 1) :
        HasDerivAt (D (b+1)) (z*(1+(b:ℝ)*g)+D b 1) 1 := by
      simpa [D, Finset.prod_range_succ] using hz.fun_mul (factorDer b)
    have dn (b : ℕ) : ∃ z : ℝ, HasDerivAt (D b) z 1 ∧ 0 ≤ z := by
      induction b with
      | zero => exact ⟨0, by simpa [D] using (hasDerivAt_const (1:ℝ) (1:ℝ)), le_rfl⟩
      | succ b ih =>
        obtain ⟨z,hz,hz0⟩ := ih
        exact ⟨_, hrec b hz, add_nonneg (mul_nonneg hz0 (by positivity)) (hD b).le⟩
    obtain ⟨z,hz,hz0⟩ := dn n
    let p := z*(1+(n:ℝ)*g)+D n 1
    have hp : 0 < p := add_pos_of_nonneg_of_pos (mul_nonneg hz0 (by positivity)) (hD n)
    have hdp : HasDerivAt (D (n+1)) p 1 := hrec n hz
    have hG : HasDerivAt (fun x : ℝ => A/D (n+1) x) (-(A*p)/(D (n+1) 1)^2) 1 := by
      simpa using (hasDerivAt_const (1:ℝ) A).fun_div hdp (hD _).ne'
    have hG' : HasDerivAt F (-(A*p)/(D (n+1) 1)^2) 1 := by
      apply hG.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ)<1)] with x hx
      exact heq x hx
    have hF : HasDerivAt F (∑ j ∈ Finset.range (n+1), -(d n j / (1+(j:ℝ)*g)^2)) 1 := by
      apply HasDerivAt.fun_sum
      intro j _
      simpa [neg_div] using
        (hasDerivAt_const (1:ℝ) (d n j)).fun_div (factorDer j) (by positivity)
    have he := hF.unique hG'
    rw [Finset.sum_neg_distrib, neg_div] at he
    have hpos := div_pos (mul_pos hA hp) (sq_pos_of_pos (hD (n+1)))
    linarith

/-- §3.3，式 (3.10)。对原文的正整数输入，γ=μ₁μ₂ 严格为正。 -/
theorem gamma_pos {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i) :
    0 < gamma w := by
  obtain ⟨h1,h2⟩ := reciprocal_moments_pos (k m) (h w) (spacing w hm hw).1
  have hmom (b : ℕ) : mu w b =
      ∑ j ∈ Finset.range (k m + 1), d (k m) j / (1+(j:ℝ)*h w)^b :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ => d (k m) j / (1+(j:ℝ)*h w)^b) _
  change 0 < mu w 1 * mu w 2
  apply mul_pos
  · simpa [hmom, pow_one] using h1
  · simpa [hmom] using h2

#print axioms spacing
#print axioms t_injective
#print axioms u_pos
#print axioms reciprocal_moments_pos
#print axioms gamma_pos

end RankOne.Points
