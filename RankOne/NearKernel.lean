import RankOne.Points

/-! §3.3 中近簇对单个远点的求和。将分母一次方和二次方分开，
可在倒数平方核上直接使用有理恒等式，避免对带电量的核再次求导。 -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace RankOne.NearField
open RankOne.Clusters RankOne.Points

def pole (n : ℕ) (x g : ℝ) (p : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), d n j / (y-x-(j:ℝ)*g)^p

private def denom (b : ℕ) (x g y : ℝ) : ℝ :=
  ∏ j ∈ Finset.range b, (y-x-(j:ℝ)*g)

/-- §3.3，命题 3.4：等距节点的分母乘积导数等于乘积乘以倒数的和。 -/
private theorem denom_deriv (b : ℕ) (x g y : ℝ)
    (hy : ∀ j < b, y-x-(j:ℝ)*g ≠ 0) :
    HasDerivAt (denom b x g) (denom b x g y *
      ∑ j ∈ Finset.range b, (y-x-(j:ℝ)*g)⁻¹) y := by
  induction b with
  | zero => simpa [denom] using hasDerivAt_const y (1:ℝ)
  | succ b ih =>
    have hp : y-x-(b:ℝ)*g ≠ 0 := hy b (by omega)
    have hf : HasDerivAt (fun z : ℝ => z-x-(b:ℝ)*g) 1 y := by
      simpa using ((hasDerivAt_id y).sub_const x).sub_const ((b:ℝ)*g)
    convert (ih (fun j hj => hy j (by omega))).fun_mul hf using 1
    · funext z; simp [denom, Finset.prod_range_succ]
    · have alg (p z v : ℝ) (hz : z ≠ 0) : (p*z)*(v+z⁻¹) = p*v*z+p := by
        field_simp [hz] <;> ring
      rw [show denom (b+1) x g y = denom b x g y*(y-x-(b:ℝ)*g) from
        Finset.prod_range_succ _ _, Finset.sum_range_succ, mul_one]
      exact alg _ _ _ hp

/-- §3.3，命题 3.4：二次倒数核等于一次倒数核乘以所有无权距离倒数之和。 -/
theorem square_pole (n : ℕ) (x g y : ℝ) (hg : 0 < g) (hy : x+(n:ℝ)*g < y) :
    pole n x g 2 y = pole n x g 1 y *
      ∑ j ∈ Finset.range (n+1), (y-x-(j:ℝ)*g)⁻¹ := by
  let A := (-1:ℝ)^n*(n.factorial:ℝ)*g^n
  let D := denom (n+1) x g
  let F := pole n x g 1
  let V := ∑ j ∈ Finset.range (n+1), (y-x-(j:ℝ)*g)⁻¹
  have sep (v : ℝ) (hv : x+(n:ℝ)*g < v) (j : ℕ) (hj : j < n+1) :
      0 < v-x-(j:ℝ)*g := by
    have hjn : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ hj
    linarith only [hv, mul_le_mul_of_nonneg_right hjn hg.le]
  have hD : D y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    (sep y hy j (Finset.mem_range.mp hj)).ne'
  have form (v : ℝ) (hv : x+(n:ℝ)*g < v) : F v = A/D v := by
    have hs (j : ℕ) (hj : j ∈ Finset.range (n+1)) : v ≠ x+(j:ℝ)*g := by
      have h := sep v hv j (Finset.mem_range.mp hj)
      linarith
    simpa only [F, pole, A, D, denom, pow_one] using partial_fraction n x g v hg.ne' hs
  have hd : HasDerivAt D (D y*V) y :=
    denom_deriv (n+1) x g y (fun j hj => (sep y hy j hj).ne')
  have hq : HasDerivAt (fun v : ℝ => A / D v) (-(A*(D y*V))/(D y)^2) y := by
    simpa using (hasDerivAt_const y A).fun_div hd hD
  have hf : HasDerivAt F (-(A*(D y*V))/(D y)^2) y := by
    apply hq.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy] with v hv
    exact form v hv
  have hs : HasDerivAt F (-pole n x g 2 y) y := by
    simp only [F, pole, pow_one, ← Finset.sum_neg_distrib]
    apply HasDerivAt.fun_sum
    intro j hj
    have hjy := (sep y hy j (Finset.mem_range.mp hj)).ne'
    have hl : HasDerivAt (fun v : ℝ => v-x-(j:ℝ)*g) 1 y := by
      simpa using ((hasDerivAt_id y).sub_const x).sub_const ((j:ℝ)*g)
    simpa [neg_div] using (hasDerivAt_const y (d n j)).fun_div hl hjy
  have he := hs.unique hf
  change pole n x g 2 y = F y * V
  rw [form y hy]
  calc
    pole n x g 2 y = (A * (D y * V)) / (D y)^2 := by
      rw [neg_div] at he
      exact neg_inj.mp he
    _ = _ := by field_simp [hD] <;> ring

/-- §3.3，命题 3.4，式 (3.11)：对带权倒数平方和精确分离 μ₁/y² 和两个极点和。 -/
theorem inner_exact {m : ℕ} (w : Fin m → ℕ) (i : Fin m) (y : ℝ)
    (hy : y ≠ 0) (hr : ∀ j : J m, r w j ≠ 0)
    (hs : ∀ j : J m, y - t w (i,j) ≠ 0) :
    (∑ j : J m, P w (i,j) / (y - t w (i,j))^2) =
    mu w 1 / y^2 + c w i / y^2 * (∑ j : J m, d (k m) j.val / (y-t w (i,j))) +
    (c w i^2 + c w i/y) * (∑ j : J m, d (k m) j.val / (y-t w (i,j))^2) := by
  unfold mu
  rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hdist := hs j
  change y - c w i * r w j ≠ 0 at hdist
  simp only [P, t, pow_one]
  field_simp [hy, hr j, hdist] <;> ring

/-- §3.3，命题 3.4：若每个近簇节点到 y 的距离至少为 y/2，则两种极点和满足原稿的两个界。 -/
theorem pole_bounds (n : ℕ) (x g y : ℝ) (hg : 0 < g) (hy : 0 < y)
    (hx : 0 ≤ x) (hnum : (n.factorial:ℝ)*g^n ≤ x^n)
    (hsep : ∀ j < n+1, y/2 ≤ y-x-(j:ℝ)*g) :
    |pole n x g 1 y| ≤ 2^(n+1)*x^n/y^(n+1) ∧
    |pole n x g 2 y| ≤ (2^(n+1)*x^n/y^(n+1)) * (2*((n:ℝ)+1)/y) := by
  let D := denom (n+1) x g y
  have hpos (j : ℕ) (hj : j < n+1) : 0 < y-x-(j:ℝ)*g :=
    lt_of_lt_of_le (by linarith) (hsep j hj)
  have hD : 0 < D := Finset.prod_pos fun j hj => hpos j (Finset.mem_range.mp hj)
  have hlow : (y/2)^(n+1) ≤ D := by
    calc
      _ = ∏ _j ∈ Finset.range (n+1), y/2 := by simp [div_pow]
      _ ≤ D := Finset.prod_le_prod (fun _ _ => by positivity) (fun j hj =>
        hsep j (Finset.mem_range.mp hj))
  have hform := partial_fraction n x g y hg.ne' (by
    intro j hj he
    have hp := hpos j (Finset.mem_range.mp hj)
    linarith)
  have hform' : pole n x g 1 y = (-1:ℝ)^n*(n.factorial:ℝ)*g^n/D := by
    simpa [pole, D, denom] using hform
  have hfirst : |pole n x g 1 y| ≤ 2^(n+1)*x^n/y^(n+1) := by
    simp only [hform', abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial), abs_of_nonneg hg.le,
      abs_of_pos hD]
    change (n.factorial:ℝ)*g^n/D ≤ _
    calc
      _ ≤ x^n/(y/2)^(n+1) := div_le_div₀ (by positivity) hnum (by positivity) hlow
      _ = _ := by rw [div_pow]; field_simp [hy.ne'] <;> ring
  have hsum : (∑ j ∈ Finset.range (n+1), (y-x-(j:ℝ)*g)⁻¹) ≤ 2*((n:ℝ)+1)/y := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (n+1), 1/(y/2) := by
        apply Finset.sum_le_sum
        intro j hj
        have hhalf : 0 < y/2 := by linarith
        simpa only [one_div] using (one_div_le_one_div_of_le hhalf (hsep j (Finset.mem_range.mp hj)))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp [hy.ne'] <;> ring
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range (n+1), (y-x-(j:ℝ)*g)⁻¹ := by
    exact Finset.sum_nonneg (fun j hj => inv_nonneg.mpr (hpos j (Finset.mem_range.mp hj)).le)
  have hlast := hpos n (by omega)
  refine ⟨hfirst, ?_⟩
  rw [square_pole n x g y hg (by linarith), abs_mul, abs_of_nonneg hsum0]
  exact mul_le_mul hfirst hsum hsum0 (by positivity)

/-- §3.3，命题 3.4：对固定的远点 y，去掉 μ₁/y² 后的余项至多为 5(k+1)2^(k+1)cᵢ^(k+2)/y^(k+2)。 -/
theorem inner_error {m : ℕ} (w : Fin m → ℕ) (i : Fin m) (y : ℝ)
    (hh : 0 < h w) (hwidth : (k m:ℝ)*h w ≤ 1) (hf : ((k m).factorial:ℝ)*h w^(k m) ≤ 1)
    (hx : 1 ≤ c w i) (hy : 4*c w i ≤ y) :
    |(∑ j : J m, P w (i,j)/(y-t w (i,j))^2) - mu w 1/y^2| ≤
    5*((k m:ℝ)+1)*2^(k m+1)*c w i^(k m+2)/y^(k m+2) := by
  let n := k m
  let x := c w i
  let g := x*h w
  let B : ℝ := 2^(n+1)*x^n/y^(n+1)
  have hx' : 1 ≤ x := hx
  have hx0 : 0 < x := by linarith
  have hy' : 4*x ≤ y := hy
  have hy0 : 0 < y := by linarith
  have hyy : 1 ≤ y := by linarith
  have hg : 0 < g := mul_pos hx0 hh
  have hnum : (n.factorial:ℝ)*g^n ≤ x^n := by
    simpa [g, mul_pow, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left hf (pow_nonneg hx0.le n)
  have hwidth' : (n:ℝ)*h w ≤ 1 := hwidth
  have sep (j : ℕ) (hj : j < n+1) : y/2 ≤ y-x-(j:ℝ)*g := by
    have hjr : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ hj
    have hhj : (j:ℝ)*h w ≤ 1 :=
      (mul_le_mul_of_nonneg_right hjr hh.le).trans hwidth'
    have hxj := mul_le_mul_of_nonneg_left hhj hx0.le
    dsimp [g]; nlinarith
  have ht (j : J m) : t w (i,j) = x+(j.val:ℝ)*g := by
    simp only [t, r, g, x]; ring
  have hcoord (j : J m) : y - t w (i,j) ≠ 0 := by
    have hj := sep j.val j.isLt
    rw [ht]; linarith
  have hr (j : J m) : r w j ≠ 0 := by dsimp [r]; positivity
  have hsum (p : ℕ) : (∑ j : J m, d n j.val/(y-t w (i,j))^p) = pole n x g p y := by
    unfold pole
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => d n j/(y-x-(j:ℝ)*g)^p) (n+1)]
    apply Finset.sum_congr rfl
    intro j _
    rw [ht, sub_add_eq_sub_sub]
  obtain ⟨hF, hFF⟩ := pole_bounds n x g y hg hy0 hx0.le hnum sep
  change |pole n x g 1 y| ≤ B at hF
  change |pole n x g 2 y| ≤ B*(2*((n:ℝ)+1)/y) at hFF
  have hcoef1 : x/y^2 ≤ x^2/y := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hy0) hy0]
    have hxy : 1 ≤ x*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hyy)]
    nlinarith [mul_nonneg (mul_nonneg hx0.le hy0.le) (sub_nonneg.mpr hxy)]
  have hcoef2 : x^2+x/y ≤ 2*x^2 := by
    have h1 : x/y ≤ x := (div_le_iff₀ hy0).mpr (by nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hyy)])
    nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx')]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have he := inner_exact w i y hy0.ne' hr hcoord
  have h1 := hsum 1
  simp only [pow_one] at h1
  change _ = mu w 1 / y^2 + x/y^2 * _ + (x^2+x/y)*_ at he
  rw [h1, hsum 2] at he
  rw [he, show mu w 1/y^2 + x/y^2*pole n x g 1 y + (x^2+x/y)*pole n x g 2 y -
      mu w 1/y^2 = x/y^2*pole n x g 1 y + (x^2+x/y)*pole n x g 2 y by ring]
  calc
    _ ≤ |x/y^2*pole n x g 1 y| + |(x^2+x/y)*pole n x g 2 y| := abs_add_le _ _
    _ ≤ (x^2/y)*B + (2*x^2)*(B*(2*((n:ℝ)+1)/y)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x/y^2),
        abs_of_nonneg (by positivity : 0 ≤ x^2+x/y)]
      exact add_le_add (mul_le_mul hcoef1 hF (abs_nonneg _) (by positivity))
        (mul_le_mul hcoef2 hFF (abs_nonneg _) (by positivity))
    _ = (1+4*((n:ℝ)+1))*(x^2/y)*B := by ring
    _ ≤ (5*((n:ℝ)+1))*(x^2/y)*B := by
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    _ = _ := by
      change _ = 5*((n:ℝ)+1)*2^(n+1)*x^(n+2)/y^(n+2)
      dsimp [B]
      rw [pow_add x n 2, pow_succ y (n+1)]
      field_simp [hy0.ne'] <;> ring

/-- §3.3，命题 3.4，利用 k=4m 与簇编号间隔，吸收近簇的 cᵢ² 因子。 -/
theorem center_power_bound {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i)
    (i l : Fin m) (hil : i < l) :
    c w i^(k m+2)/c w l^(k m) ≤ h w^(2*k m+8) := by
  obtain ⟨hh,_,hfour⟩ := spacing w hm hw
  let B := (h w)⁻¹
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hpos : 0 < B := by linarith
  let n := k m
  have hk : n = 4*m := rfl
  have hii : i.val+2 ≤ m := by have := l.isLt; change i.val < l.val at hil; omega
  have hi2 : i.val+2 ≤ l.val+1 := by change i.val < l.val at hil; omega
  have hmul := Nat.mul_le_mul_right n hi2
  have he : 4*(i.val+1)*(n+2)+(2*n+8) ≤ 4*(l.val+1)*n := by
    nlinarith only [hmul, hii, hk]
  have hmono := pow_le_pow_right₀ hB he
  have hc (a : Fin m) : c w a = B^(4*(a.val+1)) := by simp [c,B]
  have hrev : h w^(2*n+8) = 1/B^(2*n+8) := by simp [B,one_div]
  change c w i^(n+2)/c w l^n ≤ h w^(2*n+8)
  rw [hc i, hc l, ← pow_mul, ← pow_mul, hrev]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [← pow_add, one_mul] using hmono

/-- §3.1，条件 (h1)：k!hᵏ 不超过一。 -/
theorem factorial_times_step {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i) :
    ((k m).factorial:ℝ)*h w^(k m) ≤ 1 := by
  obtain ⟨hh,_,hfour⟩ := spacing w hm hw
  have hle : h w ≤ 1 := by
    have hv : 1 ≤ (h w)⁻¹ := by linarith
    have := (le_div_iff₀ hh).mp (show 1 ≤ 1/(h w) by simpa [one_div] using hv)
    linarith
  have hk : 1 ≤ k m := by unfold k; omega
  have hpow : h w^(k m) ≤ h w := by
    simpa using pow_le_pow_of_le_one hh.le hle hk
  have i : Fin m := ⟨0, by omega⟩
  have ht : 1 ≤ total w :=
    (hw i).trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i))
  have htR : (1:ℝ) ≤ total w := by exact_mod_cast ht
  have htwo : (1:ℝ) ≤ 2^(k m+3) := one_le_pow₀ (by norm_num)
  have hD : 1 ≤ (2:ℝ)^(k m+3)*(total w:ℝ) := by
    simpa only [one_mul] using mul_le_mul htwo htR zero_le_one (by positivity)
  calc
    _ ≤ ((k m).factorial:ℝ)*h w := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ 1 := by
      unfold h
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      simpa using mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ ((k m).factorial:ℝ))

#print axioms square_pole
#print axioms inner_exact
#print axioms pole_bounds
#print axioms inner_error
#print axioms center_power_bound
#print axioms factorial_times_step

end RankOne.NearField
