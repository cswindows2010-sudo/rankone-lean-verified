import RankOne.Points
import RankOne.BinomialMass
import RankOne.SOSPolynomial

/-! §3.2，命题 3.2 的簇内修复估计，沿用原文的参数及布尔符号编码。 -/
noncomputable section
open scoped BigOperators
namespace RankOne.LockBounds
open RankOne.Clusters

/-- §3.2，命题 3.2。除去 dⱼ 的符号后，zⱼ记录原配置和标准符号是否同向。 -/
def z {m : ℕ} (w : Fin m → ℕ) (σ : Point m → Bool) (i : Fin m) (j : J m) : Bool :=
  if 0 ≤ P w (i,j) then σ (i,j) else !(σ (i,j))

/-- §3.2，命题 3.2。具体带符号电量恰好等于 wᵢ Pᵢⱼ zⱼ。 -/
theorem charge_normalize {m : ℕ} (w : Fin m → ℕ) (σ : Point m → Bool) (i : Fin m) (j : J m) :
    charge w σ (i,j) = (w i : ℝ) * P w (i,j) * (signZ (z w σ i j) : ℝ) := by
  by_cases hp : 0 ≤ P w (i,j)
  · simp [charge,u,z,hp,abs_of_nonneg hp]
  · cases hc : σ (i,j) <;> simp [charge,u,z,hp,hc,abs_of_neg (lt_of_not_ge hp),signZ]

/-- §3.2，命题 3.2。修复后第 i 簇全部使用其标准带符号电量。 -/
theorem charged_repair {m : ℕ} (w : Fin m → ℕ) (σ : Point m → Bool) (i : Fin m) (j : J m) :
    charge w (repair w σ i) (i,j) = (w i : ℝ) * P w (i,j) := by
  have hh := locked_charge w (fun _ => true) (i,j)
  simpa [charge,repair,signZ] using hh

def epsilon {m : ℕ} (w : Fin m → ℕ) (i : Fin m) (j : J m) := 1/(c w i^2*r w j)

def mainPair (k : ℕ) (z : Fin (k+1) → Bool) (j l : Fin (k+1)) : ℝ :=
  d k j.val * d k l.val * ((signZ (z j) : ℝ)*(signZ (z l) : ℝ)-1) /
    ((j.val : ℝ)-l.val)^2

/-- §3.2，命题 3.2。单个符号乘积离一的距离至多为二。 -/
theorem pair_sign_bound (a b : Bool) : |(signZ a : ℝ)*(signZ b : ℝ)-1| ≤ 2 := by
  cases a <;> cases b <;> norm_num [signZ]

/-- §3.2，命题 3.2。小修正对全部簇内点对的绝对误差至多是 3·4ᵏ·η。 -/
theorem perturbation (k : ℕ) (z : Fin (k+1) → Bool) (e : Fin (k+1) → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (he : ∀ j, 0 ≤ e j ∧ e j ≤ η) :
    |pairs (fun j l => (1+e j)*(1+e l)*mainPair k z j l) - lambda k z| ≤ 3*4^k*η := by
  let D := fun j : Fin (k+1) => |d k j.val|
  have hδ (j l : Fin (k+1)) : |(1+e j)*(1+e l)-1| ≤ 3*η := by
    have hpr : e j*e l ≤ η := by
      calc
        _ ≤ e j*1 := mul_le_mul_of_nonneg_left ((he l).2.trans hη1) (he j).1
        _ ≤ η := by simpa using (he j).2
    have hpos := mul_nonneg (he j).1 (he l).1
    apply abs_le.mpr
    constructor <;> nlinarith [(he j).1, (he l).1, (he j).2, (he l).2]
  have hterm (j l : Fin (k+1)) (hjl : j < l) :
      |(1+e j)*(1+e l)*mainPair k z j l - mainPair k z j l| ≤ (6*η)*(D j*D l) := by
    have hnat : j.val+1 ≤ l.val := hjl
    have hreal : (j.val : ℝ)+1 ≤ l.val := by exact_mod_cast hnat
    have hsq : 1 ≤ ((j.val : ℝ)-l.val)^2 := by nlinarith [sq_nonneg (((j.val : ℝ)-l.val)+1)]
    have hsqp : 0 < ((j.val : ℝ)-l.val)^2 := by linarith
    have hm : |mainPair k z j l| ≤ D j * D l * 2 := by
      simp only [mainPair, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ((j.val : ℝ)-l.val))]
      apply (div_le_iff₀ hsqp).mpr
      calc
        _ ≤ D j*D l*2 := mul_le_mul_of_nonneg_left (pair_sign_bound _ _) (by dsimp [D]; positivity)
        _ ≤ _ := by
          simpa using mul_le_mul_of_nonneg_left hsq (show 0 ≤ D j*D l*2 by dsimp [D]; positivity)
    rw [show (1+e j)*(1+e l)*mainPair k z j l-mainPair k z j l =
      ((1+e j)*(1+e l)-1)*mainPair k z j l by ring, abs_mul]
    calc
      _ ≤ (3*η)*(D j*D l*2) := mul_le_mul (hδ j l) hm (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum := square_sum D
  have hdiag : 0 ≤ ∑ j, D j^2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hfour : ((2:ℝ)^k)^2 = (4:ℝ)^k := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  have hmass : ∑ j, D j = (2:ℝ)^k := mass k
  rw [hmass, hfour] at hsum
  have hp : 2 * pairs (fun j l => D j*D l) ≤ (4:ℝ)^k := by linarith
  change |pairs _ - pairs (mainPair k z)| ≤ _
  rw [pairs_sub]
  calc
    _ ≤ _ := pairs_abs_bound _ _ hterm
    _ = (6*η)*pairs (fun j l => D j*D l) := pairs_scale _ _
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 3*η by positivity)]

/-- §3.2，命题 3.2。由 h 和 c 的显式构造得到 0 ≤ εⱼ ≤ h⁸ ≤ 1。 -/
theorem epsilon_bounds {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i)
    (i : Fin m) : h w ≤ 1 ∧ h w^8 ≤ 1 ∧ ∀ j, 0 ≤ epsilon w i j ∧ epsilon w i j ≤ h w^8 := by
  obtain ⟨hh, _, hinv⟩ := Points.spacing w hm hw
  have hmul := mul_le_mul_of_nonneg_right hinv hh.le
  rw [inv_mul_cancel₀ hh.ne'] at hmul
  have hh1 : h w ≤ 1 := by linarith
  refine ⟨hh1, pow_le_one₀ hh.le hh1, ?_⟩
  intro j
  have hr : 1 ≤ r w j := by
    unfold r
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) hh.le]
  have hid : epsilon w i j = (h w)^(8*(i.val+1)) / r w j := by
    rw [epsilon,one_div,mul_inv,← inv_pow]
    simp only [c,inv_inv,← pow_mul,div_eq_mul_inv]
    rw [show 4*(i.val+1)*2 = 8*(i.val+1) by omega]
  rw [hid]
  exact ⟨div_nonneg (pow_nonneg hh.le _) (by linarith),
    (div_le_self (pow_nonneg hh.le _) hr).trans (pow_le_pow_of_le_one hh.le hh1 (by omega))⟩

/-- §3.2，命题 3.2。把实际修复前后的簇内能量差逐项约成带 εⱼ 的二项和。 -/
theorem repair_identity {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i)
    (σ : Point m → Bool) (i : Fin m) :
    inEnergy w σ i - inEnergy w (repair w σ i) i =
    ((w i : ℝ)^2*c w i^2/h w^2) * pairs (fun j l =>
      (1+epsilon w i j)*(1+epsilon w i l)*mainPair (k m) (z w σ i) j l) := by
  obtain ⟨hh, _, _⟩ := Points.spacing w hm hw
  have hc : 0 < c w i := by simp only [c]; positivity
  have hr (j : J m) : 0 < r w j := by unfold r; positivity
  have hdiff (j l : J m) : t w (i,j)-t w (i,l) = c w i*h w*((j.val:ℝ)-l.val) := by
    unfold t r
    ring
  unfold inEnergy
  rw [pairs_sub, ← pairs_scale]
  apply congrArg pairs
  funext j l
  simp only [kernel,charged_repair,hdiff]
  simp only [charge_normalize]
  by_cases hjl : j = l
  · subst l
    simp [mainPair]
  · have hne : (j.val : ℝ) ≠ l.val := by
      exact_mod_cast (show j.val ≠ l.val from fun h => hjl (Fin.ext h))
    simp only [P, epsilon, mainPair, Prod.snd, Prod.fst]
    field_simp [hc.ne',hh.ne',(hr j).ne',(hr l).ne',sub_ne_zero.mpr hne] <;> ring

/-- §3.2，命题 3.2。实际配置的簇内修复下降量至少是缩放因子乘 Λ(z)−3·4ᵏh⁸。 -/
theorem inner_drop {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i)
    (σ : Point m → Bool) (i : Fin m) :
    ((w i : ℝ)^2*c w i^2/h w^2) * (lambda (k m) (z w σ i) - 3*4^(k m)*h w^8) ≤
      inEnergy w σ i - inEnergy w (repair w σ i) i := by
  rw [repair_identity w hm hw σ i]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨_, hh1, he⟩ := epsilon_bounds w hm hw i
  have he' := (abs_le.mp (perturbation (k m) (z w σ i) (epsilon w i)
    (by positivity : 0 ≤ h w^8) hh1 he)).1
  linarith

/-- §3.1，式 (h2)。按原文取步长时，簇内扰动至多折去 Λ 下界的一半。 -/
theorem step_bound_two {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i) :
    3*4^(k m)*h w^8 ≤ 1/(2*((k m).factorial : ℝ)^2) := by
  let i : Fin m := ⟨0, by omega⟩
  let q := (2:ℝ)^(k m)
  let W := (total w : ℝ)
  let F := ((k m).factorial : ℝ)
  have hWnat : 1 ≤ total w :=
    (hw i).trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i))
  have hW : 1 ≤ W := by dsimp only [W]; exact_mod_cast hWnat
  have hWpos : 0 < W := by linarith
  have hfpos : 0 < F := by dsimp [F]; positivity
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hden : h w = 1/(8*q*W*F) := by
    have hp : (2:ℝ)^(k m+3)=8*q := by rw [pow_add]; dsimp only [q]; ring
    change 1/((2:ℝ)^(k m+3)*W*F) = 1/(8*q*W*F)
    rw [hp]
  have hfour : (4:ℝ)^(k m) = q^2 := by
    dsimp [q]; rw [← pow_mul,Nat.mul_comm (k m) 2,pow_mul]; norm_num
  have hid : (h w)^2*(64*q^2*W^2*F^2) = 1 := by
    rw [hden]; field_simp [hqpos.ne',hWpos.ne',hfpos.ne'] <;> ring
  have hh := (Points.spacing w hm hw).1
  have hh1 := (epsilon_bounds w hm hw i).1
  have hh82 : h w^8 ≤ h w^2 := pow_le_pow_of_le_one hh.le hh1 (by decide)
  change 3*4^(k m)*h w^8 ≤ 1/(2*F^2)
  rw [hfour]
  apply (mul_le_mul_of_nonneg_left hh82 (show 0 ≤ 3*q^2 by positivity)).trans
  apply (le_div_iff₀ (by positivity : 0 < 2*F^2)).mpr
  calc
    _ = 6*(h w^2*q^2*F^2)*1 := by ring
    _ ≤ 64*(h w^2*q^2*F^2)*W^2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (one_le_pow₀ hW) (by norm_num) (by positivity)
    _ = 1 := by nlinarith only [hid]

/-- §3.2，命题 3.2。z 为常向量恰好等价于该簇已经锁定。 -/
theorem locked_iff_constant {m : ℕ} (w : Fin m → ℕ) (σ : Point m → Bool) (i : Fin m) :
    lockedAt w σ i ↔ ∃ b : Bool, ∀ j, z w σ i j = b := by
  have h (b : Bool) (j : J m) :
      σ (i,j) = locked w (fun _ => b) (i,j) ↔ z w σ i j = b := by
    by_cases hp : 0 ≤ P w (i,j)
    · simp [locked,z,hp]
    · cases b <;> cases hσ : σ (i,j) <;> simp [locked,z,hp,hσ]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,fun j => (h b j).mp (hb j)⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,fun j => (h b j).mpr (hb j)⟩

/-- §3.2，命题 3.2。对不满足锁定模式的簇，真实簇内下降量满足原稿的精确下界。 -/
theorem inner_repair_bound {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i)
    (σ : Point m → Bool) (i : Fin m) (hbad : ¬ lockedAt w σ i) :
    (2:ℝ)^(2*k m+5) * (w i : ℝ)^2 * (total w : ℝ)^2 * c w i^2 ≤
      inEnergy w σ i - inEnergy w (repair w σ i) i := by
  have hg := SOSPolynomial.nonconstant_gap (k m) (z w σ i) (fun hc =>
    hbad ((locked_iff_constant w σ i).mpr hc))
  have h2 := step_bound_two w hm hw
  let F := ((k m).factorial : ℝ)
  let W := (total w : ℝ)
  let q := (2:ℝ)^(k m)
  have hfpos : 0 < F := by dsimp [F]; positivity
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hWnat : 0 < total w :=
    (hw i).trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i))
  have hWpos : 0 < W := by dsimp only [W]; exact_mod_cast hWnat
  have hden : h w = 1/(8*q*W*F) := by
    have hp : (2:ℝ)^(k m+3)=8*q := by rw [pow_add]; dsimp only [q]; ring
    change 1/((2:ℝ)^(k m+3)*W*F) = 1/(8*q*W*F)
    rw [hp]
  have hpow : (2:ℝ)^(2*k m+5) = 32*q^2 := by
    dsimp [q]; rw [pow_add,Nat.mul_comm 2 (k m),pow_mul]; norm_num <;> ring
  apply le_trans _ (inner_drop w hm hw σ i)
  have hhalf : 1/(2*F^2) + 1/(2*F^2) = 1/F^2 := by field_simp [hfpos.ne'] <;> ring
  calc
    _ = ((w i : ℝ)^2*c w i^2/h w^2)*(1/(2*F^2)) := by
      change (2:ℝ)^(2*k m+5)*(w i : ℝ)^2*W^2*c w i^2 = _
      rw [hpow,hden]; field_simp [hqpos.ne',hWpos.ne',hfpos.ne'] <;> ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change 1/F^2 ≤ _ at hg
      change _ ≤ 1/(2*F^2) at h2
      linarith

#print axioms charge_normalize
#print axioms charged_repair
#print axioms pair_sign_bound
#print axioms perturbation
#print axioms epsilon_bounds
#print axioms repair_identity
#print axioms inner_drop
#print axioms step_bound_two
#print axioms locked_iff_constant
#print axioms inner_repair_bound

end RankOne.LockBounds
end

