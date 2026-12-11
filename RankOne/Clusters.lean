import Mathlib

/-! §2–3. 每个符号用一个布尔值表示，`true` 代表 +1。簇和簇内点分别
用 `Fin m` 和 `Fin (4*m+1)` 编号。原稿的第一个簇从 1 起编号。
所有实数都由原稿的整数数据按同一公式形成。 -/
noncomputable section
open scoped BigOperators
namespace RankOne.Clusters

def k (m : ℕ) : ℕ := 4 * m
abbrev J (m : ℕ) := Fin (k m + 1)
abbrev Point (m : ℕ) := Fin m × J m

def signZ (x : Bool) : ℤ := if x then 1 else -1
def signedSum {m : ℕ} (w : Fin m → ℕ) (s : Fin m → Bool) : ℤ :=
  ∑ i, (w i : ℤ) * signZ (s i)
def Partitions {m : ℕ} (w : Fin m → ℕ) : Prop := ∃ s, signedSum w s = 0
def total {m : ℕ} (w : Fin m → ℕ) : ℕ := ∑ i, w i
def h {m : ℕ} (w : Fin m → ℕ) : ℝ :=
  1 / (2 ^ (k m + 3) * (total w : ℝ) * (k m).factorial)
def d (k j : ℕ) : ℝ := (-1 : ℝ)^j * (k.choose j : ℝ)
def r {m : ℕ} (w : Fin m → ℕ) (j : J m) : ℝ := 1 + (j.val : ℝ) * h w
def c {m : ℕ} (w : Fin m → ℕ) (i : Fin m) : ℝ := (h w ^ (4 * (i.val + 1)))⁻¹
def t {m : ℕ} (w : Fin m → ℕ) (p : Point m) : ℝ := c w p.1 * r w p.2
def P {m : ℕ} (w : Fin m → ℕ) (p : Point m) : ℝ :=
  d (k m) p.2.val * (c w p.1 ^ 2 + 1 / r w p.2)
def u {m : ℕ} (w : Fin m → ℕ) (p : Point m) : ℝ := (w p.1 : ℝ) * |P w p|
def mu {m : ℕ} (w : Fin m → ℕ) (n : ℕ) : ℝ :=
  ∑ j : J m, d (k m) j.val / r w j ^ n
def gamma {m : ℕ} (w : Fin m → ℕ) : ℝ := mu w 1 * mu w 2

/-- §3.3，引理 3.3：帕斯卡递推将 k+1 阶带符号二项和写成两个平移的 k 阶和之差。 -/
theorem binomial_shift (k : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k+2), d (k+1) j * f j =
    (∑ j ∈ Finset.range (k+1), d k j * f j) -
    (∑ j ∈ Finset.range (k+1), d k j * f (j+1)) := by
  have hp (j : ℕ) : d (k+1) (j+1) = d k (j+1) - d k j := by
    simp only [d, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring
  have hend :
      (∑ j ∈ Finset.range (k+1), d k (j+1) * f (j+1)) + d k 0 * f 0 =
      ∑ j ∈ Finset.range (k+1), d k j * f j := by
    calc
      _ = ∑ j ∈ Finset.range (k+2), d k j * f j :=
        (Finset.sum_range_succ' (fun j => d k j * f j) (k+1)).symm
      _ = _ := by rw [Finset.sum_range_succ]; simp [d]
  rw [Finset.sum_range_succ' (fun j => d (k+1) j * f j) (k+1)]
  simp_rw [hp, sub_mul, Finset.sum_sub_distrib]
  have hzero : d (k+1) 0 = d k 0 := by simp [d]
  rw [hzero, ← hend]
  ring

/-- §3.3，引理 3.3：等距节点的部分分式恒等式，保留原式的符号、阶乘及步长幂。 -/
theorem partial_fraction (k : ℕ) (x g y : ℝ) (_hg : g ≠ 0)
    (hsep : ∀ j ∈ Finset.range (k+1), y ≠ x + (j : ℝ) * g) :
    (∑ j ∈ Finset.range (k+1), d k j / (y - x - (j : ℝ) * g)) =
    (-1 : ℝ)^k * (k.factorial : ℝ) * g^k /
      ∏ j ∈ Finset.range (k+1), (y - x - (j : ℝ)*g) := by
  let D (n : ℕ) (a : ℝ) := ∏ j ∈ Finset.range (n+1), (a - (j : ℝ)*g)
  have main (n : ℕ) (a : ℝ) (ha : ∀ j < n+1, a - (j : ℝ)*g ≠ 0) :
      (∑ j ∈ Finset.range (n+1), d n j * (a - (j : ℝ)*g)⁻¹) =
      (-1 : ℝ)^n * (n.factorial : ℝ) * g^n / D n a := by
    induction n generalizing a with
    | zero => simp [D, d, one_div]
    | succ n ih =>
      have hcast (j : ℕ) : a - ((j+1 : ℕ) : ℝ)*g = (a-g) - (j : ℝ)*g := by
        push_cast
        ring
      have ha₁ (j : ℕ) (hj : j < n+1) : a - (j : ℝ)*g ≠ 0 :=
        ha j (by omega)
      have ha₂ (j : ℕ) (hj : j < n+1) : (a-g) - (j : ℝ)*g ≠ 0 := by
        rw [← hcast]
        exact ha (j+1) (by omega)
      have h₁ : D n a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
        ha₁ j (Finset.mem_range.mp hj)
      have h₂ : D n (a-g) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
        ha₂ j (Finset.mem_range.mp hj)
      have h₃ : D (n+1) a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
        ha j (Finset.mem_range.mp hj)
      have hlast : D (n+1) a = D n a * (a - ((n+1 : ℕ) : ℝ)*g) :=
        Finset.prod_range_succ _ _
      have hfirst : D (n+1) a = D n (a-g) * a := by
        dsimp only [D]
        rw [Finset.prod_range_succ' (fun j => a - (j : ℝ)*g)]
        simp only [hcast, Nat.cast_zero, zero_mul, sub_zero]
      rw [binomial_shift n (fun j : ℕ => (a - (j : ℝ)*g)⁻¹)]
      simp_rw [hcast]
      rw [ih a ha₁, ih (a-g) ha₂]
      apply (eq_div_iff h₃).mpr
      rw [sub_mul, show
        (-1 : ℝ)^n * (n.factorial : ℝ) * g^n / D n a * D (n+1) a =
        (-1 : ℝ)^n * (n.factorial : ℝ) * g^n * (a - ((n+1 : ℕ) : ℝ)*g) by
          rw [hlast]; field_simp [h₁] <;> ring,
        show (-1 : ℝ)^n * (n.factorial : ℝ) * g^n / D n (a-g) * D (n+1) a =
        (-1 : ℝ)^n * (n.factorial : ℝ) * g^n * a by
          rw [hfirst]; field_simp [h₂] <;> ring]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
  have ha (j : ℕ) (hj : j < k+1) : (y-x) - (j : ℝ)*g ≠ 0 := by
    intro he
    exact (hsep j (Finset.mem_range.mpr hj)) (by linarith)
  simpa only [D, div_eq_mul_inv] using main k (y-x) ha

/-- 对同一维指标的每个严格有序点对恰好求和一次。 -/
def pairs {n : ℕ} (f : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then f i j else 0

def kernel {m : ℕ} (w : Fin m → ℕ) (q : Point m → ℝ) (a b : Point m) : ℝ :=
  q a * q b / (t w a - t w b)^2
def charge {m : ℕ} (w : Fin m → ℕ) (σ : Point m → Bool) (a : Point m) : ℝ :=
  u w a * (signZ (σ a) : ℝ)

/-- §2，式 (2.1) 的点对按簇内和跨簇分组。 -/
def energy {m : ℕ} (w : Fin m → ℕ) (σ : Point m → Bool) : ℝ :=
  (∑ i : Fin m, pairs fun j j' : J m => kernel w (charge w σ) (i,j) (i,j')) +
  pairs (fun i l : Fin m => ∑ j : J m, ∑ j' : J m, kernel w (charge w σ) (i,j) (l,j'))

def energies {m : ℕ} (w : Fin m → ℕ) : Finset ℝ := Finset.univ.image (energy w)
/-- §2，式 (2.1)：所有点的符号配置所产生的能量集合非空。 -/
theorem energies_nonempty {m : ℕ} (w : Fin m → ℕ) : (energies w).Nonempty :=
  Finset.univ_nonempty.image _
def energyMin {m : ℕ} (w : Fin m → ℕ) : ℝ := (energies w).min' (energies_nonempty w)

/-- §2，式 (2.1)：E* 是所有符号配置中实际取到的最小值。 -/
theorem energyMin_spec {m : ℕ} (w : Fin m → ℕ) :
    (∃ σ, energy w σ = energyMin w) ∧ (∀ σ, energyMin w ≤ energy w σ) := by
  classical
  constructor
  · have hm := Finset.min'_mem (energies w) (energies_nonempty w)
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
    exact ⟨σ, hσ⟩
  · intro σ
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩)

/-- §3.2，锁定符号使点的带符号电量等于 wᵢsᵢPᵢⱼ。 -/
def locked {m : ℕ} (w : Fin m → ℕ) (s : Fin m → Bool) (p : Point m) : Bool :=
  if 0 ≤ P w p then s p.1 else !(s p.1)

def E0 {m : ℕ} (w : Fin m → ℕ) : ℝ :=
  ∑ i : Fin m, (w i : ℝ)^2 * pairs (fun j j' : J m => kernel w (P w) (i,j) (i,j'))
def pairCoeff {m : ℕ} (w : Fin m → ℕ) (i l : Fin m) : ℝ :=
  ∑ j : J m, ∑ j' : J m, kernel w (P w) (i,j) (l,j')
def sumSq {m : ℕ} (w : Fin m → ℕ) : ℝ := ∑ i, (w i : ℝ)^2
def theta {m : ℕ} (w : Fin m → ℕ) : ℝ := E0 w - gamma w / 2 * sumSq w + gamma w / 4
def delta {m : ℕ} (w : Fin m → ℕ) : ℝ := gamma w / 8

/-- §3.2，命题 3.2 的精确陈述：每一组最优符号都属于锁定配置。 -/
def Locking {m : ℕ} (w : Fin m → ℕ) : Prop :=
  ∀ σ, energy w σ = energyMin w → ∃ s, σ = locked w s

/-- §3.3，命题 3.4 的精确陈述：每个跨簇系数与 γ 相差至多 γ/(4W²)。 -/
def PairEstimate {m : ℕ} (w : Fin m → ℕ) : Prop :=
  ∀ i l : Fin m, i < l → |pairCoeff w i l - gamma w| ≤ gamma w / (4 * (total w : ℝ)^2)

/-- §3.1，式 (h4)：显式选取的 h 满足跨簇误差所需的小量估计。 -/
theorem step_bound_four {m : ℕ} (w : Fin m → ℕ) (hW : 0 < total w) :
    ((k m : ℝ)+2) * 2^(5*k m+8) * h w^8 ≤ 1 / (4*(total w : ℝ)^2) := by
  have hlin (n : ℕ) : n+2 ≤ 2^(n+1) := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ 2 (n+1)]; omega
  let K := k m
  let W := total w
  have hbase (a b : ℕ) (hab : a ≤ b) : (2 : ℕ)^a ≤ 2^b :=
    Nat.pow_le_pow_right (by decide) hab
  have hWW : W^2 ≤ W^8 := Nat.pow_le_pow_right hW (by decide)
  have hfac : 1 ≤ K.factorial^8 := Nat.succ_le_of_lt (pow_pos (Nat.factorial_pos _) _)
  have hpowers : (4 * (K+2) * 2^(5*K+8) : ℕ) ≤ (2^(K+3))^8 := by
    calc
      _ ≤ 4 * (2^(K+1)) * 2^(5*K+8) := by gcongr; exact hlin K
      _ = 2^(2+(K+1)+(5*K+8)) := by
        rw [pow_add 2 (2+(K+1)) (5*K+8), pow_add 2 2 (K+1)]
        norm_num
      _ ≤ 2^((K+3)*8) := hbase _ _ (by omega)
      _ = _ := pow_mul _ _ _
  have hnat : (4 * W^2 * (K+2) * 2^(5*K+8) : ℕ) ≤ (2^(K+3)*W*K.factorial)^8 := by
    calc
      _ = (4 * (K+2) * 2^(5*K+8)) * W^2 := by ring
      _ ≤ (2^(K+3))^8 * W^8 := Nat.mul_le_mul hpowers hWW
      _ ≤ ((2^(K+3))^8 * W^8) * K.factorial^8 := by
        simpa using Nat.mul_le_mul_left ((2^(K+3))^8 * W^8) hfac
      _ = _ := by simp [mul_pow]
  let D : ℝ := 2^(K+3) * (W : ℝ) * K.factorial
  have hWR : 0 < (W : ℝ) := by exact_mod_cast hW
  have hDR : 0 < D := by dsimp [D]; positivity
  have hreal : (4 : ℝ)*(W : ℝ)^2*((K : ℝ)+2)*2^(5*K+8) ≤ D^8 := by
    dsimp [D]
    exact_mod_cast hnat
  change ((K : ℝ)+2) * 2^(5*K+8) * (1/D)^8 ≤ 1/(4*(W : ℝ)^2)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = ((4 : ℝ)*(W : ℝ)^2*((K : ℝ)+2)*2^(5*K+8))/D^8 := by
      rw [div_pow, one_pow]
      ring
    _ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using hreal)

/-- §3.2，命题 3.2：将指定簇改成标准符号，其余簇保持原配置。 -/
def repair {m : ℕ} (w : Fin m → ℕ) (σ : Point m → Bool) (i : Fin m) (p : Point m) : Bool :=
  if p.1 = i then locked w (fun _ => true) p else σ p

def inEnergy {m : ℕ} (w : Fin m → ℕ) (σ : Point m → Bool) (i : Fin m) : ℝ :=
  pairs fun j j' : J m => kernel w (charge w σ) (i,j) (i,j')
def lockedAt {m : ℕ} (w : Fin m → ℕ) (σ : Point m → Bool) (i : Fin m) : Prop :=
  ∃ b : Bool, ∀ j : J m, σ (i,j) = locked w (fun _ => b) (i,j)

/-- §3.2，命题 3.2：给定原稿的簇内下降和跨簇上升估计，每一组最优符号都已锁定。 -/
theorem locking_of_repair_bounds {m : ℕ} (w : Fin m → ℕ) (hW : 1 < total w)
    (hw : ∀ i, 0 < w i)
    (hin : ∀ σ i, ¬ lockedAt w σ i →
      (2 : ℝ)^(2*k m+5) * (w i : ℝ)^2 * (total w : ℝ)^2 * c w i^2 ≤
      inEnergy w σ i - inEnergy w (repair w σ i) i)
    (hout : ∀ σ i, ¬ lockedAt w σ i →
      (energy w (repair w σ i) - inEnergy w (repair w σ i) i) -
      (energy w σ - inEnergy w σ i) ≤
      (2 : ℝ)^(2*k m+5) * (w i : ℝ) * (total w : ℝ) * c w i^2) : Locking w := by
  classical
  intro σ hσ
  have hW' : (1 : ℝ) < total w := by exact_mod_cast hW
  have hT : (0 : ℝ) < total w := by linarith
  have hh : 0 < h w := by unfold h; positivity
  have hall (i : Fin m) : lockedAt w σ i := by
    by_contra hbad
    have hi : (1 : ℝ) ≤ w i := by
      exact_mod_cast (hw i : 1 ≤ w i)
    have hi' : (0 : ℝ) < w i := by linarith
    have hc : 0 < c w i := by unfold c; positivity
    have hprod : 1 < (w i : ℝ) * (total w : ℝ) := by
      calc
        (1 : ℝ) < (total w : ℝ) := hW'
        _ ≤ (w i : ℝ) * (total w : ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) hT.le]
    have hiE := hin σ i hbad
    have hoE := hout σ i hbad
    have hminimal := (energyMin_spec w).2 (repair w σ i)
    rw [← hσ] at hminimal
    have hpositive : 0 < ((2 : ℝ)^(2*k m+5) * (w i : ℝ) * (total w : ℝ) * c w i^2) *
        ((w i : ℝ) * (total w : ℝ) - 1) :=
      mul_pos (by positivity) (sub_pos.mpr hprod)
    nlinarith
  choose s hs using hall
  refine ⟨s, ?_⟩
  funext p
  obtain ⟨i,j⟩ := p
  simpa [locked] using hs i j

/-- §3.3，命题 3.4：将原文两项误差和 (h4) 合并，得到 γ/(4W²) 的逐对误差。 -/
theorem pairEstimate_of_two_errors {m : ℕ} (w : Fin m → ℕ)
    (hγ : 0 ≤ gamma w)
    (h4 : ((k m : ℝ)+2) * 2^(5*k m+8) * h w^8 ≤ 1 / (4*(total w : ℝ)^2))
    (hnear : ∀ i l, i < l →
      |pairCoeff w i l - (gamma w + mu w 1 * mu w 3 / c w l^2)| ≤
        5 * ((k m : ℝ)+1) * 2^(4*k m+5) * gamma w * h w^8)
    (hfar : ∀ l, |mu w 1 * mu w 3 / c w l^2| ≤
      (((k m : ℝ)+2)/2) * gamma w * h w^8) : PairEstimate w := by
  intro i l hil
  let B : ℝ := 2^(4*k m+5)
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hp : (1 : ℝ) ≤ 2^(k m) := one_le_pow₀ (by norm_num)
  have hk : 0 ≤ (k m : ℝ) := by positivity
  have hlarge : (2 : ℝ)^(5*k m+8) = B * (2^(k m) * 8) := by
    rw [show 5*k m+8 = (4*k m+5) + (k m+3) by omega, pow_add, pow_add 2 (k m) 3]
    norm_num [B]
  have hk1 : ((k m : ℝ)+2)/2 ≤ ((k m : ℝ)+2)*B := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ (k m : ℝ)+2) (sub_nonneg.mpr hB)]
  have hk2 : 5*((k m : ℝ)+1)*B ≤ 5*((k m : ℝ)+2)*B := by nlinarith
  have hcoef : 5*((k m : ℝ)+1)*B + ((k m : ℝ)+2)/2 ≤ ((k m : ℝ)+2)*2^(5*k m+8) := by
    rw [hlarge]
    have hbs : 0 ≤ ((k m : ℝ)+2)*B := mul_nonneg (by positivity) (by linarith)
    nlinarith [mul_nonneg hbs (sub_nonneg.mpr hp)]
  have hh : 0 ≤ h w ^ 8 := by positivity
  have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hγ) hh
  have hc := mul_le_mul_of_nonneg_left h4 hγ
  have hsum := add_le_add (hnear i l hil) (hfar l)
  have ha := abs_add_le (pairCoeff w i l - (gamma w + mu w 1 * mu w 3 / c w l^2))
    (mu w 1 * mu w 3 / c w l^2)
  rw [show pairCoeff w i l - (gamma w + mu w 1 * mu w 3 / c w l^2) +
      mu w 1 * mu w 3 / c w l^2 = pairCoeff w i l - gamma w by ring] at ha
  dsimp [B] at hr
  rw [one_div] at hc
  rw [div_eq_mul_inv]
  nlinarith

/-- §3.4，式 (3.12)，锁定配置的能量与划分和的平方的误差至多为 γ/8。 -/
def EnergyFormula {m : ℕ} (w : Fin m → ℕ) : Prop :=
  ∀ s, |energy w (locked w s) - E0 w -
    gamma w / 2 * ((signedSum w s : ℝ)^2 - sumSq w)| ≤ gamma w / 8

/-- §3.3，式 (3.7)：每个锁定点的带符号电量为 wᵢsᵢPᵢⱼ。 -/
theorem locked_charge {m : ℕ} (w : Fin m → ℕ) (s : Fin m → Bool) (p : Point m) :
    charge w (locked w s) p = (w p.1 : ℝ) * (signZ (s p.1) : ℝ) * P w p := by
  unfold charge u locked
  by_cases hp : 0 ≤ P w p
  · cases hs : s p.1 <;> simp [hp, hs, abs_of_nonneg hp, signZ]
  · cases hs : s p.1 <;> simp [hp, hs, abs_of_neg (lt_of_not_ge hp), signZ]

/-- §3.3，式 (3.7)：各簇符号平方恒为一。 -/
theorem sign_sq (x : Bool) : (signZ x : ℝ)^2 = 1 := by cases x <;> norm_num [signZ]

/-- §3.3，式 (3.7)：固定系数可以移出点对求和。 -/
theorem pairs_scale {n : ℕ} (a : ℝ) (f : Fin n → Fin n → ℝ) :
    pairs (fun i j => a * f i j) = a * pairs f := by
  simp only [pairs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

/-- §3.3，式 (3.7)：锁定配置的能量精确分解为 E₀ 与两两跨簇项之和。 -/
theorem energy_locked {m : ℕ} (w : Fin m → ℕ) (s : Fin m → Bool) :
    energy w (locked w s) = E0 w + pairs (fun i l : Fin m =>
      ((w i : ℝ) * (signZ (s i) : ℝ)) * ((w l : ℝ) * (signZ (s l) : ℝ)) *
        pairCoeff w i l) := by
  have hk (i l : Fin m) (j j' : J m) :
      kernel w (charge w (locked w s)) (i,j) (l,j') =
      (((w i : ℝ) * (signZ (s i) : ℝ)) * ((w l : ℝ) * (signZ (s l) : ℝ))) *
        kernel w (P w) (i,j) (l,j') := by
    simp only [kernel, locked_charge, Prod.fst]
    ring
  have hd (i : Fin m) :
      ((w i : ℝ) * (signZ (s i) : ℝ)) * ((w i : ℝ) * (signZ (s i) : ℝ)) =
      (w i : ℝ)^2 := by
    calc
      _ = (w i : ℝ)^2 * (signZ (s i) : ℝ)^2 := by ring
      _ = _ := by rw [sign_sq, mul_one]
  unfold energy E0
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [hk, hd, pairs_scale]
  · congr 1
    funext i l
    simp only [hk, pairCoeff, Finset.mul_sum]

/-- §3.4，命题 3.5：一般实数有限和的平方分为对角与两倍的严格三角项。 -/
theorem square_sum {n : ℕ} (a : Fin n → ℝ) :
    (∑ i, a i)^2 = (∑ i, (a i)^2) + 2 * pairs (fun i j => a i * a j) := by
  classical
  let F := fun i j : Fin n => if i < j then a i * a j else 0
  have split (i j : Fin n) :
      a i * a j = (if j = i then a i ^ 2 else 0) + F i j + F j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [F, hij, ne_of_gt hij, not_lt_of_ge (le_of_lt hij)]
    · simp [F, pow_two]
    · simp [F, hji, ne_of_lt hji, not_lt_of_ge (le_of_lt hji), mul_comm]
  have hswap : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := Finset.sum_comm
  calc
    _ = ∑ i, ∑ j, a i * a j := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = (∑ i, (a i)^2) + (∑ i, ∑ j, F i j) + (∑ i, ∑ j, F j i) := by
      simp_rw [split, Finset.sum_add_distrib]
      simp
    _ = _ := by rw [hswap]; change _ = _ + 2 * (∑ i, ∑ j, F i j); ring

/-- §3.4，命题 3.5：有序点对误差的绝对值由同指标非负上界之和控制。 -/
theorem pairs_abs_bound {n : ℕ} (f g : Fin n → Fin n → ℝ)
    (hb : ∀ i j, i < j → |f i j| ≤ g i j) : |pairs f| ≤ pairs g := by
  unfold pairs
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  by_cases hlt : i < j
  · simpa [hlt] using hb i j hlt
  · simp [hlt]

/-- §3.4，命题 3.5：严格三角求和的差等于对应各项之差的和。 -/
theorem pairs_sub {n : ℕ} (a b : Fin n → Fin n → ℝ) :
    pairs a - pairs b = pairs (fun i j => a i j - b i j) := by
  simp only [pairs, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

/-- §3.2，引理 3.1，式 (3.5)：k 阶带符号二项和消去所有次数小于 k 的单项式。 -/
theorem vanishing_moment (k e : ℕ) (he : e < k) :
    ∑ j ∈ Finset.range (k+1), d k j * (j : ℝ)^e = 0 := by
  induction k generalizing e with
  | zero => omega
  | succ k ih =>
    rw [binomial_shift k (fun j : ℕ => (j : ℝ)^e)]
    have expand (j : ℕ) :
        (((j+1 : ℕ) : ℝ))^e =
        ∑ a ∈ Finset.range (e+1), (j : ℝ)^a * (e.choose a : ℝ) := by
      simp [Nat.cast_add, add_pow]
    have hsum :
        (∑ j ∈ Finset.range (k+1), d k j * ((j+1 : ℕ) : ℝ)^e) =
        ∑ a ∈ Finset.range (e+1),
          (∑ j ∈ Finset.range (k+1), d k j * (j : ℝ)^a) * (e.choose a : ℝ) := by
      simp_rw [expand, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    have low : ∑ a ∈ Finset.range e,
        (∑ j ∈ Finset.range (k+1), d k j * (j : ℝ)^a) * (e.choose a : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have hl := Finset.mem_range.mp ha
      rw [ih a (by omega), zero_mul]
    rw [hsum, Finset.sum_range_succ (fun a =>
      (∑ j ∈ Finset.range (k+1), d k j * (j : ℝ)^a) * (e.choose a : ℝ)) e, low]
    simp

/-- §3.2，引理 3.1，式 (3.6)：次数和不超过 2k−2 的单项式被双重加权和消去。 -/
theorem vanishing_double_moment (k a b : ℕ) (hdeg : a+b+2 ≤ 2*k) :
    (∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
      (d k i * d k j) * (i : ℝ)^a * (j : ℝ)^b) = 0 := by
  have heq (i j : ℕ) : (d k i * d k j) * (i : ℝ)^a * (j : ℝ)^b =
      (d k i * (i : ℝ)^a) * (d k j * (j : ℝ)^b) := by ring
  simp_rw [heq]
  rw [show (∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
      (d k i * (i : ℝ)^a) * (d k j * (j : ℝ)^b)) =
      (∑ i ∈ Finset.range (k+1), d k i * (i : ℝ)^a) *
        (∑ j ∈ Finset.range (k+1), d k j * (j : ℝ)^b) by
          simp only [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm]
  rcases (show a < k ∨ b < k by omega) with ha | hb
  · rw [vanishing_moment _ _ ha, zero_mul]
  · rw [vanishing_moment _ _ hb, mul_zero]

def lambda (k : ℕ) (z : Fin (k+1) → Bool) : ℝ :=
  pairs fun i j => d k i.val * d k j.val *
    ((signZ (z i) : ℝ) * (signZ (z j) : ℝ) - 1) / ((i.val : ℝ) - j.val)^2

/-- §3.2，引理 3.1：常符号配置的 Λ 为零。 -/
theorem lambda_constant (k : ℕ) (b : Bool) : lambda k (fun _ => b) = 0 := by
  cases b <;> simp [lambda, pairs, signZ]

/-- §3.2，引理 3.1：乘上 (k!)² 后，Λ 的所有分母整除该因子，得到整数。 -/
theorem factorial_sq_lambda_integer (k : ℕ) (z : Fin (k+1) → Bool) :
    ∃ v : ℤ, (k.factorial : ℝ)^2 * lambda k z = (v : ℝ) := by
  let D (j : Fin (k+1)) : ℤ := (-1 : ℤ)^j.val * (k.choose j.val : ℤ)
  let B (i j : Fin (k+1)) : ℕ := k.factorial / (j.val-i.val)
  let V (i j : Fin (k+1)) : ℤ :=
    D i * D j * (signZ (z i) * signZ (z j) - 1) * (B i j : ℤ)^2
  refine ⟨∑ i, ∑ j, if i < j then V i j else 0, ?_⟩
  unfold lambda
  rw [← pairs_scale]
  simp only [pairs, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [if_pos hij]
    have hlt : i.val < j.val := hij
    have hj := j.isLt
    have hpos : 0 < j.val-i.val := by omega
    have hdiv : (j.val-i.val) ∣ k.factorial := Nat.dvd_factorial hpos (by omega)
    have hprod : B i j * (j.val-i.val) = k.factorial := Nat.div_mul_cancel hdiv
    have hR : (B i j : ℝ) * ((j.val : ℝ)-i.val) = k.factorial := by
      have hcast : (B i j : ℝ) * ((j.val-i.val : ℕ) : ℝ) = k.factorial := by
        exact_mod_cast hprod
      simpa [Nat.cast_sub hlt.le] using hcast
    have hgap : (i.val : ℝ) - j.val ≠ 0 := by
      have h' : (i.val : ℝ) < j.val := by exact_mod_cast hlt
      linarith
    have hD (v : Fin (k+1)) : (D v : ℝ) = d k v.val := by simp [D, d]
    dsimp only [V]
    push_cast
    rw [hD, hD, ← hR]
    field_simp [hgap] <;> ring
  · simp [hij]

/-- §3.2，引理 3.1：Λ 一旦严格为正，就至少为 1/(k!)²。 -/
theorem lambda_gap_of_pos (k : ℕ) (z : Fin (k+1) → Bool) (hp : 0 < lambda k z) :
    1 / (k.factorial : ℝ)^2 ≤ lambda k z := by
  obtain ⟨v, hv⟩ := factorial_sq_lambda_integer k z
  have hf : (0 : ℝ) < (k.factorial : ℝ)^2 := by positivity
  have hvpos : (0 : ℝ) < v := by rw [← hv]; exact mul_pos hf hp
  have hz : (0 : ℤ) < v := by exact_mod_cast hvpos
  have hz' : (1 : ℤ) ≤ v := by omega
  have hr : (1 : ℝ) ≤ v := by exact_mod_cast hz'
  apply (div_le_iff₀ hf).mpr
  rw [mul_comm, hv]
  exact hr

/-- §3.2，引理 3.1，式 (3.3)：若差商的加权双和消失，则对角导数的平方和给出 Λ 的精确值。 -/
theorem sos_of_double_sum (k : ℕ) (z : Fin (k+1) → Bool) (p : Polynomial ℝ)
    (hp : ∀ i : Fin (k+1), p.eval (i.val : ℝ) = (signZ (z i) : ℝ))
    (hD : (∑ i : Fin (k+1), ∑ j : Fin (k+1),
      d k i.val * d k j.val *
        (if i = j then p.derivative.eval (i.val : ℝ) else
          (p.eval (i.val : ℝ) - p.eval (j.val : ℝ)) / ((i.val : ℝ) - j.val))^2) = 0) :
    lambda k z = (1/4 : ℝ) * ∑ i : Fin (k+1), d k i.val ^ 2 * (p.derivative.eval (i.val : ℝ))^2 := by
  let V (i j : Fin (k+1)) := d k i.val * d k j.val *
    ((signZ (z i) : ℝ) * (signZ (z j) : ℝ) - 1) / ((i.val : ℝ) - j.val)^2
  let F (i j : Fin (k+1)) := if i < j then V i j else 0
  have vsym (i j : Fin (k+1)) : V j i = V i j := by
    dsimp [V]
    rw [show ((j.val : ℝ) - i.val)^2 = ((i.val : ℝ) - j.val)^2 by ring]
    ring
  have off (i j : Fin (k+1)) :
      d k i.val * d k j.val *
        ((p.eval (i.val : ℝ) - p.eval (j.val : ℝ)) / ((i.val : ℝ) - j.val))^2 =
      -2 * V i j := by
    dsimp [V]
    rw [hp, hp, div_pow]
    have hs : ((signZ (z i) : ℝ) - (signZ (z j) : ℝ))^2 =
        -2 * ((signZ (z i) : ℝ) * (signZ (z j) : ℝ) - 1) := by
      nlinarith [sign_sq (z i), sign_sq (z j)]
    rw [hs]
    ring
  have part (i j : Fin (k+1)) :
      d k i.val * d k j.val *
        (if i = j then p.derivative.eval (i.val : ℝ) else
          (p.eval (i.val : ℝ) - p.eval (j.val : ℝ)) / ((i.val : ℝ) - j.val))^2 =
      (if j = i then d k i.val ^ 2 * (p.derivative.eval (i.val : ℝ))^2 else 0)
        - 2 * F i j - 2 * F j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [ne_of_lt hij, ne_of_gt hij, F, hij, not_lt_of_ge hij.le, off]
    · simp [F, pow_two]
    · simp [ne_of_lt hji, ne_of_gt hji, F, hji, not_lt_of_ge hji.le, off, vsym j i]
  have hswap : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := Finset.sum_comm
  simp_rw [part, Finset.sum_sub_distrib, ← Finset.mul_sum] at hD
  simp [hswap] at hD
  change (∑ i, ∑ j, F i j) = _
  linarith

/-- §3.2，引理 3.1：插值节点 0,…,k 转成实数后仍然互不相同。 -/
theorem nodes_injective (k : ℕ) :
    Function.Injective (fun i : Fin (k+1) => (i.val : ℝ)) := by
  intro i j hij
  apply Fin.ext
  change (i.val : ℝ) = j.val at hij
  exact_mod_cast hij

/-- §3.2，引理 3.1：次数不超过 k 的多项式次数小于节点数 k+1。 -/
theorem degree_lt_nodes {k : ℕ} {p : Polynomial ℝ} (hdeg : p.natDegree ≤ k) :
    p.degree < ((Finset.univ : Finset (Fin (k+1))).card : WithBot ℕ) := by
  rw [Finset.card_univ, Fintype.card_fin]
  exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le hdeg)
    (by exact_mod_cast (Nat.lt_succ_self k))

/-- §3.2，引理 3.1：存在唯一一个次数不超过 k 的实系数多项式，在各节点取给定符号。 -/
theorem interpolation_existsUnique (k : ℕ) (z : Fin (k+1) → Bool) :
    ∃! p : Polynomial ℝ, p.natDegree ≤ k ∧
      ∀ i : Fin (k+1), p.eval (i.val : ℝ) = (signZ (z i) : ℝ) := by
  classical
  let x := fun i : Fin (k+1) => (i.val : ℝ)
  let y := fun i : Fin (k+1) => (signZ (z i) : ℝ)
  let p := Lagrange.interpolate Finset.univ x y
  have hnodes : Set.InjOn x (Finset.univ : Finset (Fin (k+1))) :=
    (nodes_injective k).injOn
  have hdeg : p.natDegree ≤ k := by
    apply Polynomial.natDegree_le_of_degree_le
    simpa [p] using Lagrange.degree_interpolate_le y hnodes
  have heval (i : Fin (k+1)) : p.eval (i.val : ℝ) = (signZ (z i) : ℝ) :=
    Lagrange.eval_interpolate_at_node y hnodes (Finset.mem_univ i)
  refine ⟨p, ⟨hdeg, heval⟩, ?_⟩
  rintro q ⟨hq, hqe⟩
  exact Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hnodes
    (degree_lt_nodes hq) (degree_lt_nodes hdeg) (fun i _ => (hqe i).trans (heval i).symm)

/-- §3.2，引理 3.1：非常符号配置的插值多项式的导数至少在一个节点非零。 -/
theorem exists_derivative_ne_zero (k : ℕ) (z : Fin (k+1) → Bool) (p : Polynomial ℝ)
    (hdeg : p.natDegree ≤ k) (hp : ∀ i : Fin (k+1), p.eval (i.val : ℝ) = (signZ (z i) : ℝ))
    (hn : ¬ ∃ b : Bool, ∀ i, z i = b) :
    ∃ i : Fin (k+1), p.derivative.eval (i.val : ℝ) ≠ 0 := by
  classical
  by_contra! h
  have hder : p.derivative.natDegree ≤ k :=
    (Polynomial.natDegree_derivative_le p).trans ((Nat.sub_le _ _).trans hdeg)
  have hzero : p.derivative = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ (nodes_injective k).injOn
      (degree_lt_nodes hder) (fun i _ => h i)
  have hc := Polynomial.eq_C_of_derivative_eq_zero hzero
  have heq (i : Fin (k+1)) : (signZ (z i) : ℝ) = (signZ (z 0) : ℝ) := by
    rw [← hp i, ← hp 0, hc]
    simp
  apply hn
  refine ⟨z 0, ?_⟩
  intro i
  have hh := heq i
  have hs : Function.Injective (fun b : Bool => (signZ b : ℝ)) := by
    intro a b hab
    cases a <;> cases b <;> first | rfl | norm_num [signZ] at hab
  exact hs hh

/-- §3.2，引理 3.1：平方和恒等式一旦成立，非常符号配置的 Λ 至少为 1/(k!)²。 -/
theorem lambda_gap_of_sos (k : ℕ) (z : Fin (k+1) → Bool) (p : Polynomial ℝ)
    (hdeg : p.natDegree ≤ k) (hp : ∀ i : Fin (k+1), p.eval (i.val : ℝ) = (signZ (z i) : ℝ))
    (hS : lambda k z = (1/4 : ℝ) * ∑ i : Fin (k+1),
      d k i.val^2 * (p.derivative.eval (i.val : ℝ))^2)
    (hn : ¬ ∃ b : Bool, ∀ i, z i = b) : 1/(k.factorial : ℝ)^2 ≤ lambda k z := by
  obtain ⟨i, hi⟩ := exists_derivative_ne_zero k z p hdeg hp hn
  have hle : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
  have hc : (0 : ℝ) < (k.choose i.val : ℝ) := by exact_mod_cast Nat.choose_pos hle
  have hd : d k i.val ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt hc)
  have hsingle : 0 < d k i.val^2 * (p.derivative.eval (i.val : ℝ))^2 :=
    mul_pos (sq_pos_of_ne_zero hd) (sq_pos_of_ne_zero hi)
  have hall (j : Fin (k+1)) : 0 ≤ d k j.val^2 * (p.derivative.eval (j.val : ℝ))^2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (k+1)))) =>
    hall j) (Finset.mem_univ i)
  apply lambda_gap_of_pos
  rw [hS]
  exact mul_pos (by norm_num) (lt_of_lt_of_le hsingle hsum)

/-- §3.4，命题 3.5：由命题 3.4 的逐对估计推出原式 (3.12) 的 γ/8 总误差。 -/
theorem energyFormula_of_pairEstimate {m : ℕ} (w : Fin m → ℕ)
    (hW : 0 < total w) (hγ : 0 ≤ gamma w) (hK : PairEstimate w) : EnergyFormula w := by
  intro s
  let x := fun i : Fin m => (w i : ℝ) * (signZ (s i) : ℝ)
  let b := gamma w / (4 * (total w : ℝ)^2)
  have hW' : (0 : ℝ) < total w := by exact_mod_cast hW
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hx (i : Fin m) : |x i| = w i := by
    cases hs : s i <;> simp [x, hs, signZ]
  have hsum : (∑ i, x i) = (signedSum w s : ℝ) := by simp [x, signedSum]
  have hsumw : (∑ i, (w i : ℝ)) = (total w : ℝ) := by simp [total]
  have hx2 : (∑ i, (x i)^2) = sumSq w := by
    unfold sumSq
    apply Finset.sum_congr rfl
    intro i _
    simp [x, mul_pow, sign_sq]
  have hcross := square_sum x
  rw [hsum, hx2] at hcross
  have hcrossw := square_sum (fun i => (w i : ℝ))
  rw [hsumw] at hcrossw
  have hweights : pairs (fun i j => (w i : ℝ) * w j) ≤ (total w : ℝ)^2 / 2 := by
    have hn : 0 ≤ ∑ i, (w i : ℝ)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hpoint (i j : Fin m) (hij : i < j) :
      |(x i * x j * pairCoeff w i j) - gamma w * (x i * x j)| ≤
      b * ((w i : ℝ) * w j) := by
    rw [show x i * x j * pairCoeff w i j - gamma w * (x i * x j) =
      (x i * x j) * (pairCoeff w i j - gamma w) by ring, abs_mul, abs_mul, hx, hx, mul_comm b]
    exact mul_le_mul_of_nonneg_left (hK i j hij) (by positivity)
  have hbound := pairs_abs_bound _ _ hpoint
  rw [← pairs_sub, pairs_scale, pairs_scale] at hbound
  have htotal : b * ((total w : ℝ)^2 / 2) = gamma w / 8 := by
    dsimp [b]
    field_simp [ne_of_gt hW']
    <;> ring
  have happrox : |pairs (fun i j => x i * x j * pairCoeff w i j) -
      gamma w * pairs (fun i j => x i * x j)| ≤ gamma w / 8 :=
    hbound.trans ((mul_le_mul_of_nonneg_left hweights hb).trans_eq htotal)
  rw [energy_locked]
  change |E0 w + pairs (fun i j => x i * x j * pairCoeff w i j) - E0 w -
    gamma w / 2 * ((signedSum w s : ℝ)^2 - sumSq w)| ≤ _
  rw [add_sub_cancel_left, show (signedSum w s : ℝ)^2 - sumSq w =
    2 * pairs (fun i j => x i * x j) by linarith]
  convert happrox using 2 <;> ring

/-- §3.4，命题 3.5：由锁定、正的 γ 和式 (3.12) 推出可划分与不可划分两侧的精确间隙。 -/
theorem partitionGap {m : ℕ} (w : Fin m → ℕ) (hγ : 0 < gamma w)
    (hlock : Locking w) (hformula : EnergyFormula w) :
    (Partitions w → energyMin w ≤ theta w - delta w) ∧
    (¬ Partitions w → theta w + delta w ≤ energyMin w) := by
  obtain ⟨hattain, hmin⟩ := energyMin_spec w
  constructor
  · rintro ⟨s, hs⟩
    have hb := (abs_le.mp (hformula s)).2
    rw [hs] at hb
    simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_sub] at hb
    unfold theta delta
    have h := hmin (locked w s)
    linarith
  · intro hn
    obtain ⟨σ, hσ⟩ := hattain
    obtain ⟨s, rfl⟩ := hlock σ hσ
    have hnz : signedSum w s ≠ 0 := fun he => hn ⟨s, he⟩
    have hsqZ : (1 : ℤ) ≤ signedSum w s ^ 2 := by
      have hp := sq_pos_of_ne_zero hnz
      omega
    have hsq : (1 : ℝ) ≤ (signedSum w s : ℝ)^2 := by exact_mod_cast hsqZ
    have hmul := mul_nonneg (le_of_lt hγ) (sub_nonneg.mpr hsq)
    have hb := (abs_le.mp (hformula s)).1
    unfold theta delta
    nlinarith

/-- §3.4，命题 3.5：给定命题 3.2、命题 3.4 与 γ>0，整数划分与原构造的能量具有两侧间隙。 -/
theorem partitionGap_of_pairEstimate {m : ℕ} (w : Fin m → ℕ) (hW : 0 < total w)
    (hγ : 0 < gamma w) (hlock : Locking w) (hK : PairEstimate w) :
    (Partitions w → energyMin w ≤ theta w - delta w) ∧
    (¬ Partitions w → theta w + delta w ≤ energyMin w) :=
  partitionGap w hγ hlock (energyFormula_of_pairEstimate w hW hγ.le hK)

#print axioms energies_nonempty
#print axioms binomial_shift
#print axioms partial_fraction
#print axioms vanishing_moment
#print axioms vanishing_double_moment
#print axioms lambda_constant
#print axioms factorial_sq_lambda_integer
#print axioms lambda_gap_of_pos
#print axioms sos_of_double_sum
#print axioms interpolation_existsUnique
#print axioms exists_derivative_ne_zero
#print axioms lambda_gap_of_sos
#print axioms energyMin_spec
#print axioms locked_charge
#print axioms energy_locked
#print axioms step_bound_four
#print axioms locking_of_repair_bounds
#print axioms pairEstimate_of_two_errors
#print axioms square_sum
#print axioms pairs_abs_bound
#print axioms energyFormula_of_pairEstimate
#print axioms partitionGap
#print axioms partitionGap_of_pairEstimate

end RankOne.Clusters
