import RankOne.InstanceData

/-! Appendix B. Polynomial bounds on the numerator and denominator sizes of
the exact reduction data, independent of the implementation of rational arithmetic. -/

namespace RankOne.BitLength

open RankOne.Clusters
open scoped BigOperators Matrix Polynomial

noncomputable section

/-- The magnitude of each reduced integer in the fraction has at most
`bits + 1` binary digits. Each signed integer thus uses at most `bits + 2`
digits under the convention in Appendix B. -/
def Bounded (bits : ℕ) (x : ℝ) : Prop :=
  ∃ q : ℚ, (q : ℝ) = x ∧ q.num.natAbs.size ≤ bits + 1 ∧ q.den.size ≤ bits + 1

-- The arithmetic lemmas keep a fraction before reduction. Reducing it can
-- only lower the magnitude of either integer.
private def FractionBound (bits : ℕ) (x : ℝ) : Prop :=
  ∃ p q : ℤ, q ≠ 0 ∧ |p| ≤ (2 : ℤ) ^ bits ∧ |q| ≤ (2 : ℤ) ^ bits ∧
    x = (p : ℝ) / (q : ℝ)

namespace FractionBound

private theorem integer {bits : ℕ} {p : ℤ} (hp : |p| ≤ (2 : ℤ) ^ bits) :
    FractionBound bits (p : ℝ) := by
  exact ⟨p, 1, one_ne_zero, hp, by simpa using
    (one_le_pow₀ (by decide : (1 : ℤ) ≤ 2) (n := bits)), by simp⟩

private theorem natural {bits n : ℕ} (hn : n ≤ 2 ^ bits) :
    FractionBound bits (n : ℝ) := by
  simpa using integer (p := (n : ℤ)) (bits := bits) (by exact_mod_cast (hn : n ≤ 2 ^ bits))

private theorem zero : FractionBound 0 0 := by simpa using natural (n := 0) (bits := 0) (by decide)
private theorem one : FractionBound 0 1 := by simpa using natural (n := 1) (bits := 0) (by decide)

private theorem mono {a b : ℕ} {x : ℝ} (h : FractionBound a x) (hab : a ≤ b) :
    FractionBound b x := by
  obtain ⟨p, q, hq, hp, hb, rfl⟩ := h
  have h := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hab
  exact ⟨p, q, hq, hp.trans h, hb.trans h, rfl⟩

private theorem neg {n : ℕ} {x : ℝ} (h : FractionBound n x) : FractionBound n (-x) := by
  obtain ⟨p, q, hq, hp, hb, rfl⟩ := h
  exact ⟨-p, q, hq, by rwa [abs_neg], hb, by push_cast; ring⟩

private theorem abs {n : ℕ} {x : ℝ} (h : FractionBound n x) : FractionBound n |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rwa [abs_of_nonneg hx]
  · rw [abs_of_neg hx]
    exact h.neg

private theorem add {a b : ℕ} {x y : ℝ} (hx : FractionBound a x) (hy : FractionBound b y) :
    FractionBound (a + b + 1) (x + y) := by
  obtain ⟨p, q, hq, hp, hQ, rfl⟩ := hx
  obtain ⟨r, s, hs, hr, hS, rfl⟩ := hy
  have hps : |p| * |s| ≤ (2 : ℤ) ^ (a + b) := by
    rw [pow_add]
    exact mul_le_mul hp hS (abs_nonneg _) (by positivity)
  have hrq : |r| * |q| ≤ (2 : ℤ) ^ (a + b) := by
    rw [pow_add, mul_comm ((2 : ℤ) ^ a)]
    exact mul_le_mul hr hQ (abs_nonneg _) (by positivity)
  refine ⟨p * s + r * q, q * s, mul_ne_zero hq hs, ?_, ?_, ?_⟩
  · calc
      _ ≤ |p * s| + |r * q| := abs_add_le _ _
      _ ≤ (2 : ℤ) ^ (a + b) + 2 ^ (a + b) := by
        simpa only [abs_mul] using add_le_add hps hrq
      _ = 2 ^ (a + b + 1) := by rw [pow_succ]; ring
  · rw [abs_mul]
    calc
      _ ≤ (2 : ℤ) ^ a * 2 ^ b := mul_le_mul hQ hS (abs_nonneg _) (by positivity)
      _ ≤ 2 ^ (a + b + 1) := by rw [← pow_add]; exact pow_le_pow_right₀ (by decide) (by omega)
  · have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
    push_cast
    rw [div_add_div _ _ hq' hs', mul_comm (q : ℝ) (r : ℝ)]

private theorem sub {a b : ℕ} {x y : ℝ} (hx : FractionBound a x) (hy : FractionBound b y) :
    FractionBound (a + b + 1) (x - y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg

private theorem mul {a b : ℕ} {x y : ℝ} (hx : FractionBound a x) (hy : FractionBound b y) :
    FractionBound (a + b) (x * y) := by
  obtain ⟨p, q, hq, hp, hQ, rfl⟩ := hx
  obtain ⟨r, s, hs, hr, hS, rfl⟩ := hy
  refine ⟨p * r, q * s, mul_ne_zero hq hs, ?_, ?_, by push_cast; rw [div_mul_div_comm]⟩
  · rw [abs_mul, pow_add]
    exact mul_le_mul hp hr (abs_nonneg _) (by positivity)
  · rw [abs_mul, pow_add]
    exact mul_le_mul hQ hS (abs_nonneg _) (by positivity)

private theorem inv {a : ℕ} {x : ℝ} (hx : FractionBound a x) : FractionBound a x⁻¹ := by
  obtain ⟨p, q, hq, hp, hQ, rfl⟩ := hx
  by_cases hp0 : p = 0
  · simpa [hp0] using zero.mono (Nat.zero_le a)
  · exact ⟨q, p, hp0, hQ, hp, inv_div _ _⟩

private theorem div {a b : ℕ} {x y : ℝ} (hx : FractionBound a x) (hy : FractionBound b y) :
    FractionBound (a + b) (x / y) := by rw [div_eq_mul_inv]; exact hx.mul hy.inv

private theorem pow {a : ℕ} {x : ℝ} (hx : FractionBound a x) (n : ℕ) :
    FractionBound (a * n) (x ^ n) := by
  induction n with
  | zero => simpa using one
  | succ k ih => simpa only [Nat.mul_succ, pow_succ] using ih.mul hx

private theorem ite {a b : ℕ} {x y : ℝ} {p : Prop} [Decidable p]
    (hx : FractionBound a x) (hy : FractionBound b y) :
    FractionBound (a + b) (if p then x else y) := by
  split
  · exact hx.mono (by omega)
  · exact hy.mono (by omega)

private theorem sum {ι : Type*} {a : ℕ} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, FractionBound a (f i)) :
    FractionBound (s.card * (a + 1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    have hi' := h i (Finset.mem_insert_self _ _)
    have hs' := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    convert hi'.add hs' using 1
    omega

private theorem ceil {a : ℕ} {x : ℝ} (hx : FractionBound a x) :
    FractionBound a (⌈x⌉ : ℤ) := by
  obtain ⟨p, q, hq, hp, _, rfl⟩ := hx
  have hq' : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast (Int.one_le_abs hq)
  have hp' : |(p : ℝ)| ≤ (2 : ℝ) ^ a := by exact_mod_cast hp
  have habs : |(p : ℝ) / (q : ℝ)| ≤ (2 : ℝ) ^ a := by
    rw [abs_div]
    apply (div_le_iff₀ (by linarith : 0 < |(q : ℝ)|)).mpr
    exact hp'.trans (le_mul_of_one_le_right (by positivity) hq')
  apply integer
  rw [abs_le]
  refine ⟨?_, Int.ceil_le.mpr (by exact_mod_cast (le_abs_self _).trans habs)⟩
  have h₀ := (abs_le.mp habs).1.trans (Int.le_ceil ((p : ℝ) / (q : ℝ)))
  exact_mod_cast h₀

private theorem reduced {a : ℕ} {x : ℝ} (hx : FractionBound a x) : Bounded a x := by
  obtain ⟨p, q, hq, hp, hQ, rfl⟩ := hx
  let z : ℚ := (p : ℚ) / (q : ℚ)
  obtain ⟨c, hpz, hqz⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den p hq
  have hcp : 1 ≤ c.natAbs := by
    have : c ≠ 0 := fun hz => hq (by simpa [hz] using hqz)
    exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr this)
  have hpz' := congrArg Int.natAbs hpz
  have hqz' := congrArg Int.natAbs hqz
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hpz' hqz'
  have hp' : p.natAbs ≤ 2 ^ a := by
    exact_mod_cast (show (p.natAbs : ℤ) ≤ (2 : ℤ) ^ a by simpa using hp)
  have hq' : q.natAbs ≤ 2 ^ a := by
    exact_mod_cast (show (q.natAbs : ℤ) ≤ (2 : ℤ) ^ a by simpa using hQ)
  refine ⟨z, by simp [z], ?_, ?_⟩
  · rw [← Nat.size_pow (n := a)]
    exact Nat.size_le_size ((Nat.le_mul_of_pos_left _ hcp).trans (hpz'.symm.trans_le hp'))
  · rw [← Nat.size_pow (n := a)]
    exact Nat.size_le_size ((Nat.le_mul_of_pos_left _ hcp).trans (hqz'.symm.trans_le hq'))

private theorem smallNatural {n b : ℕ} (h : n ≤ b) : FractionBound b (n : ℝ) :=
  natural ((Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) h))

private theorem finiteSum {ι : Type*} [Fintype ι] {a n : ℕ} (f : ι → ℝ)
    (hn : Fintype.card ι ≤ n) (hf : ∀ i, FractionBound a (f i)) :
    FractionBound (n * (a + 1)) (∑ i, f i) :=
  (sum Finset.univ f (fun i _ => hf i)).mono
    (Nat.mul_le_mul_right _ (by simpa only [Finset.card_univ] using hn))

end FractionBound

/-- The total binary length of the input weights, with one digit for zero. -/
def inputLength {m : ℕ} (w : Fin m → ℕ) : ℕ :=
  ∑ i, max 1 (w i).size

private theorem clusterCount_le_length {m : ℕ} (w : Fin m → ℕ) :
    m ≤ inputLength w := by
  calc
    m = ∑ _i : Fin m, (1 : ℕ) := by simp
    _ ≤ inputLength w := Finset.sum_le_sum fun _ _ => le_max_left _ _

private theorem weightSize_le_length {m : ℕ} (w : Fin m → ℕ) (i : Fin m) :
    (w i).size ≤ inputLength w :=
  (le_max_right _ _).trans (Finset.single_le_sum
    (f := fun j => max 1 (w j).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

-- A sum of k fractions with a common bit budget a has budget k * (a + 1).
-- These formulas are also evaluated in the polynomial semiring below.
private def sumBits {R : Type*} [Semiring R] (count bits : R) : R :=
  count * (bits + 1)

private def hBits {R : Type*} [Semiring R] (b : R) : R :=
  b + sumBits b b + b * b

private def rBits {R : Type*} [Semiring R] (b : R) : R :=
  b + hBits b + 1

private def cBits {R : Type*} [Semiring R] (b : R) : R :=
  hBits b * b

private def tBits {R : Type*} [Semiring R] (b : R) : R :=
  cBits b + rBits b

private def chargeBits {R : Type*} [Semiring R] (b : R) : R :=
  b + (cBits b * 2 + rBits b + 1)

private def uBits {R : Type*} [Semiring R] (b : R) : R :=
  b + chargeBits b

private def gammaBits {R : Type*} [Semiring R] (b : R) : R :=
  let mu := sumBits b (b + rBits b * 2)
  mu + mu

private def energyBits {R : Type*} [Semiring R] (b : R) : R :=
  let kernel := chargeBits b + chargeBits b + (tBits b + tBits b + 1) * 2
  sumBits b (b * 2 + sumBits b (sumBits b kernel))

private def thetaBits {R : Type*} [Semiring R] (b : R) : R :=
  energyBits b + (gammaBits b + 1 + sumBits b (b * 2)) + 1 + (gammaBits b + 2) + 1

private def deltaBits {R : Type*} [Semiring R] (b : R) : R :=
  gammaBits b + 3

private theorem signBounds {m : ℕ} (w : Fin m → ℕ) (b : ℕ)
    (hb : 4 * (inputLength w + 1) ≤ b) :
    (∀ p, FractionBound (tBits b) (t w p)) ∧
      (∀ p, FractionBound (uBits b) (u w p)) ∧
      FractionBound (thetaBits b) (theta w) ∧ FractionBound (deltaBits b) (delta w) := by
  have hm := clusterCount_le_length w
  have hk : k m + 3 ≤ b := by unfold k; omega
  have hj : Fintype.card (J m) ≤ b := by simpa using (show k m + 1 ≤ b by omega)
  have hw (i : Fin m) : FractionBound b (w i : ℝ) :=
    FractionBound.natural ((Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by decide) ((weightSize_le_length w i).trans (by omega))))
  have hW : FractionBound (sumBits b b) (total w : ℝ) := by
    simpa only [total, Nat.cast_sum] using
      FractionBound.finiteSum (fun i => (w i : ℝ))
        (by simpa using (show m ≤ b by omega)) hw
  have hpow : FractionBound b ((2 : ℝ) ^ (k m + 3)) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Nat.cast_pow]
    exact FractionBound.natural (Nat.pow_le_pow_right (by decide) hk)
  have hfactorial : FractionBound (b * b) ((k m).factorial : ℝ) := by
    apply FractionBound.natural
    rw [pow_mul]
    have hk' : k m ≤ b := by omega
    have hkb : k m ≤ 2 ^ b := hk'.trans (Nat.lt_two_pow_self (n := b)).le
    exact (Nat.factorial_le_pow _).trans
      ((Nat.pow_le_pow_left hkb _).trans (Nat.pow_le_pow_right (by positivity) hk'))
  have hh : FractionBound (hBits b) (h w) := by
    simpa only [h, hBits, zero_add] using
      FractionBound.one.div ((hpow.mul hW).mul hfactorial)
  have hd (j : ℕ) : FractionBound b (d (k m) j) := by
    have hchoose : FractionBound b (((k m).choose j : ℕ) : ℝ) :=
      FractionBound.natural ((Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by decide) (show k m ≤ b by omega)))
    simpa only [d, zero_mul, zero_add] using
      (FractionBound.one.neg.pow j).mul hchoose
  have hr (j : J m) : FractionBound (rBits b) (r w j) := by
    have hval : FractionBound b (j.val : ℝ) :=
      FractionBound.smallNatural (j.isLt.le.trans (by omega))
    simpa only [r, rBits, zero_add] using FractionBound.one.add (hval.mul hh)
  have hc (i : Fin m) : FractionBound (cBits b) (c w i) := by
    have hi := i.isLt
    exact (hh.pow (4 * (i.val + 1))).inv.mono (Nat.mul_le_mul_left _ (by omega))
  have ht (p : Point m) : FractionBound (tBits b) (t w p) :=
    (hc p.1).mul (hr p.2)
  have hP (p : Point m) : FractionBound (chargeBits b) (P w p) := by
    simpa only [P, chargeBits, zero_add] using
      (hd p.2.val).mul (((hc p.1).pow 2).add (FractionBound.one.div (hr p.2)))
  have hu (p : Point m) : FractionBound (uBits b) (u w p) :=
    (hw p.1).mul (hP p).abs
  have hmu (n : ℕ) (hn : n ≤ 2) : FractionBound (sumBits b (b + rBits b * 2)) (mu w n) := by
    apply FractionBound.finiteSum _ hj
    intro j
    exact (hd j.val).div (((hr j).pow n).mono (Nat.mul_le_mul_left _ hn))
  have hgamma : FractionBound (gammaBits b) (gamma w) :=
    (hmu 1 (by decide)).mul (hmu 2 (by decide))
  have hE0 : FractionBound (energyBits b) (E0 w) := by
    apply FractionBound.finiteSum _ (show Fintype.card (Fin m) ≤ b by simpa using hm.trans (by omega))
    intro i
    apply ((hw i).pow 2).mul
    apply FractionBound.finiteSum _ hj
    intro j
    apply FractionBound.finiteSum _ hj
    intro l
    have hterm := ((hP (i,j)).mul (hP (i,l))).div (((ht (i,j)).sub (ht (i,l))).pow 2)
    simpa only [Nat.add_zero] using
      hterm.ite (p := j < l) FractionBound.zero
  have hSq : FractionBound (sumBits b (b * 2)) (sumSq w) :=
    FractionBound.finiteSum _ (by simpa using (show m ≤ b by omega))
      (fun i => (hw i).pow 2)
  have htwo : FractionBound 1 (2 : ℝ) := FractionBound.natural (n := 2) (by decide)
  have hfour : FractionBound 2 (4 : ℝ) := FractionBound.natural (n := 4) (by decide)
  have height : FractionBound 3 (8 : ℝ) := FractionBound.natural (n := 8) (by decide)
  exact ⟨ht, hu, (hE0.sub ((hgamma.div htwo).mul hSq)).add (hgamma.div hfour),
    hgamma.div height⟩

private def signOutputBits {R : Type*} [Semiring R] (b : R) : R :=
  tBits b + uBits b + thetaBits b + deltaBits b

/-- Lemma B.1. A fixed polynomial in the input length bounds the bit budgets
of every point coordinate, point weight, threshold and gap parameter. -/
theorem sign_data_polynomial_bits :
    ∃ p : Polynomial ℕ, ∀ {m : ℕ} (w : Fin m → ℕ),
      let bits := p.eval (inputLength w)
      (∀ i, Bounded bits (t w i)) ∧ (∀ i, Bounded bits (u w i)) ∧
        Bounded bits (theta w) ∧ Bounded bits (delta w) := by
  refine ⟨signOutputBits (4 * (Polynomial.X + 1)), ?_⟩
  intro m w
  dsimp only
  have heval : (signOutputBits (4 * (Polynomial.X + 1))).eval (inputLength w) =
      signOutputBits (4 * (inputLength w + 1)) := by
    simp [signOutputBits, tBits, uBits, thetaBits, deltaBits, cBits, rBits, hBits,
      chargeBits, energyBits, gammaBits, sumBits]
  rw [heval]
  generalize hb : 4 * (inputLength w + 1) = b
  obtain ⟨ht, hu, hθ, hδ⟩ := signBounds w b hb.le
  refine ⟨fun i => ((ht i).mono ?_).reduced, fun i => ((hu i).mono ?_).reduced,
    (hθ.mono ?_).reduced, (hδ.mono ?_).reduced⟩ <;>
    unfold signOutputBits <;> omega

private def pointCountBits {R : Type*} [Semiring R] (b : R) : R :=
  b * b

private def distanceBits {R : Type*} [Semiring R] (b : R) : R :=
  tBits b + tBits b + 1

private def dataBoundBits {R : Type*} [Semiring R] (b : R) : R :=
  let n := pointCountBits b
  4 + (2 + n) + 1 + sumBits n (tBits b) + 1 + sumBits n (uBits b) + 1 +
    sumBits n (sumBits n (distanceBits b)) + 1

private def scaleBits {R : Type*} [Semiring R] (b : R) : R :=
  dataBoundBits b * 30 + (deltaBits b + 1)

private def HBits {R : Type*} [Semiring R] (b : R) : R :=
  scaleBits b + tBits b + (1 + uBits b) + 1

private def KBits {R : Type*} [Semiring R] (b : R) : R :=
  scaleBits b + tBits b + 1 + 1

private def aBits {R : Type*} [Semiring R] (b : R) : R :=
  1 + (2 + scaleBits b * 2 + sumBits (pointCountBits b) (uBits b + distanceBits b * 2)) + 1

-- The two diagonal traces have at most 3N terms each. The last summation
-- has two point indices and uses a zero term when the pair is out of order.
private def offsetBits {R : Type*} [Semiring R] (b : R) : R :=
  let n := pointCountBits b
  let trD2 := sumBits (n * 3) (tBits b * 2)
  let trDBA := sumBits (n * 3) (tBits b + (1 + (uBits b + 1) + 1))
  let pair := 2 + (uBits b * 2 + uBits b * 2 + 1) +
    (4 + 1 + uBits b + uBits b) + 1 + distanceBits b * 2
  scaleBits b * 2 + trD2 + (scaleBits b + trDBA) + 1 +
    (scaleBits b * 2 + sumBits n (sumBits n pair)) + 1

private def tauBits {R : Type*} [Semiring R] (b : R) : R :=
  offsetBits b + (thetaBits b + (1 + scaleBits b * 2)) + 1

set_option maxHeartbeats 900000 in
private theorem matrixBounds {m : ℕ} (w : Fin m → ℕ) (b : ℕ)
    (hb : 4 * (inputLength w + 1) ≤ b) :
    let t := Reindex.flatT w
    let u := Reindex.flatU w
    let T := Instance.T w
    (∀ i j, FractionBound (HBits b) (Spectrum.H t u T i j)) ∧
      (∀ i j, FractionBound (KBits b) (Spectrum.K t T i j)) ∧
      (∀ i, FractionBound (aBits b) (Spectrum.a t u T i)) ∧
      (∀ i, FractionBound (uBits b) (Spectrum.b u i)) ∧
      FractionBound (tauBits b) (Instance.tau w) := by
  intro t u T
  let n := Reindex.flatN m
  let N := pointCountBits b
  have hm := clusterCount_le_length w
  have hn : n ≤ N := by
    unfold n N Reindex.flatN pointCountBits k
    exact Nat.mul_le_mul (by omega) (by omega)
  have hfin : Fintype.card (Fin n) ≤ N := by simpa using hn
  have hmat : Fintype.card (Fin n × Fin 3) ≤ N * 3 := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Nat.mul_le_mul_right 3 hn
  obtain ⟨ht₀, hu₀, hθ, hδ⟩ := signBounds w b hb
  have ht (i : Fin n) : FractionBound (tBits b) (t i) := ht₀ _
  have hu (i : Fin n) : FractionBound (uBits b) (u i) := hu₀ _
  have hd (i j : Fin n) : FractionBound (distanceBits b) (t i - t j) := (ht i).sub (ht j)
  have hnum (i : Fin 3) : FractionBound 1 (i.val : ℝ) :=
    FractionBound.natural (show i.val ≤ 2 ^ 1 by have hi := i.isLt; omega)
  have htwo : FractionBound 1 (2 : ℝ) := FractionBound.natural (n := 2) (by decide)
  have hthree : FractionBound 2 (3 : ℝ) := FractionBound.natural (n := 3) (by decide)
  have hfour : FractionBound 2 (4 : ℝ) := FractionBound.natural (n := 4) (by decide)
  have hnine : FractionBound 4 (9 : ℝ) := FractionBound.natural (n := 9) (by decide)
  have hsixteen : FractionBound 4 (16 : ℝ) := FractionBound.natural (n := 16) (by decide)
  have hL : FractionBound (dataBoundBits b) (Instance.L w) := by
    have hN := FractionBound.smallNatural hn
    have hts := FractionBound.finiteSum (fun i => |t i|) hfin (fun i => (ht i).abs)
    have hus := FractionBound.finiteSum (fun i => |u i|) hfin (fun i => (hu i).abs)
    have hds := FractionBound.finiteSum (fun i => ∑ j, |t i - t j|⁻¹) hfin
      (fun i => FractionBound.finiteSum _ hfin (fun j => (hd i j).abs.inv))
    exact ((((hsixteen.add (hthree.mul hN)).add hts).add hus).add hds).ceil
  have hT : FractionBound (scaleBits b) T := by
    have h1δ : FractionBound (deltaBits b + 1) (1 + (delta w)⁻¹) := by
      simpa only [zero_add] using FractionBound.one.add hδ.inv
    exact ((hL.pow 30).mul h1δ).ceil
  have hC : FractionBound (offsetBits b) (Instance.C w) := by
    change FractionBound (offsetBits b) (MatrixBridge.offset u t T)
    unfold MatrixBridge.offset
    simp only [Matrix.diagonal_pow, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Pi.pow_apply]
    have htr₁ := FractionBound.finiteSum (fun i : Fin n × Fin 3 => t i.1 ^ 2) hmat
      (fun i => (ht i.1).pow 2)
    have htr₂ := FractionBound.finiteSum
      (fun i : Fin n × Fin 3 => t i.1 * ((i.2.val : ℝ) - u i.1 * i.2.val)) hmat
      (fun i => (ht i.1).mul ((hnum i.2).sub ((hu i.1).mul (hnum i.2))))
    have hpair (i j : Fin n) :=
      (((hfour.mul (((hu i).pow 2).add ((hu j).pow 2))).add
        (((hnine.div htwo).mul (hu i)).mul (hu j))).div ((hd i j).pow 2)).ite
        (p := i < j) FractionBound.zero
    have hpair' := FractionBound.finiteSum (fun i : Fin n => ∑ j : Fin n,
      if i < j then (4 * (u i ^ 2 + u j ^ 2) + (9 / 2) * u i * u j) /
        (t i - t j) ^ 2 else 0) hfin
      (fun i => FractionBound.finiteSum _ hfin (hpair i))
    simpa only [offsetBits, Nat.add_zero, Nat.zero_add] using
      ((((hT.pow 2).neg.mul htr₁).add (hT.mul htr₂)).sub
        ((FractionBound.one.div (hT.pow 2)).mul hpair'))
  refine ⟨?_, ?_, ?_, ?_, hC.add (hθ.div (htwo.mul (hT.pow 2)))⟩
  · intro i j
    by_cases heq : i = j
    · subst j
      rw [Spectrum.H, Matrix.diagonal_apply_eq]
      exact (hT.mul (ht i.1)).add ((hnum i.2).mul (hu i.1))
    · rw [Spectrum.H, Matrix.diagonal_apply_ne _ heq]
      exact FractionBound.zero.mono (Nat.zero_le _)
  · intro i j
    by_cases heq : i = j
    · subst j
      rw [Spectrum.K, Matrix.diagonal_apply_eq]
      exact (hT.mul (ht i.1)).neg.add (hnum i.2)
    · rw [Spectrum.K, Matrix.diagonal_apply_ne _ heq]
      exact FractionBound.zero.mono (Nat.zero_le _)
  · intro i
    have hterm := (FractionBound.sum (Finset.univ.erase i.1)
      (fun j => u j / (t i.1 - t j) ^ 2) (fun j _ => (hu j).div ((hd i.1 j).pow 2))).mono
      (Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simpa using hfin)))
    simpa only [Spectrum.a, Nat.add_zero] using
      ((htwo.add ((hthree.div (hT.pow 2)).mul hterm)).ite
        (p := i.2 = 0) FractionBound.zero)
  · intro i
    simpa only [Spectrum.b, Nat.add_zero] using
      (hu i.1).ite (p := i.2 = 0) FractionBound.zero

private def matrixOutputBits {R : Type*} [Semiring R] (b : R) : R :=
  HBits b + KBits b + aBits b + uBits b + tauBits b

/-- Lemma B.2. A fixed polynomial in the input length bounds the bit budgets
of every matrix entry, vector entry and the decision threshold. -/
theorem matrix_data_polynomial_bits :
    ∃ p : Polynomial ℕ, ∀ {m : ℕ} (w : Fin m → ℕ),
      let bits := p.eval (inputLength w)
      let t := Reindex.flatT w
      let u := Reindex.flatU w
      let T := Instance.T w
      (∀ i j, Bounded bits (Spectrum.H t u T i j)) ∧
        (∀ i j, Bounded bits (Spectrum.K t T i j)) ∧
        (∀ i, Bounded bits (Spectrum.a t u T i)) ∧
        (∀ i, Bounded bits (Spectrum.b u i)) ∧ Bounded bits (Instance.tau w) := by
  refine ⟨matrixOutputBits (4 * (Polynomial.X + 1)), ?_⟩
  intro m w
  dsimp only
  have heval : (matrixOutputBits (4 * (Polynomial.X + 1))).eval (inputLength w) =
      matrixOutputBits (4 * (inputLength w + 1)) := by
    simp [matrixOutputBits, HBits, KBits, aBits, tauBits, offsetBits, pointCountBits,
      scaleBits, dataBoundBits, distanceBits, tBits, uBits, thetaBits, deltaBits, cBits,
      rBits, hBits, chargeBits, energyBits, gammaBits, sumBits]
  rw [heval]
  generalize hb : 4 * (inputLength w + 1) = b
  obtain ⟨hH, hK, ha, hb', hτ⟩ := matrixBounds w b hb.le
  refine ⟨fun i j => ((hH i j).mono ?_).reduced, fun i j => ((hK i j).mono ?_).reduced,
    fun i => ((ha i).mono ?_).reduced, fun i => ((hb' i).mono ?_).reduced,
    (hτ.mono ?_).reduced⟩ <;> unfold matrixOutputBits <;> omega

#print axioms sign_data_polynomial_bits
#print axioms matrix_data_polynomial_bits

end
end RankOne.BitLength
