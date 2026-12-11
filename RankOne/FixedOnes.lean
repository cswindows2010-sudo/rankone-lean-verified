import RankOne.Padding

/-! Section 6.3. Rational reflection and the objective on orthogonal matrices
fixing the all-ones vector. -/

namespace RankOne.FixedOnes

open Matrix
open scoped Matrix MatrixOrder

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Section 6.3, Step 3. The rational Householder matrix in the paper. -/
def rationalReflection (j : ℕ) (i₀ : ι) : Matrix ι ι ℚ :=
  let y := Pi.single i₀ (1 : ℚ) - ((1 : ℚ) / j) • (1 : ι → ℚ)
  1 - ((j : ℚ) / ((j : ℚ) - 1)) • Matrix.vecMulVec y y

/-- Section 6.3, Step 3. At square dimension the rational reflection is symmetric,
is its own inverse, and sends the first coordinate vector to the normalized ones vector. -/
theorem rationalReflection_spec (j : ℕ) (i₀ : ι) (hj : 2 ≤ j)
    (hcard : Fintype.card ι = j ^ 2) :
    let Ω := rationalReflection j i₀
    Ωᵀ = Ω ∧ Ω * Ω = 1 ∧
      Ω *ᵥ Pi.single i₀ (1 : ℚ) = ((1 : ℚ) / j) • (1 : ι → ℚ) := by
  let k : ℚ := j
  let q : ι → ℚ := Pi.single i₀ 1
  let e : ι → ℚ := 1
  let y := q - (1 / k) • e
  let P := Matrix.vecMulVec y y
  let c := k / (k - 1)
  let Ω : Matrix ι ι ℚ := 1 - c • P
  change Ωᵀ = Ω ∧ Ω * Ω = 1 ∧ Ω *ᵥ q = (1/k) • e
  have hk : k ≠ 0 := by
    dsimp [k]
    exact_mod_cast (show j ≠ 0 by omega)
  have hkm : k - 1 ≠ 0 := by
    have h : (2 : ℚ) ≤ k := by dsimp [k]; exact_mod_cast hj
    linarith
  have hee : e ⬝ᵥ e = k ^ 2 := by
    simpa [e, k, hcard] using (one_dotProduct_one (n := ι) (α := ℚ))
  have hyq : y ⬝ᵥ q = (k - 1) / k := by
    simp only [y, q, dotProduct_single_one, Pi.sub_apply, Pi.single_eq_same,
      Pi.smul_apply, e, Pi.one_apply, smul_eq_mul, mul_one]
    field_simp [hk] <;> ring
  have hyy : y ⬝ᵥ y = 2 * (k - 1) / k := by
    have hqq : q ⬝ᵥ q = 1 := by simp only [q, dotProduct_single_one, Pi.single_eq_same]
    have heq : e ⬝ᵥ q = 1 := by simp only [e, q, dotProduct_single_one, Pi.one_apply]
    have hqe : q ⬝ᵥ e = 1 := (dotProduct_comm _ _).trans heq
    simp only [y, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hqq, heq, hqe, hee]
    field_simp [hk] <;> ring
  have hc : c * ((k - 1) / k) = 1 := by dsimp [c]; field_simp [hk, hkm] <;> ring
  have hc' : c * (y ⬝ᵥ y) = 2 := by
    rw [hyy]
    linarith [show c * (2 * (k - 1) / k) = 2 * (c * ((k - 1) / k)) by ring]
  have hp : P * P = (y ⬝ᵥ y) • P := by
    simp only [P, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  have hcp : (c • P) * (c • P) = (2 : ℚ) • (c • P) := by
    rw [smul_mul_assoc, mul_smul_comm, hp]
    simp only [smul_smul]
    rw [hc', mul_comm c 2]
  refine ⟨by simp [Ω, P, Matrix.transpose_vecMulVec], ?_, ?_⟩
  · simp only [Ω, sub_mul, mul_sub, one_mul, mul_one, hcp]
    have htwo : (2 : ℚ) • (c • P) = c • P + c • P := by
      rw [show (2 : ℚ) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [htwo]
    abel
  · have hPq : P *ᵥ q = (y ⬝ᵥ q) • y := by
      dsimp only [P]
      rw [Matrix.vecMulVec_mulVec, IsCentralScalar.op_smul_eq_smul]
    dsimp only [Ω]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hPq,
      smul_smul, hyq, hc, one_smul]
    dsimp only [y]
    abel

/-- Section 6.3, Step 3. Conjugation by the reflection preserves the trace objective. -/
theorem conjugated_trace (Ω A B X : Forms.Mat ι) (hs : Ωᵀ = Ω) (hΩ : Ω * Ω = 1) :
    ((Ω * A * Ω) * (Ω * X * Ω) * (Ω * B * Ω) * (Ω * X * Ω)ᵀ).trace =
      (A * X * B * Xᵀ).trace := by
  have cancel (M : Forms.Mat ι) : Ω * (Ω * M) = M := by rw [← mul_assoc, hΩ, one_mul]
  have hprod :
      (Ω * A * Ω) * (Ω * X * Ω) * (Ω * B * Ω) * (Ω * X * Ω)ᵀ =
        Ω * (A * X * B * Xᵀ) * Ω := by
    simp only [Matrix.transpose_mul, hs, mul_assoc, cancel]
  rw [hprod, Matrix.trace_mul_comm _ Ω, cancel]

/-- Section 6.3, Step 3. The fixed-entry and fixed-ones formulations have the same
minimum under the change of coordinates, for the bordered data. -/
theorem reflected_minimum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Ω A B : Forms.Mat (Unit ⊕ κ)) (j : ℝ) (hj : j ≠ 0)
    (hs : Ωᵀ = Ω) (hΩ : Ω * Ω = 1)
    (hmap : (1 : Unit ⊕ κ → ℝ) = j • (Ω *ᵥ Forms.q)) :
    sInf {r : ℝ | ∃ X : Forms.Mat (Unit ⊕ κ), Xᵀ * X = 1 ∧
      X *ᵥ (1 : Unit ⊕ κ → ℝ) = 1 ∧
      ((Ω * A * Ω) * X * (Ω * B * Ω) * Xᵀ).trace = r} =
    sInf {r : ℝ | ∃ X : Forms.Mat (Unit ⊕ κ), Xᵀ * X = 1 ∧
      X (.inl ()) (.inl ()) = 1 ∧ (A * X * B * Xᵀ).trace = r} := by
  let C (X : Forms.Mat (Unit ⊕ κ)) := Ω * X * Ω
  have cancel (X : Forms.Mat (Unit ⊕ κ)) : Ω * (Ω * X) = X := by
    rw [← mul_assoc, hΩ, one_mul]
  have invol (X) : C (C X) = X := by
    simp only [C, mul_assoc, cancel, hΩ, mul_one]
  have orth (X : Forms.Mat (Unit ⊕ κ)) (hX : Xᵀ * X = 1) : (C X)ᵀ * C X = 1 := by
    simp only [C, Matrix.transpose_mul, hs, mul_assoc, cancel]
    rw [← mul_assoc Xᵀ X, hX, one_mul, hΩ]
  have Ωcancel (v : Unit ⊕ κ → ℝ) : Ω *ᵥ (Ω *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hΩ, Matrix.one_mulVec]
  have fix (X : Forms.Mat (Unit ⊕ κ)) :
      C X *ᵥ (1 : Unit ⊕ κ → ℝ) = 1 ↔ X *ᵥ Forms.q = Forms.q := by
    have he : C X *ᵥ (1 : Unit ⊕ κ → ℝ) = j • (Ω *ᵥ (X *ᵥ Forms.q)) := by
      rw [hmap]
      simp only [C, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, Ωcancel]
    constructor
    · intro hh
      rw [he, hmap] at hh
      have hh' : Ω *ᵥ (X *ᵥ Forms.q) = Ω *ᵥ Forms.q := by
        funext i
        exact mul_left_cancel₀ hj (congrFun hh i)
      simpa only [Ωcancel] using congrArg (fun v => Ω *ᵥ v) hh'
    · intro hh
      rw [he, hh, ← hmap]
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨X, hX, hx, hr⟩
    have hCX := orth X hX
    refine ⟨C X, hCX, (Forms.entry_one_iff_fixed _ hCX).mpr ?_, ?_⟩
    · exact (fix (C X)).mp (by rwa [invol])
    · have ht := conjugated_trace Ω A B (C X) hs hΩ
      change ((Ω * A * Ω) * C (C X) * (Ω * B * Ω) * (C (C X))ᵀ).trace = _ at ht
      rw [invol] at ht
      exact ht.symm.trans hr
  · rintro ⟨X, hX, hx, hr⟩
    exact ⟨C X, orth X hX, (fix X).mpr ((Forms.entry_one_iff_fixed _ hX).mp hx),
      (conjugated_trace Ω A B X hs hΩ).trans hr⟩

/-- Section 6.3, Step 3. The real coordinate change is the entrywise cast of
the explicit rational reflection. -/
theorem realReflection_spec {κ : Type*} [Fintype κ] [DecidableEq κ]
    (j : ℕ) (hj : 2 ≤ j) (hcard : Fintype.card (Unit ⊕ κ) = j ^ 2) :
    let Ω := (rationalReflection j (Sum.inl () : Unit ⊕ κ)).map (algebraMap ℚ ℝ)
    Ωᵀ = Ω ∧ Ω * Ω = 1 ∧
      (1 : Unit ⊕ κ → ℝ) = (j : ℝ) • (Ω *ᵥ Forms.q) := by
  let A := rationalReflection j (Sum.inl () : Unit ⊕ κ)
  let f := algebraMap ℚ ℝ
  obtain ⟨hs, hu, hq⟩ := rationalReflection_spec j (Sum.inl () : Unit ⊕ κ) hj hcard
  change Aᵀ = A at hs
  change A * A = 1 at hu
  have hs' : (A.map f)ᵀ = A.map f := by
    ext i l
    exact congrArg f (congrFun (congrFun hs i) l)
  have hu' : A.map f * A.map f = 1 := by
    rw [← Matrix.map_mul, hu, Matrix.map_one _ (map_zero f) (map_one f)]
  have hq' : (f ∘ Pi.single (Sum.inl () : Unit ⊕ κ) (1 : ℚ)) = Forms.q := by
    funext i
    cases i with
    | inl x => cases x; simp [Forms.q, f]
    | inr x => simp [Forms.q, f]
  refine ⟨hs', hu', ?_⟩
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  funext i
  have h := congrArg f (congrFun hq i)
  change f ((A *ᵥ Pi.single (Sum.inl ()) (1 : ℚ)) i) =
    f ((((1 : ℚ) / j) • (1 : Unit ⊕ κ → ℚ)) i) at h
  rw [RingHom.map_mulVec, hq'] at h
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, map_div₀, map_one,
    map_natCast] at h
  change (1 : ℝ) = (j : ℝ) * ((A.map f *ᵥ Forms.q) i)
  rw [h]
  field_simp [hj']

/-- Corollary 1.3, Section 6.3. After padding to order j² - 1, bordering,
and applying the rational reflection, the fixed-ones minimum equals the
original minimum plus the padding constant. -/
theorem fixed_ones_minimum {π : Type*} [Fintype π] [DecidableEq π]
    (H K : Forms.Mat ι) (a b : ι → ℝ) (h k : ℝ)
    (hH : (h • 1 - H).PosSemidef) (hK : (K - k • 1).PosSemidef)
    (j : ℕ) (hj : 2 ≤ j) (hcard : Fintype.card (Unit ⊕ (ι ⊕ π)) = j ^ 2) :
    let A' := Forms.augmented (Padding.padded (π := π) H h) (Padding.extended a)
    let B' := Forms.augmented (Padding.padded (π := π) K k) (Padding.extended b)
    let Ω := (rationalReflection j (Sum.inl () : Unit ⊕ (ι ⊕ π))).map (algebraMap ℚ ℝ)
    let A := Ω * A' * Ω
    let B := Ω * B' * Ω
    sInf {r : ℝ | ∃ X : Forms.Mat (Unit ⊕ (ι ⊕ π)), Xᵀ * X = 1 ∧
      X *ᵥ (1 : Unit ⊕ (ι ⊕ π) → ℝ) = 1 ∧ (A * X * B * Xᵀ).trace = r} =
      Padding.traceMin H K a b + (Fintype.card π : ℝ) * h * k := by
  dsimp only
  let Ω := (rationalReflection j (Sum.inl () : Unit ⊕ (ι ⊕ π))).map (algebraMap ℚ ℝ)
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  obtain ⟨hs, hi, hm⟩ := realReflection_spec j hj hcard
  rw [reflected_minimum Ω _ _ j hj' hs hi hm]
  exact (Forms.fixed_entry_minimum (Padding.padded (π := π) H h) (Padding.padded K k)
    (Padding.extended a) (Padding.extended b)).trans
      (Padding.padding_minimum H K a b h k hH hK)

/-- Note 6.2. Adding constant matrices changes the objective by the stated constant
on the orthogonal matrices fixing the ones vector. -/
theorem nonnegative_shift_identity (A B X : Forms.Mat ι) (s t : ℝ)
    (hX : Xᵀ * X = 1) (hfix : X *ᵥ (1 : ι → ℝ) = 1) :
    let e : ι → ℝ := 1
    let J := Matrix.vecMulVec e e
    ((A + s • J) * X * (B + t • J) * Xᵀ).trace =
      (A * X * B * Xᵀ).trace + t * (e ⬝ᵥ (A *ᵥ e)) +
        s * (e ⬝ᵥ (B *ᵥ e)) + s * t * (Fintype.card ι : ℝ) ^ 2 := by
  let e : ι → ℝ := 1
  let J := Matrix.vecMulVec e e
  change ((A + s • J) * X * (B + t • J) * Xᵀ).trace =
    (A * X * B * Xᵀ).trace + t * (e ⬝ᵥ (A *ᵥ e)) +
      s * (e ⬝ᵥ (B *ᵥ e)) + s * t * (Fintype.card ι : ℝ) ^ 2
  change X *ᵥ e = e at hfix
  have htfix : Xᵀ *ᵥ e = e := by
    calc
      Xᵀ *ᵥ e = Xᵀ *ᵥ (X *ᵥ e) := by rw [hfix]
      _ = e := by rw [Matrix.mulVec_mulVec, hX, Matrix.one_mulVec]
  have hleft : X * J = J := by
    simp only [J, Matrix.mul_vecMulVec, hfix]
  have hright : J * Xᵀ = J := by
    simp only [J, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, hfix]
  have hJA (M : Forms.Mat ι) : (M * J).trace = e ⬝ᵥ (M *ᵥ e) := by
    dsimp only [J]
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  have hJB : (J * X * B * Xᵀ).trace = e ⬝ᵥ (B *ᵥ e) := by
    have hXtJ : Xᵀ * J = J := by simp only [J, Matrix.mul_vecMulVec, htfix]
    have hJX : J * X = J := by
      dsimp only [J]
      rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, htfix]
    calc
      _ = (Xᵀ * (J * X * B)).trace := Matrix.trace_mul_comm _ _
      _ = ((Xᵀ * J * X) * B).trace := by simp only [mul_assoc]
      _ = (B * J).trace := by rw [hXtJ, hJX, Matrix.trace_mul_comm]
      _ = _ := hJA B
  have hJJ : (J * J).trace = (Fintype.card ι : ℝ) ^ 2 := by
    dsimp only [J]
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul,
      smul_eq_mul, show e ⬝ᵥ e = (Fintype.card ι : ℝ) from one_dotProduct_one]
    ring
  have hsplit : (A + s • J) * X * (B + t • J) * Xᵀ =
      A * X * B * Xᵀ + t • (A * J) + s • (J * X * B * Xᵀ) + (s * t) • (J * J) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc,
      hleft, hright, smul_add, smul_smul, mul_comm t s]
    abel
  rw [hsplit]
  simp only [Matrix.trace_add, Matrix.trace_smul, hJA A, hJB, hJJ, smul_eq_mul]

#print axioms rationalReflection_spec
#print axioms conjugated_trace
#print axioms reflected_minimum
#print axioms realReflection_spec
#print axioms fixed_ones_minimum
#print axioms nonnegative_shift_identity

end
end RankOne.FixedOnes
