import RankOne.Forms
import RankOne.Polar
import RankOne.PolarDeficit

/-! Section 6.2. Padding with scalar diagonal blocks at opposite spectral extremes. -/

namespace RankOne.Padding

open Matrix
open scoped Matrix MatrixOrder BigOperators
noncomputable section

variable {ι π : Type*} [Fintype ι] [DecidableEq ι] [Fintype π] [DecidableEq π]

def padded (A : Forms.Mat ι) (c : ℝ) : Forms.Mat (ι ⊕ π) :=
  Matrix.fromBlocks A 0 0 (c • (1 : Forms.Mat π))

def extended (a : ι → ℝ) : ι ⊕ π → ℝ := Sum.elim a 0

def traceMin (H K : Forms.Mat ι) (a b : ι → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ Y : Forms.Mat ι, Yᵀ * Y = 1 ∧ Forms.formOne H K a b Y = r}

/-- Section 6.2. The top-left block of an orthogonal matrix is a contraction. -/
theorem corner_contraction (Y : Forms.Mat (ι ⊕ π)) (hY : Yᵀ * Y = 1) :
    let Z := Y.toBlocks₁₁
    (1 - Z * Zᵀ).PosSemidef := by
  let Z := Y.toBlocks₁₁
  let R := Y.toBlocks₁₂
  let S := Y.toBlocks₂₁
  let V := Y.toBlocks₂₂
  have hrep : Y = Matrix.fromBlocks Z R S V := (Matrix.fromBlocks_toBlocks Y).symm
  have hrow : Y * Yᵀ = 1 := mul_eq_one_comm.mp hY
  have hb : Z * Zᵀ + R * Rᵀ = 1 := by
    have h := congrArg Matrix.toBlocks₁₁ hrow
    rw [hrep] at h
    simpa only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
      ← Matrix.fromBlocks_one] using h
  change (1 - Z * Zᵀ).PosSemidef
  rw [← hb, add_sub_cancel_left]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_self_mul_conjTranspose R)

/-- Section 6.2. Real square contractions belong to the convex hull of the orthogonal group. -/
theorem contraction_mem_hull (Z : Forms.Mat ι) (hZ : (1 - Z * Zᵀ).PosSemidef) :
    Z ∈ convexHull ℝ {W : Forms.Mat ι | Wᵀ * W = 1} := by
  let P := CFC.sqrt (Z * Zᵀ)
  obtain ⟨Q, hQ, hZQ, hP⟩ := Polar.left_polar Z
  change Z = P * Q at hZQ
  change P.PosSemidef at hP
  have hP2 : P ^ 2 = Z * Zᵀ := by
    simpa [P, pow_two, Matrix.conjTranspose_eq_transpose_of_trivial] using
      CFC.sqrt_mul_sqrt_self (Z * Zᴴ) (Matrix.posSemidef_self_mul_conjTranspose Z).nonneg
  have hgap : (1 - P ^ 2).PosSemidef := by rwa [hP2]
  have hI : (1 - P).PosSemidef := (PolarDeficit.psd_contraction P hP hgap).1
  let U : Forms.Mat ι := hP.isHermitian.eigenvectorUnitary
  let v := hP.isHermitian.eigenvalues
  have hu : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using unitary.coe_star_mul_self hP.isHermitian.eigenvectorUnitary
  have ht : U * Uᵀ = 1 := mul_eq_one_comm.mp hu
  have hdiag : Uᵀ * P * U = Matrix.diagonal v := by
    simpa [U, v, Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      hP.isHermitian.star_mul_self_mul_eq_diagonal
  have hdi : (1 - Matrix.diagonal v).PosSemidef := by
    have he := hI.conjTranspose_mul_mul_same U
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul, mul_one,
      hu, hdiag] using he
  have hv (i : ι) : v i ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [← Matrix.diagonal_one', Matrix.diagonal_sub] at hdi
    have hi := Matrix.posSemidef_diagonal_iff.mp hdi i
    exact ⟨by linarith [hP.eigenvalues_nonneg i], by simpa using sub_nonneg.mp hi⟩
  let f : (ι → ℝ) →ₗ[ℝ] Forms.Mat ι :=
    { toFun := fun d => U * Matrix.diagonal d * (Uᵀ * Q)
      map_add' := by
        intro a b
        have h : Matrix.diagonal (a + b) = Matrix.diagonal a + Matrix.diagonal b :=
          (Matrix.diagonal_add a b).symm
        rw [h, mul_add, add_mul]
      map_smul' := by intro r a; simp [Matrix.diagonal_smul, mul_smul_comm, smul_mul_assoc] }
  have hfv : f v = Z := by
    change U * Matrix.diagonal v * (Uᵀ * Q) = Z
    rw [← hdiag, hZQ]
    calc
      U * (Uᵀ * P * U) * (Uᵀ * Q) = (U * Uᵀ) * P * (U * Uᵀ) * Q := by noncomm_ring
      _ = _ := by simp [ht]
  let signs : Set (ι → ℝ) := Set.univ.pi (fun _ => ({-1, 1} : Set ℝ))
  have hm : v ∈ convexHull ℝ signs := by
    dsimp only [signs]
    rw [convexHull_pi]
    intro i _
    simpa only [convexHull_pair, segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)] using hv i
  have hi : f '' signs ⊆ {W : Forms.Mat ι | Wᵀ * W = 1} := by
    rintro _ ⟨d, hd, rfl⟩
    have hD : Matrix.diagonal d * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one']
      congr 1
      funext i
      have h := hd i (Set.mem_univ _)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h <;> simp [h]
    change (U * Matrix.diagonal d * (Uᵀ * Q))ᵀ *
      (U * Matrix.diagonal d * (Uᵀ * Q)) = 1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc
      _ = Qᵀ * U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ * Q := by
        noncomm_ring
      _ = 1 := by simp only [hu, mul_one, hD, ← mul_assoc, mul_assoc Qᵀ U Uᵀ, ht, hQ]
  have him : f v ∈ convexHull ℝ (f '' signs) := by
    rw [← LinearMap.image_convexHull]
    exact ⟨v, hm, rfl⟩
  rw [← hfv]
  exact convexHull_mono hi him

/-- Section 6.2. The shifted objective is concave when the shifts straddle the spectra. -/
theorem shifted_concave (H K : Forms.Mat ι) (a b : ι → ℝ)
    (hH : (-H).PosSemidef) (hK : K.PosSemidef) :
    ConcaveOn ℝ Set.univ (Forms.formOne H K a b) := by
  let M := CFC.sqrt (-H)
  let N := CFC.sqrt K
  have hm : M * M = -H := CFC.sqrt_mul_sqrt_self _ hH.nonneg
  have hn : N * N = K := CFC.sqrt_mul_sqrt_self _ hK.nonneg
  have hmt : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg (-H)).posSemidef.isHermitian
  have hnt : Nᵀ = N := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg K).posSemidef.isHermitian
  let F (Z : Forms.Mat ι) := M * Z * N
  have eval (Z : Forms.Mat ι) :
      Forms.formOne H K a b Z = -(∑ i, ∑ j, (F Z i j) ^ 2) + 2 * (a ⬝ᵥ (Z *ᵥ b)) := by
    have hgram : (F Z * (F Z)ᵀ).trace = -(H * Z * K * Zᵀ).trace := by
      simp only [F, Matrix.transpose_mul, hmt, hnt]
      rw [show M * Z * N * (N * (Zᵀ * M)) = M * (Z * (N * N) * Zᵀ * M) by noncomm_ring,
        Matrix.trace_mul_comm M]
      calc
        _ = (Z * (N * N) * Zᵀ * (M * M)).trace := by congr 1; noncomm_ring
        _ = _ := by
          rw [hm, hn, Matrix.trace_mul_comm _ (-H), neg_mul, Matrix.trace_neg]
          simp only [mul_assoc]
    have hsum (W : Forms.Mat ι) : ∑ i, ∑ j, (W i j) ^ 2 = (W * Wᵀ).trace := by
      simp [Matrix.trace, Matrix.mul_apply, pow_two]
    rw [hsum, hgram, neg_neg]
    rfl
  refine ⟨convex_univ, ?_⟩
  intro X _ Y _ s t hs ht hst
  change s * Forms.formOne H K a b X + t * Forms.formOne H K a b Y ≤ _
  simp only [eval]
  have lin : a ⬝ᵥ ((s • X + t • Y) *ᵥ b) =
      s * (a ⬝ᵥ (X *ᵥ b)) + t * (a ⬝ᵥ (Y *ᵥ b)) := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hF : F (s • X + t • Y) = s • F X + t • F Y := by
    simp only [F, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have hsq (x y : ℝ) : (s*x+t*y)^2 ≤ s*x^2+t*y^2 := by
    have hdiff : s*x^2+t*y^2-(s*x+t*y)^2 = s*t*(x-y)^2 := by
      linear_combination -(s*x^2+t*y^2) * (hst)
    nlinarith only [hdiff, mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x-y))]
  have hsum : ∑ i, ∑ j, (F (s • X + t • Y) i j)^2 ≤
      s * (∑ i, ∑ j, (F X i j)^2) + t * (∑ i, ∑ j, (F Y i j)^2) := by
    simp only [hF, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ => hsq _ _)
  rw [lin]
  linarith only [hsum]

/-- Section 6.2, (6.3). Scalar shifts in the two quadratic factors affect the
objective by a constant on the orthogonal group. -/
theorem shift_objective (H K Y : Forms.Mat ι) (a b : ι → ℝ) (h k : ℝ)
    (hY : Yᵀ * Y = 1) :
    Forms.formOne (H + h • 1) (K + k • 1) a b Y =
      Forms.formOne H K a b Y + h * K.trace + k * H.trace + h*k*(Fintype.card ι : ℝ) := by
  have hy : Y * Yᵀ = 1 := mul_eq_one_comm.mp hY
  have htrace : (Y * K * Yᵀ).trace = K.trace := by
    rw [Matrix.trace_mul_comm _ Yᵀ, ← mul_assoc, hY, one_mul]
  have hexp : (H + h • 1) * Y * (K + k • 1) * Yᵀ =
      H*Y*K*Yᵀ + h • (Y*K*Yᵀ) + k • H + (h*k) • (1 : Forms.Mat ι) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
      mul_assoc, hy, smul_add, smul_smul, mul_comm k h]
    abel
  unfold Forms.formOne
  rw [hexp]
  simp only [Matrix.trace_add, Matrix.trace_smul, htrace, Matrix.trace_one, smul_eq_mul]
  ring

/-- Section 6.2, (6.4). Zero-padded factors only see the leading block. -/
theorem zero_pad_objective (H K : Forms.Mat ι) (a b : ι → ℝ)
    (Y : Forms.Mat (ι ⊕ π)) :
    Forms.formOne (padded H 0) (padded K 0) (extended a) (extended b) Y =
      Forms.formOne H K a b Y.toBlocks₁₁ := by
  let Z := Y.toBlocks₁₁
  let R := Y.toBlocks₁₂
  let S := Y.toBlocks₂₁
  let V := Y.toBlocks₂₂
  have hrep : Y = Matrix.fromBlocks Z R S V := (Matrix.fromBlocks_toBlocks Y).symm
  rw [hrep]
  have tr (A : Forms.Mat ι) (B : Matrix ι π ℝ) (C : Matrix π ι ℝ) (D : Forms.Mat π) :
      (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  simp [Forms.formOne, padded, extended, tr, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_mulVec, dotProduct, Matrix.mulVec,
    Fintype.sum_sum_type]

/-- Lemma 6.1. Padding adds p times the product of the two scalar entries.
The spectral bounds are expressed as the equivalent semidefinite inequalities
hI - H ≽ 0 and K - kI ≽ 0. This also covers zero padding. -/
theorem padding_minimum (H K : Forms.Mat ι) (a b : ι → ℝ) (h k : ℝ)
    (hH : (h • 1 - H).PosSemidef) (hK : (K - k • 1).PosSemidef) :
    traceMin (padded (π := π) H h) (padded K k) (extended a) (extended b) =
      traceMin H K a b + (Fintype.card π : ℝ) * h * k := by
  let H₀ := H - h • 1
  let K₀ := K - k • 1
  let g := Forms.formOne H₀ K₀ a b
  let c := h * K₀.trace + k * H₀.trace + h*k*(Fintype.card ι : ℝ)
  let d := (Fintype.card π : ℝ) * h * k
  have hneg : (-H₀).PosSemidef := by simpa only [H₀, neg_sub] using hH
  have conc : ConcaveOn ℝ Set.univ g := shifted_concave H₀ K₀ a b hneg hK
  have sh (Y : Forms.Mat ι) (hY : Yᵀ * Y = 1) :
      Forms.formOne H K a b Y = g Y + c := by
    simpa [H₀, K₀, g, c, add_assoc] using shift_objective H₀ K₀ Y a b h k hY
  have pad_shift (A : Forms.Mat ι) (x : ℝ) :
      padded (π := π) (A - x • 1) 0 + x • 1 = padded A x := by
    ext i l
    rcases i with i | i <;> rcases l with l | l <;> simp [padded, Matrix.one_apply]
  have pad_trace (A : Forms.Mat ι) : (padded (π := π) A 0).trace = A.trace := by
    simp [padded, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  have big (Y : Forms.Mat (ι ⊕ π)) (hY : Yᵀ * Y = 1) :
      Forms.formOne (padded H h) (padded K k) (extended a) (extended b) Y =
        g Y.toBlocks₁₁ + c + d := by
    have ht := shift_objective (padded H₀ 0) (padded K₀ 0) Y (extended a) (extended b) h k hY
    rw [pad_shift H h, pad_shift K k, zero_pad_objective, pad_trace, pad_trace] at ht
    rw [ht]
    simp only [g, c, d, Fintype.card_sum, Nat.cast_add]
    ring
  let v := traceMin H K a b
  have hv : IsLeast {r : ℝ | ∃ Y : Forms.Mat ι, Yᵀ * Y = 1 ∧
      Forms.formOne H K a b Y = r} v := Forms.form_one_attained H K a b
  have hvbig : IsLeast {r : ℝ | ∃ Y : Forms.Mat (ι ⊕ π), Yᵀ * Y = 1 ∧
      Forms.formOne (padded H h) (padded K k) (extended a) (extended b) Y = r}
      (traceMin (padded H h) (padded K k) (extended a) (extended b)) :=
    Forms.form_one_attained _ _ _ _
  apply hvbig.unique
  constructor
  · obtain ⟨Y, hY, hval⟩ := hv.1
    let X : Forms.Mat (ι ⊕ π) := Matrix.fromBlocks Y 0 0 1
    have hX : Xᵀ * X = 1 := by
      simp [X, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hY, Matrix.fromBlocks_one]
    refine ⟨X, hX, ?_⟩
    rw [big X hX]
    change g Y + c + d = _
    rw [← sh Y hY, hval]
  · rintro _ ⟨Y, hY, rfl⟩
    have hz := contraction_mem_hull Y.toBlocks₁₁ (corner_contraction Y hY)
    obtain ⟨Q, hQ, hle⟩ := conc.exists_le_of_mem_convexHull (Set.subset_univ _) hz
    have hvQ : v ≤ Forms.formOne H K a b Q := hv.2 ⟨Q, hQ, rfl⟩
    rw [sh Q hQ] at hvQ
    rw [big Y hY]
    exact add_le_add_right (hvQ.trans (add_le_add_right hle c)) d

#print axioms corner_contraction
#print axioms contraction_mem_hull
#print axioms shifted_concave
#print axioms shift_objective
#print axioms zero_pad_objective
#print axioms padding_minimum

end
end RankOne.Padding
