import Mathlib

namespace RankOne.Composition

/-- §5，式 (5.1)。取原文指定的向上取整，再把整数嵌入实数作估计。 -/
noncomputable def scale (L δ : ℝ) : ℝ := (⌈L ^ 30 * (1 + δ⁻¹)⌉ : ℤ)

/-- §5，式 (5.1)。给定常数项和符号能量阈值，得到矩阵问题的阈值。 -/
noncomputable def threshold (C θ T : ℝ) : ℝ := C + θ / (2 * T ^ 2)

/-- §5，合成前的尺度估计。原文的取整保证 T≥L²⁰，并使桥接误差至多占间隙的一半。 -/
theorem scale_bounds {L δ : ℝ} (hL : 16 ≤ L) (hδ : 0 < δ) :
    L ^ 20 ≤ scale L δ ∧ 0 < scale L δ ∧
      L ^ 23 / scale L δ ^ 3 ≤ δ / (4 * scale L δ ^ 2) := by
  let T := scale L δ
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hceil : L ^ 30 * (1 + δ⁻¹) ≤ T := Int.le_ceil _
  have h30 : L ^ 30 ≤ T := by
    calc
      _ = L ^ 30 * 1 := (mul_one _).symm
      _ ≤ L ^ 30 * (1 + δ⁻¹) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (inv_nonneg.mpr hδ.le))
        (pow_nonneg hL0.le _)
      _ ≤ T := hceil
  have h20 : L ^ 20 ≤ L ^ 30 := pow_le_pow_right₀ hL1 (by decide)
  have hT : 0 < T := (pow_pos hL0 30).trans_le h30
  have h7 : (4 : ℝ) ≤ L ^ 7 := by
    calc
      (4 : ℝ) ≤ 16 ^ 7 := by norm_num
      _ ≤ L ^ 7 := pow_le_pow_left₀ (by norm_num) hL 7
  have hm : 4 * L ^ 23 ≤ L ^ 30 := by
    calc
      _ ≤ L ^ 7 * L ^ 23 := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = _ := by ring
  have hscale : L ^ 30 / δ ≤ T := by
    calc
      _ = L ^ 30 * δ⁻¹ := div_eq_mul_inv _ _
      _ ≤ L ^ 30 * (1 + δ⁻¹) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ T := hceil
  have hsep : 4 * L ^ 23 ≤ δ * T := by
    simpa [mul_comm] using hm.trans ((div_le_iff₀ hδ).mp hscale)
  refine ⟨h20.trans h30, hT, ?_⟩
  change L ^ 23 / T ^ 3 ≤ δ / (4 * T ^ 2)
  apply (div_le_div_iff₀ (pow_pos hT 3) (by positivity : 0 < 4 * T ^ 2)).mpr
  calc
    _ = (4 * L ^ 23) * T ^ 2 := by ring
    _ ≤ (δ * T) * T ^ 2 := mul_le_mul_of_nonneg_right hsep (sq_nonneg T)
    _ = _ := by ring

/-- §5，合成的两个定量方向。是例与否例的最优值各距阈值至少 δ/(4T²)。 -/
theorem gap_margins (P : Prop) (L δ θ E C F : ℝ) (hL : 16 ≤ L) (hδ : 0 < δ)
    (yes : P → E ≤ θ - δ) (no : ¬P → θ + δ ≤ E)
    (h5 : |F - C - E / (2 * scale L δ ^ 2)| ≤ L ^ 23 / scale L δ ^ 3) :
    (P → F ≤ threshold C θ (scale L δ) - δ / (4 * scale L δ ^ 2)) ∧
    (¬P → threshold C θ (scale L δ) + δ / (4 * scale L δ ^ 2) ≤ F) := by
  let T := scale L δ
  obtain ⟨_, hT, herr⟩ := scale_bounds hL hδ
  change |F - C - E / (2 * T ^ 2)| ≤ L ^ 23 / T ^ 3 at h5
  change L ^ 23 / T ^ 3 ≤ δ / (4 * T ^ 2) at herr
  obtain ⟨hlo, hhi⟩ := abs_le.mp (h5.trans herr)
  have hd : 0 ≤ 2 * T ^ 2 := by positivity
  have hid : δ / (2 * T ^ 2) = 2 * (δ / (4 * T ^ 2)) := by
    field_simp [ne_of_gt hT] <;> ring
  constructor
  · intro h
    have he := div_le_div_of_nonneg_right (yes h) hd
    rw [sub_div] at he
    change F ≤ C + θ / (2 * T ^ 2) - δ / (4 * T ^ 2)
    linarith only [hhi, he, hid]
  · intro h
    have he := div_le_div_of_nonneg_right (no h) hd
    rw [add_div] at he
    change C + θ / (2 * T ^ 2) + δ / (4 * T ^ 2) ≤ F
    linarith only [hlo, he, hid]

/-- §5，命题 3.5 和命题 4.3 的合成。在两项明确的前提下，划分与矩阵阈值判定等价。 -/
theorem partition_iff_threshold (P : Prop) (L δ θ E C F : ℝ)
    (hL : 16 ≤ L) (hδ : 0 < δ)
    (gap : (P → E ≤ θ - δ) ∧ (¬P → θ + δ ≤ E))
    (h5 : |F - C - E / (2 * scale L δ ^ 2)| ≤ L ^ 23 / scale L δ ^ 3) :
    P ↔ F ≤ threshold C θ (scale L δ) := by
  obtain ⟨yes, no⟩ := gap_margins P L δ θ E C F hL hδ gap.1 gap.2 h5
  have hT := (scale_bounds hL hδ).2.1
  have hpos : 0 < δ / (4 * scale L δ ^ 2) := by positivity
  constructor
  · intro hp
    linarith only [yes hp, hpos]
  · intro hf
    by_contra hn
    linarith only [no hn, hf, hpos]

#print axioms scale_bounds
#print axioms gap_margins
#print axioms partition_iff_threshold

end RankOne.Composition
