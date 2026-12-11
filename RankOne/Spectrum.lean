import Mathlib

/-! §4.1、§5. 坐标 `(i,s)` 表示第 `i` 个点的第 `s` 个块内坐标，`s=0,1,2`。 -/

namespace RankOne.Spectrum

noncomputable section

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hDiag (t u : ι → ℝ) (T : ℝ) (p : ι × Fin 3) : ℝ :=
  T * t p.1 + (p.2.val : ℝ) * u p.1

def kDiag (t : ι → ℝ) (T : ℝ) (p : ι × Fin 3) : ℝ :=
  -(T * t p.1) + (p.2.val : ℝ)

def H (t u : ι → ℝ) (T : ℝ) : Matrix (ι × Fin 3) (ι × Fin 3) ℝ :=
  diagonal (hDiag t u T)

def K (t : ι → ℝ) (T : ℝ) : Matrix (ι × Fin 3) (ι × Fin 3) ℝ :=
  diagonal (kDiag t T)

def a (t u : ι → ℝ) (T : ℝ) (p : ι × Fin 3) : ℝ :=
  if p.2 = 0 then
    2 + 3 / T ^ 2 * ∑ j ∈ Finset.univ.erase p.1, u j / (t p.1 - t j) ^ 2
  else 0

def b (u : ι → ℝ) (p : ι × Fin 3) : ℝ :=
  if p.2 = 0 then u p.1 else 0

/-- §4，定理 1.1 的实例条件。§4.1 和式 (5.1) 所给的 L 与 T 界使不同块的中心距离严格大于 4L。 -/
theorem center_separation {L T : ℝ} (hL : 16 ≤ L) (hT : L ^ 20 ≤ T)
    (t : ι → ℝ) (ht : Function.Injective t)
    (hgap : ∀ i j, i ≠ j → |t i - t j|⁻¹ ≤ L) (i j : ι) (hij : i ≠ j) :
    4 * L < |T * t i - T * t j| := by
  have hLp : 0 < L := by linarith
  have hTp : 0 < T := lt_of_lt_of_le (pow_pos hLp _) hT
  have hd : 0 < |t i - t j| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hij (ht h)))
  have hinv : 1 / |t i - t j| ≤ L := by simpa [one_div] using hgap i j hij
  have hprod : 1 ≤ L * |t i - t j| := (div_le_iff₀ hd).mp hinv
  have hlt : 4 * L ^ 2 < L ^ 3 := by
    have hp := mul_pos (sq_pos_of_pos hLp) (show 0 < L - 4 by linarith)
    nlinarith only [hp]
  have hpow : L ^ 3 ≤ L ^ 20 :=
    pow_le_pow_right₀ (show 1 ≤ L by linarith) (by norm_num)
  calc
    4 * L = (4 * L) * 1 := by ring
    _ ≤ (4 * L) * (L * |t i - t j|) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (4 * L ^ 2) * |t i - t j| := by ring
    _ < T * |t i - t j| := mul_lt_mul_of_pos_right (hlt.trans_le (hpow.trans hT)) hd
    _ = |T * t i - T * t j| := by rw [← mul_sub, abs_mul, abs_of_pos hTp]

/-- §5，定理 1.1 的实例条件。相距超过 4L 的中心配上正步长后，所有三元组中的值互不相同。 -/
theorem separated_blocks {L : ℝ} (hL : 0 ≤ L) (z d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (hbound : ∀ i, d i ≤ L)
    (hsep : ∀ i j, i ≠ j → 4 * L < |z i - z j|) :
    Function.Injective (fun p : ι × Fin 3 => z p.1 + (p.2.val : ℝ) * d p.1) := by
  rintro ⟨i,s⟩ ⟨j,r⟩ h
  change z i + (s.val : ℝ) * d i = z j + (r.val : ℝ) * d j at h
  by_cases hij : i = j
  · subst j
    have heq : ((s.val : ℝ) - r.val) * d i = 0 := by nlinarith only [h]
    have heq' : (s.val : ℝ) = r.val :=
      sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (hd i).ne')
    have hnat : s.val = r.val := by exact_mod_cast heq'
    exact congrArg (fun x : Fin 3 => (i, x)) (Fin.ext hnat)
  · exfalso
    have offset (i : ι) (s : Fin 3) :
        0 ≤ (s.val : ℝ) * d i ∧ (s.val : ℝ) * d i ≤ 2 * L := by
      have hs : (s.val : ℝ) ≤ 2 := by
        exact_mod_cast (show s.val ≤ 2 by omega)
      exact ⟨mul_nonneg (Nat.cast_nonneg _) (hd i).le,
        (mul_le_mul_of_nonneg_right hs (hd i).le).trans
          (mul_le_mul_of_nonneg_left (hbound i) (by norm_num))⟩
    obtain ⟨hs₀, hs₂⟩ := offset i s
    obtain ⟨hr₀, hr₂⟩ := offset j r
    have hz : |z i - z j| ≤ 4 * L := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge hz) (hsep i j hij)

/-- §5，定理 1.1 的实例条件。H 与 K 的各自全部对角元均两两不同。 -/
theorem distinct_diagonals {L T : ℝ} (hL : 16 ≤ L) (hT : L ^ 20 ≤ T)
    (t u : ι → ℝ) (ht : Function.Injective t) (hu : ∀ i, 0 < u i)
    (hub : ∀ i, u i ≤ L) (hgap : ∀ i j, i ≠ j → |t i - t j|⁻¹ ≤ L) :
    Function.Injective (fun p => H t u T p p) ∧
    Function.Injective (fun p => K t T p p) := by
  have hsep := center_separation hL hT t ht hgap
  constructor
  · simpa [H, hDiag] using
      separated_blocks (show 0 ≤ L by linarith) (fun i => T * t i) u hu hub hsep
  · have hneg (i j : ι) (hij : i ≠ j) : 4 * L < |-(T * t i) - -(T * t j)| := by
      rw [show -(T * t i) - -(T * t j) = -(T * t i - T * t j) by ring, abs_neg]
      exact hsep i j hij
    simpa [K, kDiag] using
      separated_blocks (show 0 ≤ L by linarith) (fun i => -(T * t i)) (fun _ => 1)
        (by intro i; norm_num) (by intro i; linarith) hneg

/-- §5，定理 1.1 的实例条件。外积中有一个非零元素，所取的一阶子矩阵与上界共同给出秩一。 -/
theorem outer_rank_one {κ : Type*} [Fintype κ] (v w : κ → ℝ) (i j : κ)
    (hv : v i ≠ 0) (hw : w j ≠ 0) : (Matrix.vecMulVec v w).rank = 1 := by
  classical
  let M := Matrix.vecMulVec v w
  let R : Matrix (Fin 1) κ ℝ := fun _ k => if k = i then 1 else 0
  let C : Matrix κ (Fin 1) ℝ := fun k _ => if k = j then 1 else 0
  have hdet : (R * M * C).det ≠ 0 := by
    simpa [Matrix.det_fin_one, Matrix.mul_apply, Matrix.vecMulVec, M, R, C, ite_mul,
      mul_ite] using mul_ne_zero hv hw
  have hminor : (R * M * C).rank = 1 := by
    have hunit : IsUnit (R * M * C) :=
      (R * M * C).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
    simpa using Matrix.rank_of_isUnit _ hunit
  have hle := (Matrix.rank_mul_le_left (R * M) C).trans (Matrix.rank_mul_le_right R M)
  rw [hminor] at hle
  exact le_antisymm (Matrix.rank_vecMulVec_le v w) hle

/-- §5，定理 1.1 的实例条件。原文构造的 a、b 都有正的首分量，因此 abᵀ 的秩恰为一。 -/
theorem constructed_rank_one [Nonempty ι] (t u : ι → ℝ) (T : ℝ) (hu : ∀ i, 0 < u i) :
    (Matrix.vecMulVec (a t u T) (b u)).rank = 1 := by
  classical
  let i : ι := Classical.choice ‹Nonempty ι›
  have hs : 0 ≤ ∑ j ∈ Finset.univ.erase i, u j / (t i - t j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => div_nonneg (hu j).le (sq_nonneg _))
  have ha : 0 < a t u T (i,0) := by
    simp only [a, if_pos rfl]
    exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (div_nonneg (by norm_num)
      (sq_nonneg _)) hs)
  have hb : 0 < b u (i,0) := by simpa [b] using hu i
  exact outer_rank_one _ _ (i,0) (i,0) ha.ne' hb.ne'

#print axioms center_separation
#print axioms separated_blocks
#print axioms distinct_diagonals
#print axioms outer_rank_one
#print axioms constructed_rank_one

end

end RankOne.Spectrum
