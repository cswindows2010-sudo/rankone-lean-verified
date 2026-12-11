import Mathlib

/-! §4.5 命题 4.3。使用原稿的无序点对求和，按坐标舍入到立方体的顶点。 -/

namespace RankOne.Bridge

open Finset
open scoped BigOperators

variable {n : ℕ}

/-- §2，式 (2.1)。每个无序点对只取一次，用相同的二次式评价实向量与符号向量。 -/
noncomputable def energy (J : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then J i j * x i * x j else 0

/-- §4.5，命题 4.3。将第 i 项设为 z。 -/
private def setAt (x : Fin n → ℝ) (i : Fin n) (z : ℝ) (j : Fin n) : ℝ :=
  if j = i then z else x j

/-- §4.5，命题 4.3。固定其余坐标时，能量等于两个端点能量的仿射组合。 -/
private theorem endpointAverage (J : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    energy J x = (1 - x i) / 2 * energy J (setAt x i (-1)) +
      (1 + x i) / 2 * energy J (setAt x i 1) := by
  classical
  unfold energy
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases hjk : j < k
  · have hne : j ≠ k := ne_of_lt hjk
    by_cases hj : j = i
    · subst j
      simp [hjk, setAt, Ne.symm hne]
      <;> ring
    · by_cases hk : k = i
      · subst k
        simp [hjk, setAt, hj]
        <;> ring
      · simp [hjk, setAt, hk, hj]
        <;> ring
  · simp [hjk]

/-- §4.5，命题 4.3。区间内任一坐标移到某个端点后，能量可以不增。 -/
private theorem chooseEndpoint (J : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (i : Fin n) (hi : |x i| ≤ 1) :
    ∃ a : ℝ, (a = -1 ∨ a = 1) ∧ energy J (setAt x i a) ≤ energy J x := by
  by_cases h : energy J (setAt x i (-1)) ≤ energy J x
  · exact ⟨-1, Or.inl rfl, h⟩
  · refine ⟨1, Or.inr rfl, ?_⟩
    by_contra! hpos
    have hneg := lt_of_not_ge h
    have hsmall := lt_min hneg hpos
    let m := min (energy J (setAt x i (-1))) (energy J (setAt x i 1))
    have hleft : 0 ≤ (1 - x i) / 2 := by linarith [(abs_le.mp hi).2]
    have hright : 0 ≤ (1 + x i) / 2 := by linarith [(abs_le.mp hi).1]
    have hmix := add_le_add
      (mul_le_mul_of_nonneg_left
        (min_le_left (energy J (setAt x i (-1))) (energy J (setAt x i 1))) hleft)
      (mul_le_mul_of_nonneg_left
        (min_le_right (energy J (setAt x i (-1))) (energy J (setAt x i 1))) hright)
    change (1 - x i) / 2 * m + (1 + x i) / 2 * m ≤ _ at hmix
    rw [← endpointAverage] at hmix
    change energy J x < m at hsmall
    nlinarith

/-- §4.5，命题 4.3。对一组指定坐标逐一舍入，同时保留先前舍入的坐标。 -/
private theorem roundSet (J : Fin n → Fin n → ℝ) (s : Finset (Fin n)) :
    ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ 1) →
      ∃ y : Fin n → ℝ, (∀ i ∈ s, y i = -1 ∨ y i = 1) ∧
        (∀ i ∉ s, y i = x i) ∧ energy J y ≤ energy J x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x _
    exact ⟨x, by simp, by simp, le_rfl⟩
  | @insert i s his ih =>
    intro x hx
    obtain ⟨a, ha, hE⟩ := chooseEndpoint J x i (hx i)
    have hy : ∀ j, |setAt x i a j| ≤ 1 := by
      intro j
      by_cases h : j = i
      · rcases ha with ha | ha <;> simp [setAt, h, ha]
      · simpa [setAt, h] using hx j
    obtain ⟨y, hs, hrest, hEy⟩ := ih (setAt x i a) hy
    refine ⟨y, ?_, ?_, hEy.trans hE⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        rw [hrest i his]
        simpa [setAt] using ha
      · exact hs j hj
    · intro j hj
      have hji : j ≠ i := fun e => hj (Finset.mem_insert.mpr (Or.inl e))
      have hjs : j ∉ s := fun e => hj (Finset.mem_insert.mpr (Or.inr e))
      simpa [setAt, hji] using hrest j hjs

/-- §4.5，命题 4.3。立方体内每个点的能量均不低于某个符号顶点的能量。 -/
theorem roundCube (J : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ∃ s : Fin n → ℝ, (∀ i, s i = -1 ∨ s i = 1) ∧ energy J s ≤ energy J x := by
  obtain ⟨s, hs, _, hE⟩ := roundSet J Finset.univ x hx
  exact ⟨s, fun i => hs i (Finset.mem_univ _), hE⟩

/-- §4.5，命题 4.3。将一个坐标投到闭区间 [-1, 1]。 -/
noncomputable def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

/-- §4.5，命题 4.3。投影坐标的绝对值至多为一。 -/
theorem clipBound (x : ℝ) : |clip x| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- §4.5，命题 4.3。对偏离区间的单个坐标配方得到 49 L⁸/T⁴。 -/
theorem completeSquare (L T z : ℝ) (hT : 0 < T) :
    -(49 * L ^ 8 / T ^ 4) ≤ z ^ 2 / 16 - (7 * L ^ 4 / (2 * T ^ 2)) * z := by
  have h := sq_nonneg (z / 4 - 7 * L ^ 4 / T ^ 2)
  have heq : z ^ 2 / 16 - 7 * L ^ 4 / (2 * T ^ 2) * z + 49 * L ^ 8 / T ^ 4 =
      (z / 4 - 7 * L ^ 4 / T ^ 2) ^ 2 := by
    field_simp [ne_of_gt hT]
    <;> ring
  linarith

/-- §4.1，式 (4.1) 前。用点的位置和电量构造两点间的系数。 -/
noncomputable def coupling (u t : Fin n → ℝ) (i j : Fin n) : ℝ :=
  u i * u j / (t i - t j) ^ 2

/-- §4.5，命题 4.3。投影前后一个乘积的差由两个坐标各自的偏差控制。 -/
private theorem productLoss (x x' y y' : ℝ) (hx : |x| ≤ 7) (hy' : |y'| ≤ 1) :
    y * y' - x * x' ≤ 7 * (|x - y| + |x' - y'|) := by
  calc
    _ = y' * (y - x) + x * (y' - x') := by ring
    _ ≤ |y' * (y - x)| + |x * (y' - x')| := add_le_add (le_abs_self _) (le_abs_self _)
    _ = |y'| * |x - y| + |x| * |x' - y'| := by rw [abs_mul, abs_mul, abs_sub_comm y x, abs_sub_comm y' x']
    _ ≤ 1 * |x - y| + 7 * |x' - y'| := by gcongr
    _ ≤ _ := by linarith [abs_nonneg (x-y)]

/-- §4.5，命题 4.3。投影至立方体时，能量的增量至多为 7 L⁴ ∑uᵢζᵢ。 -/
theorem clipEnergy (u t x : Fin n → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hn : 2 * (n : ℝ) ≤ L) (hu : ∀ i, 0 ≤ u i) (huL : ∀ i, u i ≤ L)
    (hsep : ∀ i j, i < j → |t i - t j|⁻¹ ≤ L) (hx : ∀ i, |x i| ≤ 7) :
    energy (coupling u t) (fun i => clip (x i)) - energy (coupling u t) x ≤
      7 * L ^ 4 * ∑ i, u i * |x i - clip (x i)| := by
  classical
  let z := fun i => |x i - clip (x i)|
  let J := coupling u t
  have hz (i : Fin n) : 0 ≤ z i := abs_nonneg _
  have hS : 0 ≤ ∑ i, u i * z i := Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (hz i)
  change energy J _ - energy J _ ≤ 7 * L ^ 4 * ∑ i, u i * z i
  calc
    _ ≤ ∑ i, ∑ j, (7 * L ^ 3 * (u i * z i) + 7 * L ^ 3 * (u j * z j)) := by
      simp only [energy, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hp (k : Fin n) : 0 ≤ 7 * L ^ 3 * (u k * z k) := by
        exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hL _)) (mul_nonneg (hu k) (hz k))
      by_cases h : i < j
      · simp only [if_pos h]
        let d := |t i - t j|⁻¹
        have hd : 0 ≤ d := inv_nonneg.mpr (abs_nonneg _)
        have hdL : d ≤ L := hsep i j h
        have hJ : J i j = u i * u j * d ^ 2 := by
          simp [J, coupling, d, inv_pow, sq_abs, div_eq_mul_inv]
        have hJ0 : 0 ≤ J i j := by rw [hJ]; exact mul_nonneg (mul_nonneg (hu i) (hu j)) (sq_nonneg _)
        have bound (k l : Fin n) : u k * u l * d ^ 2 ≤ u k * L ^ 3 := by
          calc
            _ ≤ u k * L * L ^ 2 := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left (huL _) (hu _)
              · exact pow_le_pow_left₀ hd hdL 2
              · exact sq_nonneg _
              · exact mul_nonneg (hu _) hL
            _ = _ := by ring
        have hi : J i j ≤ u i * L ^ 3 := hJ.trans_le (bound i j)
        have hj : J i j ≤ u j * L ^ 3 := by rw [hJ, mul_comm (u i) (u j)]; exact bound j i
        have hprod := productLoss (x i) (x j) (clip (x i)) (clip (x j)) (hx i) (clipBound _)
        change _ ≤ 7 * (z i + z j) at hprod
        have hboth := mul_le_mul_of_nonneg_left hprod hJ0
        have hfirst := mul_le_mul_of_nonneg_right hi (hz i)
        have hsecond := mul_le_mul_of_nonneg_right hj (hz j)
        nlinarith
      · simp only [if_neg h, sub_self]
        exact add_nonneg (hp i) (hp j)
    _ = (2 * (n : ℝ)) * (7 * L ^ 3) * ∑ i, u i * z i := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    _ ≤ L * (7 * L ^ 3) * ∑ i, u i * z i := by
      apply mul_le_mul_of_nonneg_right _ hS
      exact mul_le_mul_of_nonneg_right hn (mul_nonneg (by norm_num) (pow_nonneg hL _))
    _ = _ := by ring

/-- §4，式 (4.12)。每个块的罚项，加上块间耦合能量除以 2T²。 -/
noncomputable def blockObjective {B : Type*} (u t : Fin n → ℝ) (T : ℝ) (v φ : B → ℝ)
    (Q : Fin n → B) : ℝ :=
  (∑ i, u i * φ (Q i)) + energy (coupling u t) (fun i => v (Q i)) / (2 * T ^ 2)

/-- §2，式 (2.1)。所有符号配置的真实能量值构成的集合。 -/
def signValues (J : Fin n → Fin n → ℝ) : Set ℝ :=
  {e | ∃ s : Fin n → ℝ, (∀ i, s i = -1 ∨ s i = 1) ∧ energy J s = e}

/-- §4.5，命题 4.3。原文总电量界 ∑uᵢ ≤ L²。 -/
private theorem totalCharge (u : Fin n → ℝ) (L : ℝ) (hL : 0 ≤ L) (hn : (n:ℝ) ≤ L)
    (huL : ∀ i, u i ≤ L) : ∑ i, u i ≤ L ^ 2 := by
  calc
    _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum fun i _ => huL i
    _ = (n : ℝ) * L := by simp [nsmul_eq_mul]
    _ ≤ L * L := mul_le_mul_of_nonneg_right hn hL
    _ = _ := by ring

/-- §4.5，命题 4.3，式 (4.14)。由单块引理和数据大小界证明块目标最小值的双侧界。 -/
theorem blockMinimumBounds {B : Type*} (u t : Fin n → ℝ) (v φ : B → ℝ)
    (L T E : ℝ) (hL : 16 ≤ L) (hn : 3 * (n : ℝ) ≤ L) (hT : 0 < T)
    (hu : ∀ i, 0 ≤ u i) (huL : ∀ i, u i ≤ L)
    (hsep : ∀ i j, i < j → |t i - t j|⁻¹ ≤ L)
    (hv : ∀ q, |v q| ≤ 7) (hφ : ∀ q, |v q - clip (v q)| ^ 2 / 16 ≤ φ q)
    (hminus : ∃ q, v q = -1 ∧ φ q = 0) (hplus : ∃ q, v q = 1 ∧ φ q = 0)
    (hE : IsLeast (signValues (coupling u t)) E) :
    E / (2 * T ^ 2) - 49 * L ^ 10 / T ^ 4 ≤ sInf (Set.range (blockObjective u t T v φ)) ∧
      sInf (Set.range (blockObjective u t T v φ)) ≤ E / (2 * T ^ 2) := by
  classical
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hL0 : 0 ≤ L := by linarith
  have hden : 0 ≤ 2 * T ^ 2 := by positivity
  have lower (Q : Fin n → B) : E / (2 * T ^ 2) - 49 * L ^ 10 / T ^ 4 ≤
      blockObjective u t T v φ Q := by
    let x := fun i => v (Q i)
    let z := fun i => |x i - clip (x i)|
    let J := coupling u t
    let S := ∑ i, u i * z i
    have hclip := clipEnergy u t x L hL0 (by linarith) hu huL hsep (fun i => hv (Q i))
    change energy J (fun i => clip (x i)) - energy J x ≤ 7 * L ^ 4 * S at hclip
    obtain ⟨s, hs, hround⟩ := roundCube J (fun i => clip (x i)) (fun i => clipBound _)
    have hmin : E ≤ energy J s := hE.2 (show energy J s ∈ signValues J from ⟨s, hs, rfl⟩)
    have hcomp : E / (2 * T ^ 2) ≤ energy J x / (2 * T ^ 2) + (7 * L ^ 4 / (2 * T ^ 2)) * S := by
      calc
        _ ≤ (energy J x + 7 * L ^ 4 * S) / (2 * T ^ 2) :=
          div_le_div_of_nonneg_right (by linarith) hden
        _ = _ := by ring
    have hpen : (7 * L ^ 4 / (2 * T ^ 2)) * S - (49 * L ^ 8 / T ^ 4) * (∑ i, u i) ≤
        ∑ i, u i * φ (Q i) := by
      dsimp only [S]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i _
      have hq := completeSquare L T (z i) hT
      have htemplate : z i ^ 2 / 16 ≤ φ (Q i) := hφ (Q i)
      have hsingle : (7 * L ^ 4 / (2 * T ^ 2)) * z i - 49 * L ^ 8 / T ^ 4 ≤ φ (Q i) := by linarith
      calc
        _ = u i * ((7 * L ^ 4 / (2 * T ^ 2)) * z i - 49 * L ^ 8 / T ^ 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (hu i)
    have herr : (49 * L ^ 8 / T ^ 4) * (∑ i, u i) ≤ 49 * L ^ 10 / T ^ 4 := by
      calc
        _ ≤ (49 * L ^ 8 / T ^ 4) * L ^ 2 :=
          mul_le_mul_of_nonneg_left (totalCharge u L hL0 (by linarith) huL) (by positivity)
        _ = _ := by ring
    change _ ≤ (∑ i, u i * φ (Q i)) + energy J x / (2 * T ^ 2)
    linarith
  constructor
  · obtain ⟨qm, _⟩ := hminus
    have hne : (Set.range (blockObjective u t T v φ)).Nonempty :=
      ⟨blockObjective u t T v φ (fun _ => qm), ⟨fun _ => qm, rfl⟩⟩
    apply le_csInf hne
    rintro _ ⟨Q, rfl⟩
    exact lower Q
  · obtain ⟨s, hs, hsval⟩ := hE.1
    obtain ⟨qm, hvm, hφm⟩ := hminus
    obtain ⟨qp, hvp, hφp⟩ := hplus
    let Q := fun i => if s i = -1 then qm else qp
    have hvalue : (fun i => v (Q i)) = s := by
      funext i
      rcases hs i with hi | hi
      · simp [Q, hi, hvm]
      · norm_num [Q, hi, hvp]
    have hzero (i : Fin n) : φ (Q i) = 0 := by
      dsimp only [Q]
      split_ifs <;> assumption
    have hbelow : BddBelow (Set.range (blockObjective u t T v φ)) :=
      ⟨E / (2 * T ^ 2) - 49 * L ^ 10 / T ^ 4, by rintro _ ⟨q, rfl⟩; exact lower q⟩
    calc
      _ ≤ blockObjective u t T v φ Q := csInf_le hbelow ⟨Q, rfl⟩
      _ = _ := by simp [blockObjective, hzero, hvalue, hsval]

/-- §4.5，命题 4.3。将附录误差 L²⁰/T³ 与离开立方体的误差 49 L¹⁰/T⁴ 合并。 -/
theorem combineErrors (L T : ℝ) (hL : 16 ≤ L) (hT : L ^ 20 ≤ T) :
    L ^ 20 / T ^ 3 + 49 * L ^ 10 / T ^ 4 ≤ L ^ 23 / T ^ 3 := by
  have hL1 : 1 ≤ L := by linarith
  have hT1 : 1 ≤ T := (one_le_pow₀ hL1).trans hT
  have hTpos : 0 < T := by linarith
  have hforty : (49 : ℝ) ≤ L ^ 10 := by
    calc
      (49 : ℝ) ≤ 16 ^ 10 := by norm_num
      _ ≤ L ^ 10 := pow_le_pow_left₀ (by norm_num) hL 10
  have htwo : (2 : ℝ) ≤ L ^ 3 := by
    calc
      (2 : ℝ) ≤ 16 ^ 3 := by norm_num
      _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hmid : 49 * L ^ 10 ≤ L ^ 20 := by
    calc
      _ ≤ L ^ 10 * L ^ 10 := mul_le_mul_of_nonneg_right hforty (by positivity)
      _ = _ := by ring
  have hend : 2 * L ^ 20 ≤ L ^ 23 := by
    calc
      _ ≤ L ^ 3 * L ^ 20 := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = _ := by ring
  have hdiv : 49 * L ^ 10 / T ≤ L ^ 20 := by
    apply (div_le_iff₀ hTpos).mpr
    exact hmid.trans (by simpa using mul_le_mul_of_nonneg_left hT1 (show 0 ≤ L ^ 20 by positivity))
  calc
    _ = (L ^ 20 + 49 * L ^ 10 / T) / T ^ 3 := by field_simp [ne_of_gt hTpos] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- §4.5，命题 4.3。以命题 4.2 和式 (4.14) 为输入，得到原文精确的 L²³/T³ 界。 -/
theorem proposition5 (L T E p f C : ℝ) (hL : 16 ≤ L) (hT : L ^ 20 ≤ T)
    (prop4 : |f - C - p| ≤ L ^ 20 / T ^ 3)
    (hblock : E / (2 * T ^ 2) - 49 * L ^ 10 / T ^ 4 ≤ p ∧ p ≤ E / (2 * T ^ 2)) :
    |f - C - E / (2 * T ^ 2)| ≤ L ^ 23 / T ^ 3 := by
  have herr := combineErrors L T hL hT
  have hrest : 0 ≤ 49 * L ^ 10 / T ^ 4 := by positivity
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp prop4).1, (abs_le.mp prop4).2, hblock.1, hblock.2]

#print axioms roundCube
#print axioms clipEnergy
#print axioms completeSquare
#print axioms blockMinimumBounds
#print axioms combineErrors
#print axioms proposition5

end RankOne.Bridge
