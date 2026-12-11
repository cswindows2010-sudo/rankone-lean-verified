import RankOne.Bridge
import RankOne.Spectrum
import RankOne.Template
import RankOne.Forms

/-! §4.5 命题 4.3 的矩阵实例。给定命题 4.2 的精确界后，将 §4.3 的三阶正交矩阵模板
代入立方体舍入定理。连续问题的最优值用下确界表示。 -/

namespace RankOne.MatrixBridge

open scoped BigOperators Matrix
open RankOne.Bridge

variable {n : ℕ}

abbrev O3 := {q : RankOne.Template.M3 // RankOne.Template.Orthogonal q}

/-- §2，所有离散符号能量的有限集；布尔值 true 对应正号。 -/
noncomputable def signSet (J : Fin n → Fin n → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun b : Fin n → Bool => energy J (fun i => if b i then 1 else -1))

/-- §2，任意维数的符号能量有限集均非空。 -/
private theorem signSet_nonempty (J : Fin n → Fin n → ℝ) : (signSet J).Nonempty := by
  classical
  let b : Fin n → Bool := fun _ => true
  exact ⟨_, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩

/-- §2，式 (2.1) 中符号能量的最小值。 -/
noncomputable def signOpt (J : Fin n → Fin n → ℝ) : ℝ :=
  (signSet J).min' (signSet_nonempty J)

/-- §2，布尔编码的能量集恰好是全体 ±1 向量的能量集。 -/
private theorem mem_signSet (J : Fin n → Fin n → ℝ) (e : ℝ) :
    e ∈ signSet J ↔ e ∈ signValues J := by
  classical
  constructor
  · intro h
    rcases Finset.mem_image.mp (show e ∈ Finset.univ.image
      (fun b : Fin n → Bool => energy J (fun i => if b i then 1 else -1)) from h) with ⟨b, _, rfl⟩
    refine ⟨_, ?_, rfl⟩
    intro i
    cases hb : b i <;> simp [hb]
  · rintro ⟨s, hsign, rfl⟩
    let b := fun i => decide (s i = 1)
    have hb : (fun i => if b i then (1 : ℝ) else -1) = s := by
      funext i
      rcases hsign i with hi | hi <;> norm_num [b, hi]
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, congrArg (energy J) hb⟩

/-- §2，有限集最小值满足原文 E* 的定义。 -/
theorem signOpt_least (J : Fin n → Fin n → ℝ) : IsLeast (signValues J) (signOpt J) := by
  constructor
  · exact (mem_signSet J _).mp (Finset.min'_mem _ _)
  · intro e he
    exact Finset.min'_le _ e ((mem_signSet J e).mpr he)

/-- §4，式 (4.12)。块对角正交问题的最优值，每个块是真正的三阶正交矩阵。 -/
noncomputable def blockOpt (u t : Fin n → ℝ) (T : ℝ) : ℝ :=
  sInf (Set.range (blockObjective u t T (fun q : O3 => Template.v q.1) (fun q => Template.phi q.1)))

/-- §4.1，式 (4.1)。原问题在全部正交矩阵上的最优值。 -/
noncomputable def matrixOpt (u t : Fin n → ℝ) (T : ℝ) : ℝ :=
  sInf (Set.range (fun Y : {M : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℝ // M.transpose * M = 1} =>
    Forms.formOne (Spectrum.H t u T) (Spectrum.K t T) (Spectrum.a t u T) (Spectrum.b u) Y.1))

/-- §4，式 (4.13)。C_T 使用原式的 D、A、B、迹和无序点对求和。 -/
noncomputable def offset (u t : Fin n → ℝ) (T : ℝ) : ℝ :=
  let D := Matrix.diagonal (fun p : Fin n × Fin 3 => t p.1)
  let A := Matrix.diagonal (fun p : Fin n × Fin 3 => u p.1 * (p.2.val : ℝ))
  let B := Matrix.diagonal (fun p : Fin n × Fin 3 => (p.2.val : ℝ))
  show ℝ from -(T ^ 2) * (D ^ 2).trace + T * (D * (B - A)).trace -
    (1 / T ^ 2) * ∑ i, ∑ j, if i < j then
      (4 * (u i ^ 2 + u j ^ 2) + (9/2) * u i * u j) / (t i - t j) ^ 2 else 0

/-- §4.5，命题 4.3。对原文矩阵和全体符号配置，只以命题 4.2 的逼近界作为先前命题输入。 -/
theorem matrixProposition5 (u t : Fin n → ℝ) (L T : ℝ)
    (hL : 16 ≤ L) (hn : 3 * (n : ℝ) ≤ L) (hT : L ^ 20 ≤ T)
    (hu : ∀ i, 0 < u i) (huL : ∀ i, u i ≤ L)
    (hsep : ∀ i j, i ≠ j → |t i - t j|⁻¹ ≤ L)
    (prop4 : |matrixOpt u t T - offset u t T - blockOpt u t T| ≤ L ^ 20 / T ^ 3) :
    |matrixOpt u t T - offset u t T - signOpt (coupling u t) / (2 * T ^ 2)| ≤ L ^ 23 / T ^ 3 := by
  obtain ⟨hoM, hoP, hfM, hfP, hvM, hvP⟩ := Template.template_endpoints
  apply proposition5 L T _ _ _ _ hL hT prop4
  have hLpos : 0 < L := by linarith
  apply blockMinimumBounds u t (fun q : O3 => Template.v q.1) (fun q => Template.phi q.1)
      L T _ hL hn ((pow_pos hLpos _).trans_le hT) (fun i => (hu i).le) huL
      (fun i j hij => hsep i j (ne_of_lt hij)) (fun q => Template.abs_v_le q.1 q.2)
  · intro q
    simpa only [Template.dist_eq_abs_sub_clamp, clip] using Template.template_distance_bound q.1 q.2
  · exact ⟨⟨Template.Qminus, hoM⟩, hvM, hfM⟩
  · exact ⟨⟨Template.Qplus, hoP⟩, hvP, hfP⟩
  · exact signOpt_least _

#print axioms signOpt_least
#print axioms matrixProposition5

end RankOne.MatrixBridge
