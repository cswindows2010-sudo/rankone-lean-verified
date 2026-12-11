import RankOne.MatrixBridge

/-! §4，式 (4.12) 与附录 A 第 2 步末中块问题最小值的存在性。 -/
noncomputable section
open scoped BigOperators
namespace RankOne.BlockMinimum
open RankOne.Bridge RankOne.MatrixBridge

/-- §4，式 (4.12)，以三阶正交模板代入的 Ψ_T 块目标。 -/
abbrev phiT {n : ℕ} (u t : Fin n → ℝ) (T : ℝ) :=
  blockObjective u t T (fun q : O3 => Template.v q.1) (fun q => Template.phi q.1)

/-- §4，式 (4.12)。固定归约数据时，块目标是正交块元素的连续函数。 -/
theorem objective_continuous {n : ℕ} (u t : Fin n → ℝ) (T : ℝ) :
    Continuous (phiT u t T) := by
  have he (i : Fin n) (a b : Fin 3) :
      Continuous (fun Q : Fin n → O3 => (Q i).1 a b) := by
    have hQ : Continuous (fun Q : Fin n → O3 => (Q i).1) :=
      continuous_subtype_val.comp (continuous_apply i)
    have ha : Continuous (fun M : Template.M3 => M a) := continuous_apply a
    have hb : Continuous (fun v : Fin 3 → ℝ => v b) := continuous_apply b
    exact hb.comp (ha.comp hQ)
  have hφ (i : Fin n) : Continuous (fun Q : Fin n → O3 => Template.phi (Q i).1) := by
    simp only [Template.phi_entries]
    exact (((((he i 1 1).pow 2).add (continuous_const.mul ((he i 1 2).pow 2))).add
      (continuous_const.mul ((he i 2 1).pow 2))).add
      (continuous_const.mul ((he i 2 2).pow 2))).add (continuous_const.mul (he i 0 0))
  have hv (i : Fin n) : Continuous (fun Q : Fin n → O3 => Template.v (Q i).1) := by
    unfold Template.v
    exact (continuous_const.mul (he i 0 0)).add continuous_const
  have ha : Continuous (fun Q : Fin n → O3 => ∑ i, u i * Template.phi (Q i).1) :=
    continuous_finset_sum _ (fun i _ => continuous_const.mul (hφ i))
  have hb : Continuous (fun Q : Fin n → O3 =>
      energy (coupling u t) (fun i => Template.v (Q i).1)) := by
    unfold energy
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro j _
    by_cases hij : i < j
    · simp only [if_pos hij]
      exact (continuous_const.mul (hv i)).mul (hv j)
    · simp only [if_neg hij]
      exact continuous_const
  exact ha.add (hb.div_const (2*T^2))

/-- §4.5，命题 4.2，附录 A 第 2 步末。块目标的下确界是所有可行目标值中的最小元素。 -/
theorem blockOpt_isLeast {n : ℕ} (u t : Fin n → ℝ) (T : ℝ) :
    IsLeast (Set.range (phiT u t T)) (blockOpt u t T) := by
  letI : CompactSpace O3 := isCompact_iff_compactSpace.mp
    (Forms.orthogonal_compact (ι := Fin 3))
  let Q₀ : Fin n → O3 := fun _ => ⟨1, by simp [Template.Orthogonal]⟩
  have hn : (Set.range (phiT u t T)).Nonempty := ⟨_, Q₀, rfl⟩
  exact (isCompact_range (objective_continuous u t T)).isLeast_sInf hn

/-- §4.5，命题 4.2：存在一组实际的三阶正交块，其目标值等于原式 min_Q Ψ_T(Q)。 -/
theorem blockOpt_attained {n : ℕ} (u t : Fin n → ℝ) (T : ℝ) :
    ∃ Q : Fin n → O3, blockObjective u t T (fun q : O3 => Template.v q.1)
      (fun q => Template.phi q.1) Q = blockOpt u t T :=
  (blockOpt_isLeast u t T).1

#print axioms objective_continuous
#print axioms blockOpt_isLeast
#print axioms blockOpt_attained
end RankOne.BlockMinimum
