import RankOne.Instance
import RankOne.AppendixUpper
import RankOne.LowerComparison
import RankOne.RationalData

/-! 定理 1.1、§4.5、§5。归约的数学部分及所构造实例的数据条件。 -/
namespace RankOne.Goal
open RankOne
noncomputable section

/-- §4.5，命题 4.2。极分解下界和 Cayley 变换上界给出实际矩阵问题与块问题之间的误差。 -/
theorem block_approximation {n : ℕ} (t u : Fin n → ℝ) (L T : ℝ)
    (hL : 16 ≤ L) (hn : 3*(n:ℝ) ≤ L) (hT : L^20 ≤ T)
    (ht : ∀ i, |t i| ≤ L) (hi : Function.Injective t)
    (hu : ∀ i, 0 ≤ u i) (hub : ∀ i, u i ≤ L)
    (hs : ∀ i j, i ≠ j → |t i-t j|⁻¹ ≤ L) :
    |MatrixBridge.matrixOpt u t T - MatrixBridge.offset u t T - MatrixBridge.blockOpt u t T|
      ≤ L^20/T^3 :=
  AppendixError.matrixProposition4_of_polar_cayley t u L T hL hn hT hu hub hs
    (LowerComparison.comparison t u L T hL hn hT ht hi hu hub hs)
    (AppendixUpper.upper t u L T hL hn hT ht hu hub hs hi)

/-- §4.5，命题 4.3。以原文的正电量与位置为输入，离散符号最优值对正交问题的近似误差至多为 L²³/T³。 -/
theorem energy_approximation {n : ℕ} (t u : Fin n → ℝ) (L T : ℝ)
    (hL : 16 ≤ L) (hn : 3*(n:ℝ) ≤ L) (hT : L^20 ≤ T)
    (ht : ∀ i, |t i| ≤ L) (hi : Function.Injective t)
    (hu : ∀ i, 0 < u i) (hub : ∀ i, u i ≤ L)
    (hs : ∀ i j, i ≠ j → |t i-t j|⁻¹ ≤ L) :
    |MatrixBridge.matrixOpt u t T - MatrixBridge.offset u t T -
      MatrixBridge.signOpt (Bridge.coupling u t) / (2*T^2)| ≤ L^23/T^3 :=
  MatrixBridge.matrixProposition5 u t L T hL hn hT hu hub hs
    (block_approximation t u L T hL hn hT ht hi (fun i => (hu i).le) hub hs)

/-- 定理 1.1、§5，划分的判定等价。对任意至少两个正整数，存在划分当且仅当所构造正交优化问题的最小值不超过 τ。 -/
theorem partition_iff_matrix {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i) :
    Clusters.Partitions w ↔ Instance.optimum w ≤ Instance.tau w := by
  let t := Reindex.flatT w
  let u := Reindex.flatU w
  let L := Instance.L w
  let T := Instance.T w
  obtain ⟨h16,hn,ht,hub,hs⟩ := Instance.dataBound_spec u t
  have hδ : 0 < Clusters.delta w := div_pos (Points.gamma_pos w hm hw) (by norm_num)
  have hT : L ^ 20 ≤ T := (Composition.scale_bounds h16 hδ).1
  have hu (i : Fin (Reindex.flatN m)) : 0 ≤ u i :=
    (Points.u_pos w hm hw ((Reindex.encode m).symm i)).le
  have hi : Function.Injective t :=
    (Points.t_injective w hm hw).comp (Reindex.encode m).symm.injective
  exact Instance.reduction_of_appendix w hm hw
    (block_approximation t u L T h16 hn hT ht hi hu hub hs)

#print axioms block_approximation
#print axioms energy_approximation
#print axioms partition_iff_matrix

/-- Appendix A, (A.5). The polar and Cayley comparisons bound the error
for the intermediate minimum before replacing M by M⁽⁰⁾. -/
theorem corrected_minimum_approximation {n : ℕ} (t u : Fin n → ℝ) (L T : ℝ)
    (hL : 16 ≤ L) (hn : 3*(n:ℝ) ≤ L) (hT : L^20 ≤ T)
    (ht : ∀ i, |t i| ≤ L) (hi : Function.Injective t)
    (hu : ∀ i, 0 ≤ u i) (hub : ∀ i, u i ≤ L)
    (hs : ∀ i j, i ≠ j → |t i-t j|⁻¹ ≤ L) :
    |MatrixBridge.matrixOpt u t T -
      sInf (Set.range (AppendixError.corrected t u T))| ≤ L^18/T^3 := by
  let f := fun Y : AppendixError.Feasible n => AppendixError.objective t u T Y.1
  let g := AppendixError.corrected t u T
  let ε := L^18/T^3
  have lower := LowerComparison.comparison t u L T hL hn hT ht hi hu hub hs
  have upper := AppendixUpper.upper t u L T hL hn hT ht hu hub hs hi
  have hfne : (Set.range f).Nonempty := ⟨f ⟨1, by simp⟩, ⟨⟨1, by simp⟩, rfl⟩⟩
  have hgne : (Set.range g).Nonempty :=
    ⟨g (fun _ => ⟨1, by simp [Template.Orthogonal]⟩), ⟨_, rfl⟩⟩
  let F := Forms.formOne (Spectrum.H t u T) (Spectrum.K t T) (Spectrum.a t u T) (Spectrum.b u)
  have hfs : Set.range f = {r : ℝ | ∃ Y : Forms.Mat (Fin n × Fin 3),
      Y.transpose * Y = 1 ∧ F Y = r} := by
    ext r
    constructor
    · rintro ⟨Y, rfl⟩
      exact ⟨Y.1, Y.2, rfl⟩
    · rintro ⟨Y, hY, rfl⟩
      exact ⟨⟨Y, hY⟩, rfl⟩
  have hf : BddBelow (Set.range f) := by
    rw [hfs]
    exact (Forms.form_one_attained _ _ _ _).bddBelow
  have hg : BddBelow (Set.range g) := by
    refine ⟨sInf (Set.range f) - ε, ?_⟩
    rintro _ ⟨Q, rfl⟩
    obtain ⟨Y, hY⟩ := upper Q
    have h := csInf_le hf (Set.mem_range_self Y)
    change f Y ≤ g Q + ε at hY
    linarith
  change |sInf (Set.range f) - sInf (Set.range g)| ≤ ε
  apply abs_le.mpr
  constructor
  · have h : sInf (Set.range g) - ε ≤ sInf (Set.range f) := by
      apply le_csInf hfne
      rintro _ ⟨Y, rfl⟩
      obtain ⟨Q, hQ⟩ := lower Y
      change g Q - ε ≤ f Y at hQ
      linarith [csInf_le hg (Set.mem_range_self Q)]
    linarith
  · have h : sInf (Set.range f) - ε ≤ sInf (Set.range g) := by
      apply le_csInf hgne
      rintro _ ⟨Q, rfl⟩
      obtain ⟨Y, hY⟩ := upper Q
      change f Y ≤ g Q + ε at hY
      linarith [csInf_le hf (Set.mem_range_self Y)]
    linarith

#print axioms corrected_minimum_approximation

/-- 定理 1.1 和 §5。构造的实例满足论文的数据限制，且与原划分实例判定等价。 -/
theorem theorem_1_1_reduction {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m)
    (hw : ∀ i, 0 < w i) :
    let t := Reindex.flatT w
    let u := Reindex.flatU w
    let T := Instance.T w
    let H := Spectrum.H t u T
    let K := Spectrum.K t T
    let a := Spectrum.a t u T
    let b := Spectrum.b u
    H.IsDiag ∧ K.IsDiag ∧ Function.Injective (fun i => H i i) ∧
      Function.Injective (fun i => K i i) ∧ a ≠ 0 ∧ b ≠ 0 ∧
      (Matrix.vecMulVec a b).rank = 1 ∧
      (∀ i j, RationalData.Representable (H i j)) ∧
      (∀ i j, RationalData.Representable (K i j)) ∧
      (∀ i, RationalData.Representable (a i)) ∧
      (∀ i, RationalData.Representable (b i)) ∧
      RationalData.Representable (Instance.tau w) ∧
      (Clusters.Partitions w ↔ Instance.optimum w ≤ Instance.tau w) := by
  dsimp only
  obtain ⟨hH, hK, hrank⟩ := Instance.instance_spectrum_rank w hm hw
  obtain ⟨_, _, rH, rK, ra, rb, rτ⟩ := RationalData.rational_outputs w
  refine ⟨Matrix.isDiag_diagonal _, Matrix.isDiag_diagonal _, hH, hK, ?_, ?_,
    hrank, rH, rK, ra, rb, rτ, partition_iff_matrix w hm hw⟩
  · intro ha
    rw [ha] at hrank
    have hz : Matrix.vecMulVec (0 : Fin (Reindex.flatN m) × Fin 3 → ℝ)
        (Spectrum.b (Reindex.flatU w)) = 0 := by ext i j; simp [Matrix.vecMulVec]
    rw [hz, Matrix.rank_zero] at hrank
    omega
  · intro hb
    rw [hb] at hrank
    have hz : Matrix.vecMulVec (Spectrum.a (Reindex.flatT w) (Reindex.flatU w) (Instance.T w))
        (0 : Fin (Reindex.flatN m) × Fin 3 → ℝ) = 0 := by
      ext i j
      simp [Matrix.vecMulVec]
    rw [hz, Matrix.rank_zero] at hrank
    omega

#print axioms theorem_1_1_reduction

end
end RankOne.Goal
