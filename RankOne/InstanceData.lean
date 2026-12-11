import RankOne.Composition
import RankOne.Points
import RankOne.Reindex
import RankOne.AppendixData

/-! §5 的具体矩阵实例。L 采用原文允许的一个显式整数上界。 -/
namespace RankOne.Instance

open scoped BigOperators
open RankOne
noncomputable section

/-- §4.1，矩阵数据。把维数、坐标、正电量和间距倒数的上界相加再取整。 -/
def dataBound {n : ℕ} (u t : Fin n → ℝ) : ℝ :=
  (⌈16 + 3 * (n : ℝ) + (∑ i, |t i|) + (∑ i, |u i|) +
    (∑ i, ∑ j, |t i - t j|⁻¹)⌉ : ℤ)

/-- §4.1，L 的取法。给出的整数同时界住原文所列的五类量。 -/
theorem dataBound_spec {n : ℕ} (u t : Fin n → ℝ) :
    16 ≤ dataBound u t ∧ 3 * (n : ℝ) ≤ dataBound u t ∧
      (∀ i, |t i| ≤ dataBound u t) ∧ (∀ i, u i ≤ dataBound u t) ∧
      (∀ i j, i ≠ j → |t i - t j|⁻¹ ≤ dataBound u t) := by
  let A := ∑ i, |t i|
  let B := ∑ i, |u i|
  let R := fun i => ∑ j, |t i - t j|⁻¹
  let D := ∑ i, R i
  have hR (i : Fin n) : 0 ≤ R i := by dsimp [R]; positivity
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => hR i
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have ht0 (i : Fin n) : |t i| ≤ A :=
    Finset.single_le_sum (fun i _ => abs_nonneg (t i)) (Finset.mem_univ i)
  have hu0 (i : Fin n) : |u i| ≤ B :=
    Finset.single_le_sum (fun i _ => abs_nonneg (u i)) (Finset.mem_univ i)
  have hD' (i : Fin n) : R i ≤ D := Finset.single_le_sum (fun i _ => hR i) (Finset.mem_univ i)
  have hR' (i j : Fin n) : |t i - t j|⁻¹ ≤ R i :=
    Finset.single_le_sum (fun j _ => inv_nonneg.mpr (abs_nonneg (t i - t j))) (Finset.mem_univ j)
  have hc : 16 + 3 * (n : ℝ) + A + B + D ≤ dataBound u t := Int.le_ceil _
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · intro i
    linarith [ht0 i]
  · intro i
    linarith [hu0 i, le_abs_self (u i)]
  · intro i j _
    linarith [hR' i j, hD' i]

def L {m : ℕ} (w : Fin m → ℕ) := dataBound (Reindex.flatU w) (Reindex.flatT w)
def T {m : ℕ} (w : Fin m → ℕ) := Composition.scale (L w) (Clusters.delta w)
def C {m : ℕ} (w : Fin m → ℕ) := MatrixBridge.offset (Reindex.flatU w) (Reindex.flatT w) (T w)
def optimum {m : ℕ} (w : Fin m → ℕ) := MatrixBridge.matrixOpt (Reindex.flatU w) (Reindex.flatT w) (T w)
def tau {m : ℕ} (w : Fin m → ℕ) := Composition.threshold (C w) (Clusters.theta w) (T w)

/-- §1、§5，最优值的含义。该构造的下确界由一个满足 YᵀY=I 的实矩阵取到。 -/
theorem optimum_attained {m : ℕ} (w : Fin m → ℕ) :
    ∃ Y : Forms.Mat (Fin (Reindex.flatN m) × Fin 3), Y.transpose * Y = 1 ∧
      Forms.formOne (Spectrum.H (Reindex.flatT w) (Reindex.flatU w) (T w))
        (Spectrum.K (Reindex.flatT w) (T w))
        (Spectrum.a (Reindex.flatT w) (Reindex.flatU w) (T w)) (Spectrum.b (Reindex.flatU w)) Y =
        optimum w := by
  let F := Forms.formOne (Spectrum.H (Reindex.flatT w) (Reindex.flatU w) (T w))
    (Spectrum.K (Reindex.flatT w) (T w))
    (Spectrum.a (Reindex.flatT w) (Reindex.flatU w) (T w)) (Spectrum.b (Reindex.flatU w))
  let S := {r : ℝ | ∃ Y : Forms.Mat (Fin (Reindex.flatN m) × Fin 3),
    Y.transpose * Y = 1 ∧ F Y = r}
  have heq : Set.range (fun Y : AppendixError.Feasible (Reindex.flatN m) => F Y.1) = S := by
    ext r
    constructor
    · rintro ⟨Y, rfl⟩
      exact ⟨Y.1, Y.2, rfl⟩
    · rintro ⟨Y, hY, rfl⟩
      exact ⟨⟨Y, hY⟩, rfl⟩
  have hvalue : optimum w = sInf S := congrArg sInf heq
  rw [hvalue]
  exact (Forms.form_one_attained _ _ _ _).1

/-- §4.5，命题 4.2。保留实际正交与块正交问题以及常数 L²⁰/T³ 的精确估计。 -/
def AppendixEstimate {m : ℕ} (w : Fin m → ℕ) : Prop :=
  |optimum w - C w - MatrixBridge.blockOpt (Reindex.flatU w) (Reindex.flatT w) (T w)| ≤
    L w ^ 20 / T w ^ 3

/-- §5，条件版总定理。对附件的整数输入构造矩阵，明确列出尚依赖的命题 3.2、3.4、4.2。 -/
theorem reduction_of_estimates {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i)
    (hlock : Clusters.Locking w) (hpair : Clusters.PairEstimate w) (hA : AppendixEstimate w) :
    Clusters.Partitions w ↔ optimum w ≤ tau w := by
  obtain ⟨h16, hn, _, huL, hsep⟩ := dataBound_spec (Reindex.flatU w) (Reindex.flatT w)
  have hγ := Points.gamma_pos w hm hw
  have hδ : 0 < Clusters.delta w := by unfold Clusters.delta; positivity
  have hT : L w ^ 20 ≤ T w := (Composition.scale_bounds h16 hδ).1
  have hu (i : Fin (Reindex.flatN m)) : 0 < Reindex.flatU w i :=
    Points.u_pos w hm hw ((Reindex.encode m).symm i)
  let i₀ : Fin m := ⟨0, by omega⟩
  have hW : 0 < Clusters.total w :=
    (hw i₀).trans_le (Finset.single_le_sum (fun i _ => Nat.zero_le (w i)) (Finset.mem_univ i₀))
  have hgap := Clusters.partitionGap_of_pairEstimate w hW hγ hlock hpair
  have h5 := MatrixBridge.matrixProposition5 (Reindex.flatU w) (Reindex.flatT w)
    (L w) (T w) h16 hn hT hu huL hsep hA
  rw [← Reindex.energyMin_eq_signOpt w] at h5
  exact Composition.partition_iff_threshold (Clusters.Partitions w) (L w)
    (Clusters.delta w) (Clusters.theta w) (Clusters.energyMin w) (C w) (optimum w)
    h16 hδ hgap h5

/-- §5，定理 1.1 的实例条件。由原始整数输入直接得到两组对角元互异以及线性项系数矩阵的秩一性质。 -/
theorem instance_spectrum_rank {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i) :
    let t := Reindex.flatT w
    let u := Reindex.flatU w
    Function.Injective (fun p => Spectrum.H t u (T w) p p) ∧
    Function.Injective (fun p => Spectrum.K t (T w) p p) ∧
    (Matrix.vecMulVec (Spectrum.a t u (T w)) (Spectrum.b u)).rank = 1 := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Clusters.J m := ⟨0, Nat.zero_lt_succ _⟩
  letI : Nonempty (Fin (Reindex.flatN m)) := ⟨Reindex.encode m (i₀,j₀)⟩
  have ht : Function.Injective (Reindex.flatT w) :=
    (Points.t_injective w hm hw).comp (Reindex.encode m).symm.injective
  have hu (i : Fin (Reindex.flatN m)) : 0 < Reindex.flatU w i :=
    Points.u_pos w hm hw ((Reindex.encode m).symm i)
  obtain ⟨h16, _, _, hub, hgap⟩ := dataBound_spec (Reindex.flatU w) (Reindex.flatT w)
  have hδ : 0 < Clusters.delta w := div_pos (Points.gamma_pos w hm hw) (by norm_num)
  have hT : L w ^ 20 ≤ T w := (Composition.scale_bounds h16 hδ).1
  obtain ⟨hH, hK⟩ := Spectrum.distinct_diagonals h16 hT _ _ ht hu hub hgap
  exact ⟨hH, hK, Spectrum.constructed_rank_one _ _ _ hu⟩

#print axioms dataBound_spec
#print axioms optimum_attained
#print axioms reduction_of_estimates
#print axioms instance_spectrum_rank

end
end RankOne.Instance
