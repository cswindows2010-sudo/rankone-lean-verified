import RankOne.Instance
import RankOne.AppendixUpper
import RankOne.LowerComparison

/-! §6 主定理。复杂性理论中的 NP 完全性及运行时间按任务说明留在数学形式化之外。 -/
namespace RankOne.Goal
open RankOne
noncomputable section

/-- §5，命题 4。极分解下界和 Cayley 变换上界给出实际矩阵问题与块问题之间的误差。 -/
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

/-- §5，命题 5。以原文的正电量与位置为输入，离散符号最优值对正交问题的近似误差至多为 L²³/T³。 -/
theorem energy_approximation {n : ℕ} (t u : Fin n → ℝ) (L T : ℝ)
    (hL : 16 ≤ L) (hn : 3*(n:ℝ) ≤ L) (hT : L^20 ≤ T)
    (ht : ∀ i, |t i| ≤ L) (hi : Function.Injective t)
    (hu : ∀ i, 0 < u i) (hub : ∀ i, u i ≤ L)
    (hs : ∀ i j, i ≠ j → |t i-t j|⁻¹ ≤ L) :
    |MatrixBridge.matrixOpt u t T - MatrixBridge.offset u t T -
      MatrixBridge.signOpt (Bridge.coupling u t) / (2*T^2)| ≤ L^23/T^3 :=
  MatrixBridge.matrixProposition5 u t L T hL hn hT hu hub hs
    (block_approximation t u L T hL hn hT ht hi (fun i => (hu i).le) hub hs)

/-- §6，数学归约主定理。对任意至少两个正整数，存在划分当且仅当所构造正交优化问题的最小值不超过 τ。 -/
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

end
end RankOne.Goal
