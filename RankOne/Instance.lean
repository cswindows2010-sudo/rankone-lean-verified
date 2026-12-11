import RankOne.InstanceData
import RankOne.LockExternal
import RankOne.NearField
import RankOne.AppendixError

namespace RankOne.Instance
open RankOne
noncomputable section

/-- §5，消去命题 3.2 后的合成。剩余前提是簇间系数误差和实际矩阵的块逼近。 -/
theorem reduction_of_pair_and_appendix {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m)
    (hw : ∀ i, 0 < w i) (hpair : Clusters.PairEstimate w) (hA : AppendixEstimate w) :
    Clusters.Partitions w ↔ optimum w ≤ tau w :=
  reduction_of_estimates w hm hw (LockExternal.locking w hm hw) hpair hA

/-- §5，附录 A 的条件版总定理。实际输入上，最后一个前提是命题 4.2 的矩阵估计。 -/
theorem reduction_of_appendix {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m)
    (hw : ∀ i, 0 < w i) (hA : AppendixEstimate w) :
    Clusters.Partitions w ↔ optimum w ≤ tau w :=
  reduction_of_pair_and_appendix w hm hw (NearField.intercluster w hm hw) hA

/-- 附录 A 第 1 步 (b)。为每个正交矩阵寻找给出下比较的块正交矩阵。 -/
def LowerComparison {m : ℕ} (w : Fin m → ℕ) : Prop :=
  ∀ Y : AppendixError.Feasible (Reindex.flatN m), ∃ Q : Fin (Reindex.flatN m) → MatrixBridge.O3,
    AppendixError.corrected (Reindex.flatT w) (Reindex.flatU w) (T w) Q -
        L w ^ 18 / T w ^ 3 ≤
      AppendixError.objective (Reindex.flatT w) (Reindex.flatU w) (T w) Y.1

/-- 附录 A 第 1 步 (c)。为每个块正交矩阵寻找给出上比较的正交矩阵。 -/
def UpperComparison {m : ℕ} (w : Fin m → ℕ) : Prop :=
  ∀ Q : Fin (Reindex.flatN m) → MatrixBridge.O3, ∃ Y : AppendixError.Feasible (Reindex.flatN m),
    AppendixError.objective (Reindex.flatT w) (Reindex.flatU w) (T w) Y.1 ≤
      AppendixError.corrected (Reindex.flatT w) (Reindex.flatU w) (T w) Q + L w ^ 18 / T w ^ 3

/-- §5，依赖附录 A 两侧比较的总定理。保留下界、上界作为可单独检查的前提。 -/
theorem reduction_of_comparisons {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m)
    (hw : ∀ i, 0 < w i) (lower : LowerComparison w) (upper : UpperComparison w) :
    Clusters.Partitions w ↔ optimum w ≤ tau w := by
  apply reduction_of_appendix w hm hw
  obtain ⟨h16, hn, _, hub, hgap⟩ := dataBound_spec (Reindex.flatU w) (Reindex.flatT w)
  have hδ : 0 < Clusters.delta w := div_pos (Points.gamma_pos w hm hw) (by norm_num)
  have hu (i : Fin (Reindex.flatN m)) : 0 ≤ Reindex.flatU w i :=
    (Points.u_pos w hm hw ((Reindex.encode m).symm i)).le
  exact AppendixError.matrixProposition4_of_polar_cayley (Reindex.flatT w) (Reindex.flatU w)
    (L w) (T w) h16 hn (Composition.scale_bounds h16 hδ).1 hu hub hgap lower upper

#print axioms reduction_of_pair_and_appendix
#print axioms reduction_of_appendix
#print axioms reduction_of_comparisons

end
end RankOne.Instance
