import RankOne.LockExternal
import RankOne.NearField

/-! §3 的整数划分归约，只依赖给定的正整数权重。 -/
namespace RankOne.FirstReduction
open RankOne.Clusters

/-- §3.4，命题 3.5。对每组 m≥2 的正整数，由原稿的点和阈值直接得到两个方向的能隙。 -/
theorem partition_gap {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i) :
    (Partitions w → energyMin w ≤ theta w - delta w) ∧
    (¬ Partitions w → theta w + delta w ≤ energyMin w) := by
  let i : Fin m := ⟨0, by omega⟩
  have hW : 0 < total w :=
    (hw i).trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i))
  exact partitionGap_of_pairEstimate w hW (RankOne.Points.gamma_pos w hm hw)
    (RankOne.LockExternal.locking w hm hw) (RankOne.NearField.intercluster w hm hw)

#print axioms partition_gap
end RankOne.FirstReduction
