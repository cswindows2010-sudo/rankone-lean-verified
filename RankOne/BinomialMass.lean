import RankOne.Clusters

noncomputable section
open scoped BigOperators
namespace RankOne.LockBounds
open RankOne.Clusters

/-- §3.1，事实 (d)。所有交错二项系数绝对值之和为 2ᵏ。 -/
theorem mass (k : ℕ) : (∑ j : Fin (k+1), |d k j.val|) = (2:ℝ)^k := by
  have hs := Nat.sum_range_choose k
  rw [← Fin.sum_univ_eq_sum_range] at hs
  have habs (j : Fin (k+1)) : |d k j.val| = (k.choose j.val : ℝ) := by
    simp [d,abs_mul,abs_pow]
  simp_rw [habs]
  exact_mod_cast hs

/-- §3.1 事实 (c)、§3.2 命题 3.2：锁定配置逐点等于簇符号乘原稿中 dⱼ 的正负号。 -/
theorem locked_sign_d {m : ℕ} (w : Fin m → ℕ) (s : Fin m → Bool)
    (i : Fin m) (j : J m) :
    locked w s (i,j) = if 0 ≤ d (k m) j.val then s i else !(s i) := by
  have hh : 0 ≤ h w := by unfold h; positivity
  have hr : 0 < r w j := by unfold r; positivity
  have hp : 0 < c w i^2 + 1/r w j := add_pos_of_nonneg_of_pos (sq_nonneg _) (one_div_pos.mpr hr)
  have he : 0 ≤ P w (i,j) ↔ 0 ≤ d (k m) j.val := by
    change 0 ≤ d (k m) j.val * (c w i^2+1/r w j) ↔ _
    exact mul_nonneg_iff_of_pos_right hp
  simp only [locked, he]

#print axioms mass
#print axioms locked_sign_d

end RankOne.LockBounds
