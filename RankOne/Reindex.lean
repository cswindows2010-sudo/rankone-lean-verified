import RankOne.Clusters
import RankOne.MatrixBridge

/-! §3 至 §4 的坐标对接。每个簇按原稿顺序连续编号，其内部再按 j 递增编号。 -/

namespace RankOne.Reindex

open scoped BigOperators
noncomputable section

abbrev flatN (m : ℕ) := m * (Clusters.k m + 1)
def encode (m : ℕ) : Clusters.Point m ≃ Fin (flatN m) := finProdFinEquiv
def flatT {m : ℕ} (w : Fin m → ℕ) (a : Fin (flatN m)) : ℝ :=
  Clusters.t w ((encode m).symm a)
def flatU {m : ℕ} (w : Fin m → ℕ) (a : Fin (flatN m)) : ℝ :=
  Clusters.u w ((encode m).symm a)

/-- §3，点的编号。前一簇的任一点排在后一簇的所有点之前。 -/
private theorem first_lt {m : ℕ} {i l : Fin m} (h : i < l) (j k : Clusters.J m) :
    encode m (i,j) < encode m (l,k) := by
  change j.val + (Clusters.k m+1)*i.val < k.val + (Clusters.k m+1)*l.val
  have hu := j.isLt
  have hstep : (Clusters.k m+1)*(i.val+1) ≤ (Clusters.k m+1)*l.val :=
    Nat.mul_le_mul_left _ (show i.val+1 ≤ l.val from h)
  rw [Nat.mul_succ] at hstep
  omega

/-- §3，点的编号。同一簇内的扁平编号保持 j 的顺序。 -/
private theorem within_lt {m : ℕ} (i : Fin m) (j k : Clusters.J m) :
    encode m (i,j) < encode m (i,k) ↔ j < k := by
  change j.val + (Clusters.k m+1)*i.val < k.val + (Clusters.k m+1)*i.val ↔ j.val < k.val
  omega

/-- §3，式 (2.1) 的求和。扁平编号下每个 i<j 点对恰好贡献一个簇内项或一个跨簇项。 -/
theorem splitPairs {m : ℕ} (f : Clusters.Point m → Clusters.Point m → ℝ) :
    (∑ a : Fin (flatN m), ∑ b : Fin (flatN m),
      if a < b then f ((encode m).symm a) ((encode m).symm b) else 0) =
      (∑ i : Fin m, Clusters.pairs (fun j k : Clusters.J m => f (i,j) (i,k))) +
        Clusters.pairs (fun i l : Fin m => ∑ j : Clusters.J m, ∑ k : Clusters.J m, f (i,j) (l,k)) := by
  classical
  let G := fun a b : Fin (flatN m) =>
    if a < b then f ((encode m).symm a) ((encode m).symm b) else 0
  let F := fun (i : Fin m) (j : Clusters.J m) (l : Fin m) (k : Clusters.J m) =>
    if encode m (i,j) < encode m (l,k) then f (i,j) (l,k) else 0
  have inner (i : Fin m) (j : Clusters.J m) (l : Fin m) :
      (∑ k, F i j l k) =
        (if l = i then ∑ k, if j < k then f (i,j) (i,k) else 0 else 0) +
        (if i < l then ∑ k, f (i,j) (l,k) else 0) := by
    rcases lt_trichotomy i l with hi | hi | hi
    · simp [F, hi, Ne.symm (ne_of_lt hi), first_lt hi]
    · subst l
      simp [F, within_lt]
    · have hback (k : Clusters.J m) := not_lt_of_gt (first_lt hi k j)
      simp [F, hback, ne_of_lt hi, not_lt_of_gt hi]
  have group (i : Fin m) :
      (∑ j : Clusters.J m, ∑ l : Fin m, ∑ k : Clusters.J m, F i j l k) =
      Clusters.pairs (fun j k : Clusters.J m => f (i,j) (i,k)) +
        ∑ l : Fin m, if i < l then ∑ j : Clusters.J m, ∑ k : Clusters.J m, f (i,j) (l,k) else 0 := by
    have cross :
        (∑ j : Clusters.J m, ∑ l : Fin m, if i < l then ∑ k : Clusters.J m, f (i,j) (l,k) else 0) =
          ∑ l : Fin m, if i < l then ∑ j : Clusters.J m, ∑ k : Clusters.J m, f (i,j) (l,k) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : i < l <;> simp [h]
    simp_rw [inner]
    simp [Finset.sum_add_distrib, Clusters.pairs, cross]
  change (∑ a, ∑ b, G a b) = _
  calc
    _ = ∑ p : Clusters.Point m, ∑ q : Clusters.Point m, G (encode m p) (encode m q) := by
      calc
        _ = ∑ p : Clusters.Point m, ∑ b, G (encode m p) b :=
          ((encode m).sum_comp (fun a => ∑ b, G a b)).symm
        _ = _ := Finset.sum_congr rfl (fun p _ => ((encode m).sum_comp (G (encode m p))).symm)
    _ = ∑ i : Fin m, ∑ j : Clusters.J m, ∑ l : Fin m, ∑ k : Clusters.J m, F i j l k := by
      simp [Fintype.sum_prod_type, G, F]
    _ = _ := by simp_rw [group]; rw [Finset.sum_add_distrib] <;> rfl

/-- §2–3，对应符号配置的能量在重新编号前后相同。 -/
theorem energy_flat {m : ℕ} (w : Fin m → ℕ) (s : Fin (flatN m) → Bool) :
    Bridge.energy (Bridge.coupling (flatU w) (flatT w)) (fun i => if s i then 1 else -1) =
      Clusters.energy w (fun p => s (encode m p)) := by
  classical
  let q := Clusters.charge w (fun p => s (encode m p))
  change _ = (∑ i : Fin m, Clusters.pairs (fun j k : Clusters.J m => Clusters.kernel w q (i,j) (i,k))) +
    Clusters.pairs (fun i l : Fin m => ∑ j : Clusters.J m, ∑ k : Clusters.J m, Clusters.kernel w q (i,j) (l,k))
  rw [← splitPairs (Clusters.kernel w q)]
  unfold Bridge.energy
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a < b
  · cases ha : s a <;> cases hb : s b <;>
      simp [hab, ha, hb, Bridge.coupling, flatU, flatT, Clusters.kernel,
        q, Clusters.charge, Clusters.signZ] <;> ring
  · simp [hab]

/-- §2–4，簇编号产生的最小能量恰等于命题 4.3 中扁平点表的最小符号能量。 -/
theorem energyMin_eq_signOpt {m : ℕ} (w : Fin m → ℕ) :
    Clusters.energyMin w = MatrixBridge.signOpt (Bridge.coupling (flatU w) (flatT w)) := by
  classical
  have hsets : Clusters.energies w = MatrixBridge.signSet (Bridge.coupling (flatU w) (flatT w)) := by
    ext e
    constructor
    · intro he
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (show e ∈ Finset.univ.image (Clusters.energy w) from he)
      let b := fun a => s ((encode m).symm a)
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, by simpa [b] using energy_flat w b⟩
    · intro he
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (show e ∈ Finset.univ.image
        (fun s : Fin (flatN m) → Bool => Bridge.energy (Bridge.coupling (flatU w) (flatT w))
          (fun i => if s i then 1 else -1)) from he)
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, (energy_flat w b).symm⟩
  simp only [Clusters.energyMin, MatrixBridge.signOpt, hsets]

#print axioms splitPairs
#print axioms energy_flat
#print axioms energyMin_eq_signOpt

end
end RankOne.Reindex
