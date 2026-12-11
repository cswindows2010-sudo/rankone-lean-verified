import RankOne.LockBounds

/-! §3.2，命题 3.2：修复一簇时对外部能量的影响。 -/
noncomputable section
open scoped BigOperators
namespace RankOne.LockExternal
open RankOne.Clusters RankOne.LockBounds

def cross {m : ℕ} (w : Fin m → ℕ) (σ : Point m → Bool) (i l : Fin m) :=
  ∑ j : J m, ∑ z : J m, kernel w (charge w σ) (i,j) (l,z)

/-- §3.1，事实 (a)。每簇的位置比例在 [1,2] 内，中心至少为一，且相继放大至少四倍。 -/
theorem geometry {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i) :
    (∀ j, 1 ≤ r w j ∧ r w j ≤ 2) ∧ (∀ i, 1 ≤ c w i) ∧
    ∀ i l : Fin m, i < l → 4*c w i ≤ c w l := by
  obtain ⟨hh,hkh,hfour⟩ := Points.spacing w hm hw
  let B := (h w)⁻¹
  have hB : 4 ≤ B := hfour
  have hB1 : 1 ≤ B := by linarith
  have hc (i : Fin m) : c w i = B^(4*(i.val+1)) := by simp [c,B]
  constructor
  · intro j
    have hj : (j.val : ℝ) ≤ k m := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
    dsimp [r]
    constructor
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) hh.le]
    · linarith [mul_le_mul_of_nonneg_right hj hh.le]
  · have hc1 (i : Fin m) : 1 ≤ c w i := by rw [hc]; exact one_le_pow₀ hB1
    refine ⟨hc1, ?_⟩
    intro i l hil
    have hlt : i.val < l.val := hil
    calc
      4*c w i ≤ B*c w i := mul_le_mul_of_nonneg_right hB (by linarith [hc1 i])
      _ = B^(4*(i.val+1)+1) := by rw [hc, pow_succ]; ring
      _ ≤ c w l := by rw [hc]; exact pow_le_pow_right₀ hB1 (by omega)

/-- §3.1，事实 (b)。不同簇之间的点距至少是另一簇中心的一半。 -/
theorem distance {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i)
    (i l : Fin m) (hil : i ≠ l) (j z : J m) : c w l/2 ≤ |t w (i,j)-t w (l,z)| := by
  obtain ⟨hr,hc,hs⟩ := geometry w hm hw
  have ht (i : Fin m) (j : J m) : c w i ≤ t w (i,j) ∧ t w (i,j) ≤ 2*c w i := by
    change c w i ≤ c w i*r w j ∧ c w i*r w j ≤ 2*c w i
    have hp : 0 ≤ c w i := by linarith [hc i]
    exact ⟨by simpa using mul_le_mul_of_nonneg_left (hr j).1 hp,
      by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hr j).2 hp⟩
  rcases lt_or_gt_of_ne hil with hl | hl
  · have hb := hs i l hl
    have hz := neg_le_abs (t w (i,j)-t w (l,z))
    linarith [(ht i j).2,(ht l z).1]
  · have hb := hs l i hl
    have hz := le_abs_self (t w (i,j)-t w (l,z))
    linarith [(ht i j).1,(ht l z).2,hc l]

/-- §3.1，事实 (d)。整簇的电量大小之和不超过 2ᵏ⁺¹wᵢcᵢ²。 -/
theorem cluster_mass {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i)
    (i : Fin m) : (∑ j : J m, u w (i,j)) ≤ 2^(k m+1)*(w i:ℝ)*c w i^2 := by
  obtain ⟨hr,hc,_⟩ := geometry w hm hw
  have hu (j : J m) : u w (i,j) ≤ (2*(w i:ℝ)*c w i^2)*|d (k m) j.val| := by
    have hc2 : 1 ≤ c w i^2 := one_le_pow₀ (hc i)
    have hinv : 1/r w j ≤ 1 := (div_le_iff₀ (by linarith [(hr j).1])).mpr (by linarith [(hr j).1])
    have hden : 0 < r w j := by linarith [(hr j).1]
    have hp : 0 ≤ c w i^2+1/r w j := by positivity
    simp only [u,P,abs_mul,abs_of_nonneg hp,Prod.fst,Prod.snd]
    have hterm := mul_le_mul_of_nonneg_left (show c w i^2+1/r w j ≤ 2*c w i^2 by linarith)
      (show 0 ≤ (w i : ℝ)*|d (k m) j.val| by positivity)
    nlinarith only [hterm]
  calc
    _ ≤ _ := Finset.sum_le_sum fun j _ => hu j
    _ = (2*(w i:ℝ)*c w i^2)*(2:ℝ)^k m := by rw [← Finset.mul_sum, mass]
    _ = _ := by rw [pow_succ]; ring

/-- §3.2，命题 3.2。跨簇能量只取决于无序簇对。 -/
theorem cross_symm {m : ℕ} (w : Fin m → ℕ) (σ : Point m → Bool) (i l : Fin m) :
    cross w σ i l = cross w σ l i := by
  unfold cross
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro z _
  unfold kernel
  rw [show (t w (i,z)-t w (l,j))^2 = (t w (l,j)-t w (i,z))^2 by ring]
  ring

/-- §3.2，命题 3.2。两次任意符号配置在单个跨簇对上的能量变化受原文常数控制。 -/
theorem cross_change {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i)
    (σ σ' : Point m → Bool) (i l : Fin m) (hil : i ≠ l) :
    |cross w σ' i l - cross w σ i l| ≤ 2^(2*k m+5)*(w i:ℝ)*(w l:ℝ)*c w i^2 := by
  obtain ⟨_,hc,_⟩ := geometry w hm hw
  have hcl : 0 < c w l := by linarith [hc l]
  let U := fun i : Fin m => ∑ j : J m, u w (i,j)
  have hU (i : Fin m) : 0 ≤ U i := Finset.sum_nonneg (fun j _ => (Points.u_pos w hm hw _).le)
  let K := fun (s : Point m → Bool) (j z : J m) => kernel w (charge w s) (i,j) (l,z)
  have hper (j z : J m) :
      |K σ' j z-K σ j z| ≤ 8/(c w l)^2*(u w (i,j)*u w (l,z)) := by
    let x := t w (i,j)-t w (l,z)
    have hx : c w l/2 ≤ |x| := distance w hm hw i l hil j z
    have hx2 : (c w l)^2 ≤ 4*x^2 := by
      have hp := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ |x|+c w l/2 by positivity)
      nlinarith [sq_abs x]
    have hx2p : 0 < x^2 := by nlinarith [sq_pos_of_pos hcl]
    let dσ := fun s : Point m → Bool =>
      (signZ (s (i,j)) : ℝ)*(signZ (s (l,z)) : ℝ)
    have hsign : |dσ σ'-dσ σ| ≤ 2 := by
      cases h1 : σ' (i,j) <;> cases h2 : σ' (l,z) <;>
        cases h3 : σ (i,j) <;> cases h4 : σ (l,z) <;>
        norm_num [dσ,signZ,h1,h2,h3,h4]
    have ht := (mul_pos (Points.u_pos w hm hw (i,j)) (Points.u_pos w hm hw (l,z))).le
    have heq : K σ' j z-K σ j z =
        u w (i,j)*u w (l,z)*(dσ σ'-dσ σ)/x^2 := by
      dsimp [K,kernel,charge,dσ,x]; ring
    rw [heq,abs_div,abs_mul,abs_of_nonneg ht,abs_of_nonneg (sq_nonneg x)]
    have hrec : 2/x^2 ≤ 8/(c w l)^2 := (div_le_div_iff₀ hx2p (sq_pos_of_pos hcl)).mpr (by linarith)
    calc
      _ ≤ (u w (i,j)*u w (l,z))*2/x^2 := by
        apply div_le_div_of_nonneg_right _ hx2p.le
        exact mul_le_mul_of_nonneg_left hsign ht
      _ = (2/x^2)*(u w (i,j)*u w (l,z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrec ht
  change |(∑ j, ∑ z, K σ' j z)-(∑ j, ∑ z, K σ j z)| ≤ _
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, ∑ z, 8/(c w l)^2*(u w (i,j)*u w (l,z)) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => hper j z)
    _ = (∑ j : J m, (8/(c w l)^2*u w (i,j))*U l) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [U,Finset.mul_sum,mul_assoc]
    _ = 8/(c w l)^2*(U i*U l) := by
      rw [← Finset.sum_mul,← Finset.mul_sum]
      ring
    _ ≤ 8/(c w l)^2*((2^(k m+1)*(w i:ℝ)*c w i^2)*(2^(k m+1)*(w l:ℝ)*c w l^2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (cluster_mass w hm hw i) (cluster_mass w hm hw l) (hU l) (by positivity))
        (by positivity)
    _ = _ := by
      rw [pow_add (2:ℝ) (2*k m) 5, Nat.mul_comm 2 (k m), pow_mul, pow_succ (2:ℝ) (k m)]
      field_simp [hcl.ne'] <;> ring

/-- §3.2，命题 3.2。所有与第 i 簇相邻的无序簇对，每个其余簇只计一次。 -/
theorem incident_le {m : ℕ} (i : Fin m) (f : Fin m → ℝ) (hf : ∀ j, 0 ≤ f j) :
    pairs (fun j l => if j = i then f l else if l = i then f j else 0) ≤ ∑ l, f l := by
  let A := fun j l : Fin m => if j = i then (if i < l then f l else 0) else 0
  let B := fun j l : Fin m => if l = i then (if j < i then f j else 0) else 0
  have splitting (j l : Fin m) :
      (if j < l then (if j = i then f l else if l = i then f j else 0) else 0) = A j l+B j l := by
    by_cases hj : j=i <;> by_cases hl : l=i <;> simp_all [A,B]
  have hA (j : Fin m) : ∑ l, A j l = if j = i then (∑ l, if i < l then f l else 0) else 0 := by
    by_cases hj : j=i <;> simp [A,hj]
  have hB (j : Fin m) : ∑ l, B j l = if j < i then f j else 0 := by simp [B]
  unfold pairs
  simp only [splitting,Finset.sum_add_distrib,hA,hB]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rcases lt_trichotomy j i with h | he | h
  · simp [h,not_lt_of_ge h.le]
  · subst j
    simpa using hf i
  · simp [h,not_lt_of_ge h.le]

/-- §3.2，命题 3.2。只修复第 i 簇时，所有簇外能量合计的上升量至多是 2²ᵏ⁺⁵wᵢWcᵢ²。 -/
theorem external_repair_bound {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i)
    (σ : Point m → Bool) (i : Fin m) :
    (energy w (repair w σ i)-inEnergy w (repair w σ i) i)-(energy w σ-inEnergy w σ i) ≤
    (2:ℝ)^(2*k m+5)*(w i:ℝ)*(total w:ℝ)*c w i^2 := by
  let σ' := repair w σ i
  let M := (2:ℝ)^(2*k m+5)*(w i:ℝ)*c w i^2
  let F := fun l : Fin m => M*(w l:ℝ)
  have hu (l : Fin m) (hl : l ≠ i) (j : J m) : charge w σ' (l,j) = charge w σ (l,j) := by
    simp [σ',charge,repair,hl]
  have hin (l : Fin m) (hl : l ≠ i) : inEnergy w σ' l = inEnergy w σ l := by
    simp only [inEnergy,kernel,hu l hl]
  have hsIn : (∑ l, inEnergy w σ' l)-(∑ l, inEnergy w σ l) = inEnergy w σ' i-inEnergy w σ i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single i (fun l _ hl => sub_eq_zero.mpr (hin l hl)) (by simp)
  have hc (j l : Fin m) (hj : j ≠ i) (hl : l ≠ i) : cross w σ' j l = cross w σ j l := by
    simp only [cross,kernel,hu j hj,hu l hl]
  have hterm (j l : Fin m) (hjl : j < l) :
      cross w σ' j l - cross w σ j l ≤ (if j=i then F l else if l=i then F j else 0) := by
    by_cases hj : j=i
    · subst j
      simp only [if_pos rfl]
      exact (le_abs_self _).trans (by
        simpa [F,M,mul_assoc,mul_left_comm,mul_comm] using cross_change w hm hw σ σ' i l hjl.ne)
    · by_cases hl : l=i
      · subst l
        simp only [if_neg hj,if_pos rfl]
        rw [cross_symm w σ' j i,cross_symm w σ j i]
        exact (le_abs_self _).trans (by
          simpa [F,M,mul_assoc,mul_left_comm,mul_comm] using cross_change w hm hw σ σ' i j (Ne.symm hj))
      · simp [hj,hl,hc j l hj hl]
  have hp : pairs (fun j l => cross w σ' j l - cross w σ j l) ≤ ∑ j, F j := by
    apply le_trans _ (incident_le i F (fun j => by dsimp [F,M]; positivity))
    unfold pairs
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro l _
    by_cases h : j<l
    · simpa only [if_pos h] using hterm j l h
    · simp [h]
  rw [← pairs_sub] at hp
  have hsF : (∑ j, F j) = (2:ℝ)^(2*k m+5)*(w i:ℝ)*(total w:ℝ)*c w i^2 := by
    simp only [F,← Finset.mul_sum,total,Nat.cast_sum,M]
    ring
  rw [hsF] at hp
  change ((∑ l, inEnergy w σ' l)+pairs (cross w σ')-inEnergy w σ' i)-
    ((∑ l, inEnergy w σ l)+pairs (cross w σ)-inEnergy w σ i) ≤ _
  linarith

/-- §3.2，命题 3.2。在原始整数划分输入上，每个全局最优符号配置都在每个簇锁定。 -/
theorem locking {m : ℕ} (w : Fin m → ℕ) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i) : Locking w := by
  have hmW : m ≤ total w := by
    calc
      m = ∑ _ : Fin m, 1 := by simp
      _ ≤ total w := Finset.sum_le_sum fun i _ => hw i
  exact locking_of_repair_bounds w (by omega) hw (inner_repair_bound w hm hw)
    (fun σ i _ => external_repair_bound w hm hw σ i)

#print axioms geometry
#print axioms distance
#print axioms cluster_mass
#print axioms cross_symm
#print axioms cross_change
#print axioms incident_le
#print axioms external_repair_bound
#print axioms locking
end RankOne.LockExternal
end
