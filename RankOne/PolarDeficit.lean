import Mathlib

/-! 附录 A 第 1 步 (b)使用的 Frobenius 范数和特征值估计。 -/
noncomputable section
open Matrix
open scoped Matrix MatrixOrder BigOperators
namespace RankOne.PolarDeficit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def frobSq (A : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, (A i j)^2

/-- 附录 A 第 1 步 (b)。若 P 半正定、I−P² 半正定，则 I−P 与 P−P² 都半正定。 -/
theorem psd_contraction (P : Matrix ι ι ℝ) (hP : P.PosSemidef)
    (hgap : (1-P^2).PosSemidef) : (1-P).PosSemidef ∧ (P-P^2).PosSemidef := by
  let U : Matrix ι ι ℝ := hP.isHermitian.eigenvectorUnitary
  let e : ι → ℝ := hP.isHermitian.eigenvalues
  let D := Matrix.diagonal e
  let conj (A : Matrix ι ι ℝ) := U.conjTranspose*A*U
  have hU₁ : U.conjTranspose*U = 1 := by
    exact unitary.coe_star_mul_self hP.isHermitian.eigenvectorUnitary
  have hU₂ : U*U.conjTranspose = 1 := mul_eq_one_comm.mp hU₁
  have cone : conj 1 = 1 := by simpa [conj] using hU₁
  have cP : conj P = D := by
    simpa [conj, D, U, e, Function.comp_def] using hP.isHermitian.star_mul_self_mul_eq_diagonal
  have csub (A B : Matrix ι ι ℝ) : conj (A-B) = conj A-conj B := by dsimp [conj]; noncomm_ring
  have csq (A : Matrix ι ι ℝ) : conj (A^2) = (conj A)^2 := by
    change U.conjTranspose*A^2*U = (U.conjTranspose*A*U)^2
    calc
      _ = U.conjTranspose*A*(U*U.conjTranspose)*A*U := by rw [hU₂]; noncomm_ring
      _ = _ := by noncomm_ring
  have back (A : Matrix ι ι ℝ) (hp : (conj A).PosSemidef) : A.PosSemidef := by
    have h' := hp.mul_mul_conjTranspose_same U
    have hh : U*(conj A)*U.conjTranspose=A := by
      calc
        _ = (U*U.conjTranspose)*A*(U*U.conjTranspose) := by dsimp [conj]; noncomm_ring
        _ = A := by simp only [hU₂, one_mul, mul_one]
    rwa [hh] at h'
  have d2 : D^2 = Matrix.diagonal (fun i => (e i)^2) := by
    simp [D, pow_two, Matrix.diagonal_mul_diagonal]
  have gap : (Matrix.diagonal (fun i => 1-(e i)^2)).PosSemidef := by
    have h' : (conj (1-P^2)).PosSemidef := hgap.conjTranspose_mul_mul_same U
    rw [csub, cone, csq, cP, d2, ← Matrix.diagonal_one', Matrix.diagonal_sub] at h'
    exact h'
  have eb (i : ι) : 0 ≤ e i ∧ e i ≤ 1 := by
    have hg := Matrix.posSemidef_diagonal_iff.mp gap i
    exact ⟨hP.eigenvalues_nonneg i, by nlinarith only [hg, sq_nonneg (e i-1)]⟩
  constructor
  · apply back
    rw [csub, cone, cP, ← Matrix.diagonal_one']
    change (Matrix.diagonal (1 : ι → ℝ) - Matrix.diagonal e).PosSemidef
    rw [Matrix.diagonal_sub]
    exact Matrix.posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (eb i).2)
  · apply back
    rw [csub, csq, cP, d2]
    change (Matrix.diagonal e - Matrix.diagonal (fun i => (e i)^2)).PosSemidef
    rw [Matrix.diagonal_sub]
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    change 0 ≤ e i - (e i)^2
    nlinarith only [mul_nonneg (eb i).1 (sub_nonneg.mpr (eb i).2)]

/-- 附录 A 第 1 步 (b)。对真实正交矩阵 V，有 ‖V−I‖²_F=2tr(I−V)。 -/
theorem orthogonal_frob_identity (V : Matrix ι ι ℝ) (hV : V * V.transpose = 1) :
    frobSq (V-1) = 2*Matrix.trace (1-V) := by
  classical
  have hrow (i : ι) : ∑ j, (V i j)^2 = 1 := by
    have hi := congrArg (fun M : Matrix ι ι ℝ => M i i) hV
    simpa [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hi
  have he (i j : ι) : ((V-1) i j)^2 = (V i j)^2 + if i=j then 1-2*V i j else 0 := by
    by_cases hij : i=j <;> simp [Matrix.one_apply, hij] <;> ring
  unfold frobSq
  simp_rw [he, Finset.sum_add_distrib, hrow]
  simp [Matrix.trace, Matrix.diag, Finset.mul_sum]
  ring_nf <;> simp [Finset.sum_mul]

/-- 附录 A 第 1 步 (b)。实对称半正定矩阵的 Frobenius 范数不超过迹。 -/
theorem psd_frob_le_trace (A : Matrix ι ι ℝ) (hA : A.PosSemidef) :
    Real.sqrt (frobSq A) ≤ A.trace := by
  let Z := CFC.sqrt A
  have hZ : Z.conjTranspose = Z := ((CFC.sqrt_nonneg A).posSemidef).isHermitian
  have gram : Z*Z.conjTranspose=A := by rw [hZ]; exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  have he (i j : ι) : ∑ k, Z i k*Z j k = A i j := by
    have hi := congrArg (fun M : Matrix ι ι ℝ => M i j) gram
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hi
  have hc (i j : ι) : (A i j)^2 ≤ A i i*A j j := by
    rw [← he i j, ← he i i, ← he j j]
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · intro k _; exact mul_self_nonneg _
    · intro k _; exact mul_self_nonneg _
    · intro k _; ring
  apply Real.sqrt_le_iff.mpr
  refine ⟨hA.trace_nonneg, ?_⟩
  calc
    frobSq A ≤ ∑ i, ∑ j, A i i*A j j :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hc i j))
    _ = A.trace^2 := by
      unfold Matrix.trace
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum] <;> rfl

/-- 附录 A 第 1 步 (b)。对 [0,1] 中全部块特征值，两个 Frobenius 误差由同一非对角能量控制。 -/
theorem eigenvalue_budget (e : ι → ℝ) (he : ∀ i, e i ∈ Set.Icc (0:ℝ) 1) :
    Real.sqrt (∑ i : ι, (1-e i)^2) ≤ (∑ i : ι, (1-(e i)^2)) ∧
    2*(∑ i : ι, (1-e i)) ≤ 2*(∑ i : ι, (1-(e i)^2)) := by
  have hp (i : ι) : 0 ≤ 1-e i := sub_nonneg.mpr (he i).2
  have hi (i : ι) : 1-e i ≤ 1-(e i)^2 := by
    nlinarith only [mul_nonneg (he i).1 (hp i)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  refine ⟨le_trans ?_ hsum, mul_le_mul_of_nonneg_left hsum (by norm_num)⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨Finset.sum_nonneg (fun i _ => hp i), ?_⟩
  calc
    ∑ i, (1-e i)^2 ≤ ∑ i, (1-e i)*(∑ j : ι, (1-e j)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)) (hp i)
    _ = _ := by rw [← Finset.sum_mul, pow_two]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def block (V : Matrix (ι×κ) (ι×κ) ℝ) (i j : ι) : Matrix κ κ ℝ :=
  V.submatrix (fun a => (i,a)) (fun b => (j,b))

def offEnergy (V : Matrix (ι×κ) (ι×κ) ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, frobSq (block V i j)

/-- 附录 A 第 1 步 (b)。以全部非对角块的平方和 κ² 同时控制 R_d 的范数和 R 的范数平方。 -/
theorem block_remainder_bounds (V : Matrix (ι×κ) (ι×κ) ℝ) (hV : V*V.transpose=1)
    (hs : ∀ i, (block V i i).PosSemidef) :
    Real.sqrt (∑ i, frobSq (block V i i-1)) ≤ offEnergy V ∧
    frobSq (V-1) ≤ 2*offEnergy V := by
  classical
  let B := block V
  let E (i : ι) := ∑ j ∈ Finset.univ.erase i, frobSq (B i j)
  let q (i : ι) := (1-B i i).trace
  have rows (i : ι) : ∑ j, B i j*(B i j).conjTranspose = 1 := by
    ext a b
    have he := congrArg (fun M : Matrix (ι×κ) (ι×κ) ℝ => M (i,a) (i,b)) hV
    simpa [B, block, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Matrix.one_apply]
      using he
  have sqgap (i : ι) : 1-(B i i)^2 =
      ∑ j ∈ Finset.univ.erase i, B i j*(B i j).conjTranspose := by
    have hstar : (B i i).conjTranspose=B i i := (hs i).isHermitian
    have h := Finset.sum_erase_add (s := Finset.univ) (fun j => B i j*(B i j).conjTranspose)
      (Finset.mem_univ i)
    rw [rows] at h
    change (∑ j ∈ Finset.univ.erase i, B i j*(B i j).conjTranspose) +
      B i i*(B i i).conjTranspose = 1 at h
    rw [hstar] at h
    rw [← h, pow_two, add_sub_cancel_right]
  have hgram (C : Matrix κ κ ℝ) : (C*C.conjTranspose).trace = frobSq C := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, frobSq, pow_two]
  have per (i : ι) : (1-B i i).PosSemidef ∧ q i ≤ E i := by
    have hgap : (1-(B i i)^2).PosSemidef := by
      rw [sqgap]
      exact (Finset.sum_nonneg (fun j _ =>
        (Matrix.posSemidef_self_mul_conjTranspose (B i j)).nonneg)).posSemidef
    obtain ⟨h₁,h₂⟩ := psd_contraction _ (hs i) hgap
    refine ⟨h₁, ?_⟩
    calc
      q i ≤ (1-(B i i)^2).trace := by
        have hn := h₂.trace_nonneg
        dsimp [q]
        simp only [Matrix.trace_sub] at *
        linarith
      _ = E i := by simp only [sqgap, E, Matrix.trace_sum, hgram]
  have qp (i : ι) : 0 ≤ q i := (per i).1.trace_nonneg
  have qsum : (∑ i, q i) ≤ offEnergy V := Finset.sum_le_sum (fun i _ => (per i).2)
  have ht : Matrix.trace (1-V) = ∑ i, q i := by
    simp [q,B,block, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  refine ⟨le_trans ?_ qsum, ?_⟩
  · apply Real.sqrt_le_iff.mpr
    refine ⟨Finset.sum_nonneg (fun i _ => qp i), ?_⟩
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hreplace : frobSq (B i i-1) = frobSq (1-B i i) := by
      unfold frobSq
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [Matrix.sub_apply]
      ring
    have hf := (Real.sqrt_le_iff.mp (psd_frob_le_trace _ (per i).1)).2
    change frobSq (B i i-1) ≤ q i * ∑ j, q j
    rw [hreplace]
    apply hf.trans
    change (q i)^2 ≤ q i * ∑ j, q j
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => qp j) (Finset.mem_univ i)) (qp i)
  · rw [orthogonal_frob_identity V hV, ht]
    exact mul_le_mul_of_nonneg_left qsum (by norm_num)

#print axioms psd_contraction
#print axioms orthogonal_frob_identity
#print axioms psd_frob_le_trace
#print axioms eigenvalue_budget
#print axioms block_remainder_bounds

end RankOne.PolarDeficit
