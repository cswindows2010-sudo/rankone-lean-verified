import RankOne.CayleyBounds
import RankOne.AppendixData

/-! 附录 A 第 1 步 (c)中的实际斜对称扰动与可行上界。 -/
namespace RankOne.AppendixCayley

open Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius
noncomputable section
variable {n : ℕ}

/-- 附录 A，式 S。保留由各真实 G 块和位置差产生的反对称扰动。 -/
def step (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3) :
    Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℝ :=
  fun p q => if p.1=q.1 then 0 else
    -(AppendixError.G t u T Q p.1 q.1 p.2 q.2)/(T^2*(t p.1-t q.1)^2)

/-- 附录 A，式 S。实际的 S 是斜对称矩阵。 -/
theorem step_skew (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3) :
    (step t u T Q)ᵀ = -step t u T Q := by
  ext p q
  by_cases h : p.1=q.1
  · simp only [Matrix.transpose_apply,Matrix.neg_apply,step,if_pos h,if_pos h.symm,neg_zero]
  · have hs : (t q.1-t p.1)^2 = (t p.1-t q.1)^2 := by ring
    simp only [Matrix.transpose_apply,Matrix.neg_apply,step,if_neg h,if_neg (Ne.symm h),AppendixError.G,hs]
    <;> ring

/-- 附录 A 第 1 步 (c)。粗略条目界给出整个方阵的 Frobenius 范数界。 -/
private theorem norm_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ℝ) (hb : 0 ≤ b) (h : ∀ i j, |A i j| ≤ b) :
    ‖A‖ ≤ (Fintype.card ι : ℝ) * b := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) (by positivity)
  rw [← CayleyBounds.sum_sq]
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, b^2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
    _ = _ := by simp [nsmul_eq_mul] <;> ring

/-- 附录 A 第 1 步 (a)、(c)。实际线性系数 a 和旋转后的 Qb 的每个坐标绝对值都不超过 L。 -/
theorem coefficient_bounds (t u : Fin n → ℝ) (L T : ℝ) (Q : Fin n → MatrixBridge.O3)
    (hL : 16 ≤ L) (hn : 3*(n:ℝ) ≤ L) (hT : L^20 ≤ T)
    (hu : ∀ i, 0 ≤ u i) (huL : ∀ i, u i ≤ L)
    (hsep : ∀ i j, i≠j → |t i-t j|⁻¹ ≤ L) :
    (∀ i r, |Spectrum.a t u T (i,r)| ≤ L) ∧
      (∀ i r, |((AppendixBlock.pack Q).mulVec (Spectrum.b u)) (i,r)| ≤ L) := by
  classical
  have hLp : 0<L := by linarith
  have hL1 : 1≤L := by linarith
  have hTp : 0<T := (pow_pos hLp _).trans_le hT
  have hT2 : 0<T^2 := sq_pos_of_pos hTp
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hn' : (n:ℝ)≤L := by linarith
  have hs (i j : Fin n) : ((t i-t j)^2)⁻¹ ≤ L^2 := by
    by_cases h : i=j
    · subst j; simp [sq_nonneg]
    · simpa only [inv_pow,sq_abs] using
        pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) (hsep i j h) 2
  have ha (i : Fin n) (r : Fin 3) : |Spectrum.a t u T (i,r)| ≤ L := by
    by_cases hr : r=0
    · have hrow : (∑ j ∈ Finset.univ.erase i, u j/(t i-t j)^2) ≤ L^4 := calc
        _ ≤ ∑ j : Fin n, u j/(t i-t j)^2 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) (fun j _ _ => div_nonneg (hu j) (sq_nonneg _))
        _ ≤ ∑ _j : Fin n, L^3 := Finset.sum_le_sum fun j _ => by
          rw [div_eq_mul_inv]
          calc
            _ ≤ L*L^2 := mul_le_mul (huL j) (hs i j) (inv_nonneg.mpr (sq_nonneg _)) hLp.le
            _ = _ := by ring
        _ = (n:ℝ)*L^3 := by simp [nsmul_eq_mul]
        _ ≤ L^4 := by nlinarith only [mul_le_mul_of_nonneg_right hn' (show 0≤L^3 by positivity)]
      have ht4 : L^4 ≤ T^2 := by
        have h2 : L^2 ≤ T := (pow_le_pow_right₀ hL1 (by norm_num : 2≤20)).trans hT
        simpa [← pow_mul] using pow_le_pow_left₀ (sq_nonneg L) h2 2
      have hnon : 0 ≤ ∑ j ∈ Finset.univ.erase i, u j/(t i-t j)^2 :=
        Finset.sum_nonneg fun j _ => div_nonneg (hu j) (sq_nonneg _)
      have hpos : 0 ≤ 3/T^2 := by positivity
      have hcoef := mul_le_mul_of_nonneg_left (hrow.trans ht4) hpos
      rw [div_mul_cancel₀ _ (ne_of_gt hT2)] at hcoef
      simp only [Spectrum.a, if_pos hr]
      rw [abs_of_nonneg (by positivity)]
      linarith
    · simp [Spectrum.a,hr,hLp.le]
  have hb (i : Fin n) (r : Fin 3) : |((AppendixBlock.pack Q).mulVec (Spectrum.b u)) (i,r)| ≤ L := by
    rw [AppendixBlock.packed_mulVec,abs_mul,abs_of_nonneg (hu i)]
    have horth := (Q i).2
    have hcol : ∑ j, ((Q i).1 j 0)^2 = 1 := by
      simpa only [Template.Orthogonal,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,pow_two]
        using congrArg (fun M : Template.M3 => M 0 0) horth
    have hsq : ((Q i).1 r 0)^2 ≤ 1 := calc
      _ ≤ ∑ j, ((Q i).1 j 0)^2 := Finset.single_le_sum (fun j _ => sq_nonneg ((Q i).1 j 0)) (Finset.mem_univ r)
      _ = 1 := hcol
    have hentry : |(Q i).1 r 0| ≤ 1 := le_of_pow_le_pow_left₀
      (by norm_num : (2:ℕ)≠0) (by norm_num) (by simpa only [sq_abs,one_pow] using hsq)
    exact (mul_le_mul_of_nonneg_right hentry (hu i)).trans (by simpa using huL i)
  exact ⟨ha,hb⟩

/-- 附录 A 第 1 步 (c)。按每个块的首向量估计，数据界保证 ‖S‖F≤L⁶/T²。 -/
theorem step_norm (t u : Fin n → ℝ) (L T : ℝ) (Q : Fin n → MatrixBridge.O3)
    (hL : 16 ≤ L) (hn : 3*(n:ℝ) ≤ L) (hT : L^20 ≤ T)
    (hu : ∀ i, 0 ≤ u i) (huL : ∀ i, u i ≤ L)
    (hsep : ∀ i j, i≠j → |t i-t j|⁻¹ ≤ L) :
    ‖step t u T Q‖ ≤ L^6/T^2 := by
  obtain ⟨ha,hb⟩ := coefficient_bounds t u L T Q hL hn hT hu huL hsep
  have hLp : 0<L := by linarith
  have hTp : 0<T := (pow_pos hLp _).trans_le hT
  have hT2 : 0<T^2 := sq_pos_of_pos hTp
  have hs (i j : Fin n) (h : i≠j) : ((t i-t j)^2)⁻¹ ≤ L^2 := by
    simpa only [inv_pow,sq_abs] using
      pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) (hsep i j h) 2
  have hg (i j : Fin n) (r s : Fin 3) : |AppendixError.G t u T Q i j r s| ≤ 2*L^2 := by
    unfold AppendixError.G
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ L*L+L*L := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul (ha i r) (hb j s) (abs_nonneg _) hLp.le)
          (mul_le_mul (hb i r) (ha j s) (abs_nonneg _) hLp.le)
      _ = _ := by ring
  have he (p q : Fin n × Fin 3) : |step t u T Q p q| ≤ L^5/T^2 := by
    by_cases hpq : p.1=q.1
    · simp [step,hpq,show 0 ≤ L^5/T^2 by positivity]
    have habs : |T^2| = T^2 := abs_of_nonneg (sq_nonneg T)
    have hgapAbs : |(t p.1-t q.1)^2| = (t p.1-t q.1)^2 := abs_of_nonneg (sq_nonneg _)
    have hcoef : (2*L^2)*L^2 ≤ L^5 := by
      have htwo : 2 ≤ L := by linarith
      have hh := mul_le_mul_of_nonneg_right htwo (sq_nonneg (L^2))
      nlinarith only [hh]
    simp only [step,if_neg hpq,abs_div,abs_neg,abs_mul,habs,hgapAbs]
    calc
      _ = (|AppendixError.G t u T Q p.1 q.1 p.2 q.2| * ((t p.1-t q.1)^2)⁻¹)/T^2 := by
        simp only [div_eq_mul_inv,_root_.mul_inv_rev]; ring
      _ ≤ ((2*L^2)*L^2)/T^2 := div_le_div_of_nonneg_right
        (mul_le_mul (hg ..) (hs p.1 q.1 hpq) (inv_nonneg.mpr (sq_nonneg _)) (by positivity)) hT2.le
      _ ≤ _ := div_le_div_of_nonneg_right hcoef hT2.le
  have hcard : (Fintype.card (Fin n × Fin 3) : ℝ) ≤ L := by
    simpa [Fintype.card_prod, mul_comm] using hn
  calc
    _ ≤ (Fintype.card (Fin n × Fin 3) : ℝ)*(L^5/T^2) := norm_of_entries _ _ (by positivity) he
    _ ≤ L*(L^5/T^2) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- 附录 A 第 1 步 (c)。将实际数据产生的 Cayley 矩阵作用到块正交点，获得可行矩阵。 -/
def candidate (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3) : AppendixError.Feasible n := by
  let S := step t u T Q
  have hS : Sᵀ = -S := step_skew t u T Q
  have hX : ((1/2:ℝ) • S)ᵀ = -((1/2:ℝ) • S) := by simp [Matrix.transpose_smul,hS]
  have hV : (CayleyBounds.rotation S)ᵀ * CayleyBounds.rotation S = 1 := Appendix.cayley_orthogonal _ hX
  refine ⟨CayleyBounds.rotation S * AppendixBlock.pack Q, ?_⟩
  calc
    _ = (AppendixBlock.pack Q)ᵀ*((CayleyBounds.rotation S)ᵀ*CayleyBounds.rotation S)*AppendixBlock.pack Q := by
      simp [Matrix.transpose_mul,mul_assoc]
    _ = 1 := by rw [hV,mul_one]; exact AppendixBlock.pack_orthogonal _

#print axioms step_skew
#print axioms coefficient_bounds
#print axioms step_norm
#print axioms candidate

end
end RankOne.AppendixCayley
