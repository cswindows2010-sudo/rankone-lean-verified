import Mathlib

/-!
# §4 三阶模板

下界的证明只用正交矩阵的行、列内积，避开奇异值分解。坐标从零开始。
-/

namespace RankOne.Template

open Matrix

abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

def Orthogonal (Q : M3) : Prop := Q.transpose * Q = 1

noncomputable def C : M3 := Matrix.diagonal ![0, 1, 2]

noncomputable def phi (Q : M3) : ℝ :=
  Matrix.trace (C * Q * C * Q.transpose) + 4 * Q 0 0

noncomputable def v (Q : M3) : ℝ := 4 * Q 0 0 + 3

noncomputable def Qminus : M3 := !![-1, 0, 0; 0, 0, 1; 0, 1, 0]

noncomputable def Qplus : M3 :=
  !![-1/2, 0, -Real.sqrt 3 / 2; 0, 1, 0; Real.sqrt 3 / 2, 0, -1/2]

/-- §4.3，引理 4.1 的迹展开。右下四个元素的平方系数分别是 1、2、2、4。 -/
theorem phi_entries (Q : M3) :
    phi Q = Q 1 1 ^ 2 + 2 * Q 1 2 ^ 2 + 2 * Q 2 1 ^ 2 +
      4 * Q 2 2 ^ 2 + 4 * Q 0 0 := by
  simp [phi, C, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal,
    Matrix.transpose_apply, Fin.sum_univ_succ] <;> ring

/-- §4.3，引理 4.1(ii)。文中两个显式矩阵都正交，势为零，并分别编码负号和正号。 -/
theorem template_endpoints :
    Orthogonal Qminus ∧ Orthogonal Qplus ∧ phi Qminus = 0 ∧ phi Qplus = 0 ∧
      v Qminus = -1 ∧ v Qplus = 1 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  constructor
  · unfold Orthogonal
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Qminus, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Fin.sum_univ_succ]
  constructor
  · unfold Orthogonal
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Qplus, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Fin.sum_univ_succ] <;> nlinarith only [hs]
  rw [phi_entries, phi_entries]
  change (0:ℝ)^2+2*1^2+2*1^2+4*0^2+4*(-1)=0 ∧
    (1:ℝ)^2+2*0^2+2*0^2+4*(-1/2)^2+4*(-1/2)=0 ∧
    4*(-1:ℝ)+3 = -1 ∧ 4*(-1/2:ℝ)+3 = 1
  norm_num

/-- §4.3，引理 4.1(i) 的平方比较。当右端非负时，平方上界推出原数的上界。 -/
private theorem le_of_square_bound {r t : ℝ} (ht : 0 ≤ t) (h : r^2 ≤ t^2) :
    r ≤ t := by
  by_contra! hb
  have hp := mul_pos (sub_pos.mpr hb) (show 0 < r + t by linarith)
  nlinarith only [h, hp]

/-- §4.3，引理 4.1(i) 的二维代数估计。右下块奇异值为 1、y 且 y≤1/2 时的迹下界。 -/
private theorem weighted_lower {a b c d y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1/2)
    (ha : a^2 ≤ 1) (hs : a^2+b^2+c^2+d^2 = 1+y^2)
    (hdet : a*d-b*c = y ∨ a*d-b*c = -y) :
    1 + 4*y^2 ≤ a^2 + 2*b^2 + 2*c^2 + 4*d^2 := by
  have close (s t : ℝ) (h : s^2+t^2 = (1-y)^2) : |s| ≤ 1-y :=
    le_of_square_bound (by linarith) (by nlinarith only [h, sq_abs s, sq_nonneg t])
  have hdiag : |a| ≤ 1-y+|d| := by
    rcases hdet with hd | hd
    · have h := close (a-d) (b+c) (by nlinarith only [hd, hs])
      calc
        |a| = |(a-d)+d| := by rw [sub_add_cancel]
        _ ≤ |a-d|+|d| := abs_add_le _ _
        _ ≤ _ := by linarith
    · have h := close (a+d) (b-c) (by nlinarith only [hd, hs])
      calc
        |a| = |(a+d)+(-d)| := by congr 1 <;> ring
        _ ≤ |a+d|+|-d| := abs_add_le _ _
        _ ≤ _ := by rw [abs_neg]; linarith
  by_cases hd : |d| ≤ y
  · have hp := mul_nonneg (sub_nonneg.mpr hdiag)
      (show 0 ≤ 1-y+|d|+|a| by linarith [abs_nonneg d, abs_nonneg a])
    have hf := mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 2-3*y-|d| by linarith)
    nlinarith only [hs, hp, hf, sq_abs a, sq_abs d]
  · have hp := mul_nonneg (show 0 ≤ |d|-y by linarith)
      (show 0 ≤ |d|+y by linarith [abs_nonneg d])
    nlinarith only [hs, hp, ha, sq_abs d]

/-- §4.3，引理 4.1(i) 的坐标形式。四个行列内积恒等式推出原文的距离平方界。 -/
private theorem coordinate_bound {x u w a b c d : ℝ}
    (hr : x^2+u^2+w^2 = 1) (hc₁ : u^2+a^2+c^2 = 1)
    (hc₂ : w^2+b^2+d^2 = 1) (hc₃ : u*w+a*b+c*d = 0) :
    (Metric.infDist (4*x+3) (Set.Icc (-1 : ℝ) 1))^2 / 16 ≤
      a^2+2*b^2+2*c^2+4*d^2+4*x := by
  have hs : a^2+b^2+c^2+d^2 = 1+x^2 := by linarith
  have hdet : (a*d-b*c)^2 = x^2 := by
    calc
      (a*d-b*c)^2 = (a^2+c^2)*(b^2+d^2)-(a*b+c*d)^2 := by ring
      _ = (1-u^2)*(1-w^2)-(-u*w)^2 := by
        rw [show a^2+c^2=1-u^2 by linarith, show b^2+d^2=1-w^2 by linarith,
          show a*b+c*d= -u*w by linarith]
      _ = x^2 := by nlinarith only [hr]
  have hor : a*d-b*c = x ∨ a*d-b*c = -x := by
    have h : ((a*d-b*c)-x)*((a*d-b*c)+x)=0 := by nlinarith only [hdet]
    rcases mul_eq_zero.mp h with h | h
    · left; linarith
    · right; linarith
  by_cases hleft : x ≤ -1/2
  · have hx : -1 ≤ x := by
      nlinarith only [hr, sq_nonneg u, sq_nonneg w, sq_nonneg (x+1)]
    have hmem : 4*x+3 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [Metric.infDist_zero_of_mem hmem]
    rcases hor with h | h
    · nlinarith only [h, sq_nonneg (a+2*d), sq_nonneg (b-c)]
    · nlinarith only [h, sq_nonneg (a-2*d), sq_nonneg (b+c)]
  · have hdist : Metric.infDist (4*x+3) (Set.Icc (-1 : ℝ) 1) ≤ 4*x+2 := by
      have h := Metric.infDist_le_dist_of_mem (x := 4*x+3)
        (show (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 from ⟨by norm_num, le_rfl⟩)
      rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ 4*x+3-1)] at h
      linarith
    have hd0 : 0 ≤ Metric.infDist (4*x+3) (Set.Icc (-1 : ℝ) 1) := Metric.infDist_nonneg
    have hp := mul_nonneg (sub_nonneg.mpr hdist) (add_nonneg (by linarith : 0 ≤ 4*x+2) hd0)
    by_cases hx : 0 ≤ x
    · nlinarith only [hs, hp, hx, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    · have hw := weighted_lower (a := a) (b := b) (c := c) (d := d) (y := -x)
          (by linarith) (by linarith) (by nlinarith only [hc₁, sq_nonneg u, sq_nonneg c])
          (by nlinarith only [hs]) (by simpa using hor.symm)
      nlinarith only [hw, hp, sq_nonneg (2*x+1)]

/-- §4.3，引理 4.1(i)。任意三阶实正交矩阵的势至少是编码值到闭区间距离平方的十六分之一。 -/
theorem template_distance_bound (Q : M3) (hQ : Orthogonal Q) :
    (Metric.infDist (v Q) (Set.Icc (-1 : ℝ) 1))^2 / 16 ≤ phi Q := by
  have hcol : Q.transpose * Q = 1 := hQ
  have hrow : Q * Q.transpose = 1 := mul_eq_one_comm.mp hcol
  rw [phi_entries]
  apply coordinate_bound (u := Q 0 1) (w := Q 0 2) (x := Q 0 0)
  all_goals
    first
    | have h := congrArg (fun M : M3 => M 0 0) hrow
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Matrix.one_apply,
        pow_two, add_assoc] using h
    | have h := congrArg (fun M : M3 => M 1 1) hcol
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Matrix.one_apply,
        pow_two, add_assoc] using h
    | have h := congrArg (fun M : M3 => M 2 2) hcol
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Matrix.one_apply,
        pow_two, add_assoc] using h
    | have h := congrArg (fun M : M3 => M 1 2) hcol
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Matrix.one_apply,
        pow_two, add_assoc] using h

/-- §4.3，编码值范围。三阶正交矩阵的左上角属于闭单位区间，所以编码值的绝对值至多为 7。 -/
theorem abs_v_le (Q : M3) (hQ : Orthogonal Q) : |v Q| ≤ 7 := by
  have he := congrArg (fun M : M3 => M 0 0) hQ
  change (fun M : M3 => M 0 0) (Q.transpose * Q) = (fun M : M3 => M 0 0) 1 at he
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] at he
  have hx : Q 0 0 ^ 2 ≤ 1 := by nlinarith only [he, sq_nonneg (Q 1 0), sq_nonneg (Q 2 0)]
  have hu := le_of_square_bound (r := Q 0 0) (t := 1) (by norm_num) (by simpa using hx)
  have hl := le_of_square_bound (r := -Q 0 0) (t := 1) (by norm_num) (by simpa using hx)
  rw [v, abs_le]
  constructor <;> linarith

/-- §4、§4.3，截断与距离。到闭单位区间的距离等于实数与其截断值之差的绝对值。 -/
theorem dist_eq_abs_sub_clamp (x : ℝ) :
    Metric.infDist x (Set.Icc (-1 : ℝ) 1) = |x-max (-1) (min 1 x)| := by
  let z : ℝ := max (-1) (min 1 x)
  have hmem : z ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  change Metric.infDist x (Set.Icc (-1 : ℝ) 1) = |x-z|
  apply le_antisymm
  · simpa only [Real.dist_eq] using Metric.infDist_le_dist_of_mem (x := x) hmem
  · apply (Metric.le_infDist ⟨z, hmem⟩).mpr
    intro y hy
    obtain ⟨hyl, hyu⟩ := hy
    rw [Real.dist_eq]
    dsimp [z]
    by_cases hl : x ≤ -1
    · rw [min_eq_right (show x ≤ 1 by linarith), max_eq_left hl,
        abs_of_nonpos (show x-(-1) ≤ 0 by linarith),
        abs_of_nonpos (show x-y ≤ 0 by linarith)]
      linarith
    · by_cases hu : x ≤ 1
      · rw [min_eq_right hu, max_eq_right (show -1 ≤ x by linarith), sub_self, abs_zero]
        exact abs_nonneg _
      · rw [min_eq_left (show 1 ≤ x by linarith), max_eq_right (show (-1:ℝ) ≤ 1 by norm_num),
          abs_of_nonneg (show 0 ≤ x-1 by linarith), abs_of_nonneg (show 0 ≤ x-y by linarith)]
        linarith

#print axioms phi_entries
#print axioms template_endpoints
#print axioms template_distance_bound
#print axioms abs_v_le
#print axioms dist_eq_abs_sub_clamp

end RankOne.Template
