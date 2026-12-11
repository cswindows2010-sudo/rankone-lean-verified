import RankOne.KeyData

/-! 附录 A 第 1 步 (a) (4)：利用坐标平方和直接估计三个对角权重的迹差。 -/
namespace RankOne.AppendixTraceBound
noncomputable section
open Matrix RankOne.AppendixKey
open scoped Matrix BigOperators
variable {n : ℕ}

/-- 附录 A 第 1 步 (a) (4)。Frobenius 范数的平方等于元素平方和。 -/
theorem frob_sq (A : M n) : frob A ^ 2 = ∑ i, ∑ j, (A i j)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- 附录 A 第 1 步 (a) (4)。Frobenius 范数平方等于 AAᵀ 的迹。 -/
theorem frob_sq_trace (A : M n) : frob A ^ 2 = (A*Aᵀ).trace := by
  rw [frob_sq]
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,pow_two]

/-- 附录 A 第 1 步 (a) (4)。右乘正交矩阵保持 Frobenius 范数。 -/
theorem frob_orth_mul (A Q : M n) (hq : Qᵀ*Q=1) : frob (A*Q)=frob A := by
  have hq' := Matrix.mul_eq_one_comm.mp hq
  have he : frob (A*Q)^2=frob A^2 := by
    rw [frob_sq_trace,frob_sq_trace,Matrix.transpose_mul]
    rw [show A*Q*(Qᵀ*Aᵀ)=A*(Q*Qᵀ)*Aᵀ by simp [Matrix.mul_assoc],hq',Matrix.mul_one]
  have h1 : 0 ≤ frob (A*Q) := Real.sqrt_nonneg _
  have h2 : 0 ≤ frob A := Real.sqrt_nonneg _
  calc
    _ = Real.sqrt (frob (A*Q)^2) := (Real.sqrt_sq h1).symm
    _ = Real.sqrt (frob A^2) := congrArg Real.sqrt he
    _ = _ := Real.sqrt_sq h2

/-- 附录 A 第 1 步 (a) (4)。正交矩阵的 Frobenius 范数等于维数的平方根。 -/
theorem orth_frob (Q : M n) (hq : Qᵀ*Q=1) : frob Q = Real.sqrt (3*(n:ℝ)) := by
  have hr := Matrix.mul_eq_one_comm.mp hq
  have h1 : frob Q ^ 2 = 3*(n:ℝ) := by
    rw [frob_sq_trace,hr,Matrix.trace_one]
    simp [I,mul_comm]
  rw [← h1]
  exact (Real.sqrt_sq (show 0 ≤ frob Q from Real.sqrt_nonneg _)).symm

def weight (x y : I n → ℝ) (A : M n) : M n := fun i j => x i*y j*A i j

/-- 附录 A 第 1 步 (a) (4)。对角权重有界时，加权矩阵内积受两个 Frobenius 范数控制。 -/
theorem abs_weighted_inner (x y : I n → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ i, |x i|≤a) (hy : ∀ i, |y i|≤b) (A B : M n) :
    |AppendixKey.inner (weight x y A) B| ≤ (a*b)*(frob A*frob B) := by
  have hcs : (∑ i, ∑ j, |A i j| * |B i j|) ≤ frob A*frob B := by
    simpa [frob,Fintype.sum_prod_type,sq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (I n × I n))
        (fun z => |A z.1 z.2|) (fun z => |B z.1 z.2|)
  unfold AppendixKey.inner
  calc
    _ ≤ ∑ i, ∑ j, (a*b)*(|A i j| * |B i j|) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      simp only [weight,abs_mul]
      rw [mul_assoc (|x i| * |y j|)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (hx i) (hy j) (abs_nonneg _) ha
    _ = (a*b)*(∑ i, ∑ j, |A i j| * |B i j|) := by simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcs (mul_nonneg ha hb)

/-- 附录 A 第 1 步 (a) (4)。在对角块内，RQ 与 R_d Q 的条目相同。 -/
theorem within_block (Q : Fin n → MatrixBridge.O3) (R : M n) (i j : I n) (hij : i.1=j.1) :
    (R*AppendixBlock.pack Q) i j = (diagPart R*AppendixBlock.pack Q) i j := by
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : i.1=k.1
  · simp [diagPart,h]
  · have hk : k.1 ≠ j.1 := fun he => h (hij.trans he.symm)
    simp [AppendixBlock.pack,hk]

/-- 附录 A 第 1 步 (a) (4)。迹差恰好分解成只看 R_d 的一次项和 R 的二次项。 -/
theorem trace_variation (x y : I n → ℝ) (Q : Fin n → MatrixBridge.O3) (V : M n) :
    trd x y (V*AppendixBlock.pack Q)-trd x y (AppendixBlock.pack Q) =
    2*AppendixKey.inner (weight x y (AppendixBlock.pack Q)) (diagPart (V-1)*AppendixBlock.pack Q)+
    AppendixKey.inner (weight x y ((V-1)*AppendixBlock.pack Q)) ((V-1)*AppendixBlock.pack Q) := by
  let Q' := AppendixBlock.pack Q
  let R := V-1
  have he : V*Q' = Q'+R*Q' := by simp [R,sub_mul]
  change trd x y (V*Q')-trd x y Q' = _
  rw [he]
  simp only [trd_entries,AppendixKey.inner,weight,Matrix.add_apply,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i.1=j.1
  · have hr := within_block Q R i j h
    change x i*y j*(Q' i j+(R*Q') i j)^2 - x i*y j*(Q' i j)^2 =
      2*(x i*y j*Q' i j*(diagPart R*Q') i j)+x i*y j*(R*Q') i j*(R*Q') i j
    change (R*Q') i j=(diagPart R*Q') i j at hr
    rw [← hr]
    ring
  · have hz : Q' i j = 0 := by simp [Q',AppendixBlock.pack,h]
    change x i*y j*(Q' i j+(R*Q') i j)^2 - x i*y j*(Q' i j)^2 =
      2*(x i*y j*Q' i j*(diagPart R*Q') i j)+x i*y j*(R*Q') i j*(R*Q') i j
    rw [hz]; ring

/-- 附录 A 第 1 步 (a) (4)。只用维数和对角权重上界，证明三组实际迹差共用的范数不等式。 -/
theorem trace_variation_bound (x y : I n → ℝ) (L a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : ∀ i, |x i|≤a) (hy : ∀ i, |y i|≤b)
    (hL : 2*Real.sqrt (3*(n:ℝ)) ≤ L) (Q : Fin n → MatrixBridge.O3) (V : M n) :
    |trd x y (V*AppendixBlock.pack Q)-trd x y (AppendixBlock.pack Q)| ≤
      (a*b)*(L*frob (diagPart (V-1))+frob (V-1)^2) := by
  let Q' := AppendixBlock.pack Q
  let R := V-1
  have hq : Q'ᵀ*Q'=1 := AppendixBlock.pack_orthogonal Q
  have h1 := abs_weighted_inner x y ha hb hx hy Q' (diagPart R*Q')
  have h2 := abs_weighted_inner x y ha hb hx hy (R*Q') (R*Q')
  rw [frob_orth_mul _ _ hq,orth_frob _ hq] at h1
  rw [frob_orth_mul _ _ hq] at h2
  rw [trace_variation]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have h3 : (2*Real.sqrt (3*(n:ℝ)))*(a*b*frob (diagPart R)) ≤ L*(a*b*frob (diagPart R)) :=
    mul_le_mul_of_nonneg_right hL
      (mul_nonneg (mul_nonneg ha hb) (Real.sqrt_nonneg _ : 0 ≤ frob (diagPart R)))
  change 2 * |AppendixKey.inner (weight x y Q') (diagPart R*Q')| + |AppendixKey.inner (weight x y (R*Q')) (R*Q')| ≤
    (a*b)*(L*frob (diagPart R) + frob R^2)
  nlinarith only [h1,h2,h3]

/-- 附录 A 第 1 步 (a) (4)。分别代入原稿的 (D,B)、(A,D)、(A,B)，得到三个精确的迹差界。 -/
theorem three_traces (t u : Fin n → ℝ) (L : ℝ) (hL : 16 ≤ L) (hn : 3*(n:ℝ) ≤ L)
    (ht : ∀ i, |t i| ≤ L) (hu : ∀ i, 0 ≤ u i) (hub : ∀ i, u i ≤ L)
    (Q : Fin n → MatrixBridge.O3) (V : M n) :
    let B := L*frob (diagPart (V-1))+frob (V-1)^2
    |trd (d t) db (V*AppendixBlock.pack Q)-trd (d t) db (AppendixBlock.pack Q)| ≤ 2*L*B ∧
    |trd (da u) (d t) (V*AppendixBlock.pack Q)-trd (da u) (d t) (AppendixBlock.pack Q)| ≤
      2*L^2*B ∧
    |trd (da u) db (V*AppendixBlock.pack Q)-trd (da u) db (AppendixBlock.pack Q)| ≤ 4*L*B := by
  have hL0 : 0 ≤ L := by linarith
  have hroot : 2*Real.sqrt (3*(n:ℝ)) ≤ L := by
    have hs := Real.sq_sqrt (show 0 ≤ 3*(n:ℝ) by positivity)
    apply (sq_le_sq₀ (by positivity) hL0).mp
    nlinarith only [hs,hn,mul_nonneg (show 0 ≤ L-4 by linarith) hL0]
  have hx (p : I n) : |d t p| ≤ L := ht p.1
  have hb (p : I n) : |db p| ≤ 2 := by
    rw [db,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.2.val)]
    exact_mod_cast (show p.2.val ≤ 2 by omega)
  have ha (p : I n) : |da u p| ≤ 2*L := by
    rw [da,abs_mul,abs_of_nonneg (hu p.1),mul_comm (2:ℝ) L]
    exact mul_le_mul (hub p.1) (hb p) (abs_nonneg _) hL0
  have B1 := trace_variation_bound (d t) (db (n:=n)) L L 2 hL0 (by norm_num) hx hb hroot Q V
  have B2 := trace_variation_bound (da u) (d t) L (2*L) L (by positivity) hL0 ha hx hroot Q V
  have B3 := trace_variation_bound (da u) (db (n:=n)) L (2*L) 2 (by positivity) (by norm_num)
    ha hb hroot Q V
  exact ⟨by convert B1 using 1 <;> ring,by convert B2 using 1 <;> ring,
    by convert B3 using 1 <;> ring⟩

#print axioms frob_sq
#print axioms frob_sq_trace
#print axioms frob_orth_mul
#print axioms orth_frob
#print axioms abs_weighted_inner
#print axioms within_block
#print axioms trace_variation
#print axioms trace_variation_bound
#print axioms three_traces
end
end RankOne.AppendixTraceBound
