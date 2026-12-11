import RankOne.KeyData
import RankOne.Appendix

/-! 附录 A 第 1 步 (a)。所有求和使用原矩阵的标量坐标，先分出迹项，再处理正交约束产生的二次余项。 -/
namespace RankOne.AppendixKey
noncomputable section
open Matrix
open scoped Matrix BigOperators

variable {n : ℕ}
/-- 附录 A 第 1 步 (a) (1)(4)。具体的 H,K 给出主迹项及原文三项系数为 T、−T、1 的余迹。 -/
theorem objective_terms (t u : Fin n → ℝ) (T : ℝ) (V : M n) :
    AppendixError.objective t u T V =
    -(T^2)*trd (d t) (d t) V+traceRest t u T V+
      2*(Spectrum.a t u T ⬝ᵥ (V *ᵥ Spectrum.b u)) := by
  change trd (Spectrum.hDiag t u T) (Spectrum.kDiag t T) V + _ = _
  unfold traceRest
  simp only [trd_entries,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply congrArg (fun x : ℝ => x+2*(Spectrum.a t u T ⬝ᵥ (V *ᵥ Spectrum.b u)))
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Spectrum.hDiag,Spectrum.kDiag,d,db,da]
  ring

/-- 附录 A 第 1 步 (a) (1)。块标量 D 与具体拼成的块正交矩阵 Q 可交换。 -/
theorem pack_comm (t : Fin n → ℝ) (Q : Fin n → MatrixBridge.O3) :
    AppendixBlock.pack Q * diagonal (d t) = diagonal (d t) * AppendixBlock.pack Q := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : i.1=j.1 <;> simp [d,AppendixBlock.pack,h,mul_comm]

/-- 附录 A 第 1 步 (a) (1)。在 Y=VQ 中，具体主迹差乘 −T² 恰等于 pen(V−I)。 -/
theorem main_penalty (t : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3)
    (V : M n) (hV : Vᵀ*V=1) :
    -(T^2)*(trd (d t) (d t) (V*AppendixBlock.pack Q)-trd (d t) (d t) (AppendixBlock.pack Q)) =
    pen t T (V-1) := by
  let D := diagonal (d t)
  let Q' := AppendixBlock.pack Q
  have hq : Q'*Q'ᵀ=1 := Matrix.mul_eq_one_comm.mp (AppendixBlock.pack_orthogonal Q)
  have hc : Q'*D*Q'ᵀ = D := by rw [pack_comm,Matrix.mul_assoc,hq,Matrix.mul_one]
  have h1 : trd (d t) (d t) (V*Q') = trd (d t) (d t) V := by
    change (D*(V*Q')*D*(V*Q')ᵀ).trace = _
    rw [show D*(V*Q')*D*(V*Q')ᵀ = D*V*(Q'*D*Q'ᵀ)*Vᵀ by
      simp [Matrix.transpose_mul,Matrix.mul_assoc],hc]
    rfl
  have h2 : trd (d t) (d t) Q' = (D^2).trace := by
    change (D*Q'*D*Q'ᵀ).trace = _
    rw [show D*Q'*D*Q'ᵀ=D*(Q'*D*Q'ᵀ) by simp [Matrix.mul_assoc],hc,pow_two]
  change -(T^2)*(trd _ _ (V*Q')-trd _ _ Q') = _
  rw [h1,h2]
  have hp := Appendix.diagonal_trace_penalty (d t) V hV
  change (D^2).trace-trd (d t) (d t) V = _ at hp
  rw [show -(T^2)*(trd (d t) (d t) V - (D^2).trace) =
    T^2*((D^2).trace-trd (d t) (d t) V) by ring,hp]
  unfold pen
  rw [← mul_assoc]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i=j
  · subst j; simp [d]
  · simp [d,Matrix.sub_apply,Matrix.one_apply,hij]
    <;> ring

/-- 附录 A 第 1 步 (a) (2)。正交约束诱导的精确恒等式 R+Rᵀ=−RRᵀ。 -/
theorem tangent_identity (V : M n) (hV : Vᵀ*V=1) :
    (V-1)+(V-1)ᵀ = -((V-1)*(V-1)ᵀ) := by
  have hr := Matrix.mul_eq_one_comm.mp hV
  simp only [Matrix.transpose_sub,Matrix.transpose_one,sub_mul,mul_sub,one_mul,mul_one,hr]
  abel

/-- 附录 A 第 1 步 (a) (2)。aᵀRc 的标量展开。 -/
theorem bilinear_entries (a c : I n → ℝ) (R : M n) :
    a ⬝ᵥ (R *ᵥ c) = ∑ i, ∑ j, a i*R i j*c j := by
  simp [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

/-- 附录 A 第 1 步 (a) (2)。一次变化等于反对称梯度的内积减去正交性引入的二次项。 -/
theorem linear_identity (a c : I n → ℝ) (V : M n) (hV : Vᵀ*V=1) :
    2*(a ⬝ᵥ ((V-1) *ᵥ c)) =
      inner (fun i j => a i*c j-c i*a j) (V-1) - a ⬝ᵥ (((V-1)*(V-1)ᵀ) *ᵥ c) := by
  let R := V-1
  have point (i j : I n) : R i j+R j i = -(R*Rᵀ) i j :=
    congrArg (fun A : M n => A i j) (tangent_identity V hV)
  have swap : (∑ i, ∑ j, c i*a j*R i j) = ∑ i, ∑ j, c j*a i*R j i := Finset.sum_comm
  change 2*(a ⬝ᵥ (R *ᵥ c)) = inner _ R - a ⬝ᵥ ((R*Rᵀ) *ᵥ c)
  simp only [bilinear_entries,inner,sub_mul,Finset.sum_sub_distrib,swap,Finset.mul_sum]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := congrArg (fun x : ℝ => x*(a i*c j)) (point i j)
  nlinarith only [h]

/-- 附录 A 第 1 步 (a) (3)。非对角块按 S 配方，对角块的梯度留在余项中。 -/
theorem square_identity (t u : Fin n → ℝ) (T : ℝ) (hT : T ≠ 0)
    (ht : Function.Injective t) (Q : Fin n → MatrixBridge.O3) (R : M n) :
    pen t T (R - S t u T Q) + innerDiag (grad t u T Q) R =
    pen t T R + inner (grad t u T Q) R + pen t T (S t u T Q) := by
  simp only [pen,inner,innerDiag,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : p.1=q.1
  · simp [S,Matrix.sub_apply,h]
  · have hn : t p.1-t q.1 ≠ 0 := sub_ne_zero.mpr (fun he => h (ht he))
    simp only [S,Matrix.sub_apply,if_neg h]
    field_simp [hn,hT] <;> ring

def omega (t u : Fin n → ℝ) (T : ℝ) (Q : Fin n → MatrixBridge.O3) (V : M n) :=
  let R := V-1
  let Q' := AppendixBlock.pack Q
  innerDiag (grad t u T Q) R -
    (Spectrum.a t u T ⬝ᵥ ((R*Rᵀ) *ᵥ (Q' *ᵥ Spectrum.b u))) +
    (traceRest t u T (V*Q')-traceRest t u T Q')

/-- 附录 A，式 (A.1) 的精确等式。由实际 H,K,a,b、块正交 Q 和正交 V 导出完整配方。 -/
theorem key_identity (t u : Fin n → ℝ) (T : ℝ) (hT : T ≠ 0)
    (ht : Function.Injective t) (Q : Fin n → MatrixBridge.O3) (V : M n) (hV : Vᵀ*V=1) :
    AppendixError.objective t u T (V*AppendixBlock.pack Q) -
      AppendixError.objective t u T (AppendixBlock.pack Q) + pen t T (S t u T Q) =
      pen t T ((V-1)-S t u T Q) + omega t u T Q V := by
  let a := Spectrum.a t u T
  let b := Spectrum.b u
  let Q' := AppendixBlock.pack Q
  let R := V-1
  let c := Q' *ᵥ b
  have hv : R *ᵥ c = (V*Q') *ᵥ b - Q' *ᵥ b := by
    change (V-1) *ᵥ (Q' *ᵥ b) = _
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec]
  have hd := congrArg (fun v : I n → ℝ => a ⬝ᵥ v) hv
  change a ⬝ᵥ (R *ᵥ c) = a ⬝ᵥ ((V*Q') *ᵥ b - Q' *ᵥ b) at hd
  rw [dotProduct_sub] at hd
  have hg : grad t u T Q = (fun i j => a i*c j-c i*a j) := rfl
  have hl := linear_identity a c V hV
  change 2*(a ⬝ᵥ (R *ᵥ c)) = inner _ R - a ⬝ᵥ ((R*Rᵀ) *ᵥ c) at hl
  rw [← hg,hd] at hl
  have hm := main_penalty t T Q V hV
  have hs := square_identity t u T hT ht Q R
  rw [objective_terms,objective_terms]
  change -(T^2)*trd _ _ (V*Q')+traceRest t u T (V*Q')+2*(a ⬝ᵥ ((V*Q') *ᵥ b)) -
    (-(T^2)*trd _ _ Q'+traceRest t u T Q'+2*(a ⬝ᵥ (Q' *ᵥ b))) + pen t T (S t u T Q) =
    pen t T (R-S t u T Q) + (innerDiag (grad t u T Q) R -
      a ⬝ᵥ ((R*Rᵀ) *ᵥ c) + (traceRest t u T (V*Q')-traceRest t u T Q'))
  change -(T^2)*(trd (d t) (d t) (V*Q')-trd (d t) (d t) Q')=pen t T R at hm
  linarith only [hl,hm,hs]

/-- 附录 A 第 1 步 (a) (4)。将三个迹差、对角内积及二次余项的精确范数上界合成 L⁴T 上界。 -/
theorem omega_bound_of_terms (t u : Fin n → ℝ) (L T : ℝ) (hL : 16 ≤ L) (hT : L^20 ≤ T)
    (Q : Fin n → MatrixBridge.O3) (V : M n)
    (hg : |innerDiag (grad t u T Q) (V-1)| ≤ 4*L^3*frob (diagPart (V-1)))
    (hb : |Spectrum.a t u T ⬝ᵥ (((V-1)*(V-1)ᵀ) *ᵥ (AppendixBlock.pack Q *ᵥ Spectrum.b u))| ≤
      2*L^3*(frob (V-1))^2)
    (hDB : |trd (d t) db (V*AppendixBlock.pack Q)-trd (d t) db (AppendixBlock.pack Q)| ≤
      2*L*(L*frob (diagPart (V-1))+(frob (V-1))^2))
    (hAD : |trd (da u) (d t) (V*AppendixBlock.pack Q)-trd (da u) (d t) (AppendixBlock.pack Q)| ≤
      2*L^2*(L*frob (diagPart (V-1))+(frob (V-1))^2))
    (hAB : |trd (da u) db (V*AppendixBlock.pack Q)-trd (da u) db (AppendixBlock.pack Q)| ≤
      4*L*(L*frob (diagPart (V-1))+(frob (V-1))^2)) :
    |omega t u T Q V| ≤ L^4*T*(frob (diagPart (V-1))+(frob (V-1))^2) := by
  let x := frob (diagPart (V-1))
  let y := (frob (V-1))^2
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  have hL1 : 1 ≤ L := by linarith
  have hT1 : 1 ≤ T := (one_le_pow₀ hL1).trans hT
  have hTp : 0 ≤ T := by linarith
  have p23 : L^2 ≤ L^3 := pow_le_pow_right₀ hL1 (by decide)
  have p13 : L ≤ L^3 := by simpa using (pow_le_pow_right₀ hL1 (by decide : 1 ≤ 3))
  have p3 : L^3 ≤ L^3*T := by
    simpa using mul_le_mul_of_nonneg_left hT1 (show 0 ≤ L^3 by positivity)
  have p23T := mul_le_mul_of_nonneg_right p23 hTp
  have p13T := mul_le_mul_of_nonneg_right p13 hTp
  have p12 : 12*L^3*T ≤ L^4*T := by
    nlinarith only [mul_nonneg (show 0 ≤ L^3*T by positivity) (show 0 ≤ L-12 by linarith)]
  have c1 : 4*L^3+2*L^2*T+2*L^3*T+4*L^2 ≤ L^4*T := by linarith
  have c2 : 2*L^3+2*L*T+2*L^2*T+4*L ≤ L^4*T := by linarith
  have B : 4*L^3*x + 2*L^3*y + T*(2*L*(L*x+y)) + T*(2*L^2*(L*x+y))+
      4*L*(L*x+y) ≤ L^4*T*(x+y) := by
    nlinarith only [mul_le_mul_of_nonneg_right c1 hx, mul_le_mul_of_nonneg_right c2 hy]
  obtain ⟨g1,g2⟩ := abs_le.mp hg
  obtain ⟨b1,b2⟩ := abs_le.mp hb
  obtain ⟨ab1,ab2⟩ := abs_le.mp hAB
  obtain ⟨db1,db2⟩ := abs_le.mp hDB
  obtain ⟨ad1,ad2⟩ := abs_le.mp hAD
  have D1 := mul_le_mul_of_nonneg_left db1 hTp
  have D2 := mul_le_mul_of_nonneg_left db2 hTp
  have A1 := mul_le_mul_of_nonneg_left ad1 hTp
  have A2 := mul_le_mul_of_nonneg_left ad2 hTp
  dsimp only [x,y] at B
  unfold omega traceRest
  apply abs_le.mpr
  constructor <;> linarith only [g1,g2,b1,b2,ab1,ab2,D1,D2,A1,A2,B]

#print axioms objective_terms
#print axioms pack_comm
#print axioms main_penalty
#print axioms tangent_identity
#print axioms bilinear_entries
#print axioms linear_identity
#print axioms square_identity
#print axioms key_identity
#print axioms omega_bound_of_terms

end
end RankOne.AppendixKey

