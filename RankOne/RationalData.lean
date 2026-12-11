import RankOne.InstanceData

/-! §3、§4.1、§5 的归约输出。每个条目在实数中的值确实是某个有理数的像。 -/
noncomputable section
open scoped BigOperators Matrix
namespace RankOne.RationalData
open RankOne.Clusters

def Representable (x : ℝ) : Prop := ∃ r : ℚ, (r : ℝ) = x
private abbrev F : Subfield ℝ := (algebraMap ℚ ℝ).fieldRange

/-- §3，绝对值。实数中的有理数子域对绝对值封闭。 -/
private theorem abs_mem {x : ℝ} (h : x ∈ F) : |x| ∈ F := by
  rcases le_or_gt 0 x with hx | hx
  · simpa [abs_of_nonneg hx] using h
  · simpa [abs_of_neg hx] using F.neg_mem h

/-- §3、§4.1，分段公式。在两支都属于有理数子域时，按条件选出的值仍在该子域中。 -/
private theorem ite_mem {p : Prop} [Decidable p] {a b : ℝ} (ha : a ∈ F) (hb : b ∈ F) :
    (if p then a else b) ∈ F := by split <;> assumption

local macro "qclose" : tactic => `(tactic|
  repeat' first
    | assumption
    | exact F.zero_mem
    | exact F.one_mem
    | apply natCast_mem F
    | apply F.intCast_mem
    | apply F.add_mem
    | apply F.sub_mem
    | apply F.mul_mem
    | apply F.div_mem
    | apply F.neg_mem
    | apply F.inv_mem
    | apply F.pow_mem
    | apply abs_mem
    | apply ite_mem
    | apply F.sum_mem; intro _ _)

/-- §3，点与第一步门槛。整数权重产生的每个 t、u 以及 θ 都属于有理数子域。 -/
private theorem cluster_values {m : ℕ} (w : Fin m → ℕ) :
    (∀ p, t w p ∈ F) ∧ (∀ p, u w p ∈ F) ∧ theta w ∈ F ∧ delta w ∈ F := by
  have natQ (a : ℕ) : (a:ℝ) ∈ F := natCast_mem F a
  have hh : h w ∈ F := F.div_mem F.one_mem
    (F.mul_mem (F.mul_mem (F.pow_mem (natQ 2) _) (natQ _)) (natQ _))
  have hd (j : ℕ) : d (k m) j ∈ F := F.mul_mem (F.pow_mem (F.neg_mem F.one_mem) _) (natQ _)
  have hr (j : J m) : r w j ∈ F := F.add_mem F.one_mem (F.mul_mem (natQ _) hh)
  have hc (i : Fin m) : c w i ∈ F := F.inv_mem (F.pow_mem hh _)
  have ht (p : Point m) : t w p ∈ F := F.mul_mem (hc _) (hr _)
  have hP (p : Point m) : P w p ∈ F :=
    F.mul_mem (hd _) (F.add_mem (F.pow_mem (hc _) 2) (F.div_mem F.one_mem (hr _)))
  have hu (p : Point m) : u w p ∈ F := F.mul_mem (natQ _) (abs_mem (hP _))
  have hmom (p : ℕ) : mu w p ∈ F :=
    F.sum_mem (fun j _ => F.div_mem (hd _) (F.pow_mem (hr j) p))
  have hg : gamma w ∈ F := F.mul_mem (hmom 1) (hmom 2)
  have hkern (p q : Point m) : kernel w (P w) p q ∈ F :=
    F.div_mem (F.mul_mem (hP p) (hP q)) (F.pow_mem (F.sub_mem (ht p) (ht q)) 2)
  have hbase : E0 w ∈ F :=
    F.sum_mem (fun i _ => F.mul_mem (F.pow_mem (natQ (w i)) 2)
      (F.sum_mem (fun j _ => F.sum_mem (fun l _ => ite_mem (hkern (i,j) (i,l)) F.zero_mem))))
  have hs : sumSq w ∈ F := F.sum_mem (fun i _ => F.pow_mem (natQ (w i)) 2)
  exact ⟨ht,hu,F.add_mem (F.sub_mem hbase (F.mul_mem (F.div_mem hg (natQ 2)) hs))
    (F.div_mem hg (natQ 4)), F.div_mem hg (natQ 8)⟩

/-- Appendix B, Lemma B.1 (rationality). The points and the two gap
parameters are rational for every natural-number input. -/
theorem rational_sign_data {m : ℕ} (w : Fin m → ℕ) :
    (∀ p, Representable (t w p)) ∧ (∀ p, Representable (u w p)) ∧
      Representable (theta w) ∧ Representable (delta w) := by
  obtain ⟨ht, hu, hθ, hδ⟩ := cluster_values w
  exact ⟨fun p => RingHom.mem_fieldRange.mp (ht p),
    fun p => RingHom.mem_fieldRange.mp (hu p), RingHom.mem_fieldRange.mp hθ,
    RingHom.mem_fieldRange.mp hδ⟩

/-- §4，式 (4.13)。在点、正电量及 T 为有理数时，矩阵目标中的常数 C_T 也为有理数。 -/
private theorem offset_mem {n : ℕ} (u t : Fin n → ℝ) (T : ℝ) (hu : ∀ i, u i ∈ F)
    (ht : ∀ i, t i ∈ F) (hT : T ∈ F) : MatrixBridge.offset u t T ∈ F := by
  classical
  unfold MatrixBridge.offset
  simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.diagonal]
  qclose <;> first | exact hu _ | exact ht _

/-- §3、§4.1、§5，归约的有理输出。列出重编后的 t、u、矩阵 H、K、向量 a、b 及门槛 τ 的每个有理数见证。 -/
theorem rational_outputs {m : ℕ} (w : Fin m → ℕ) :
    let t := Reindex.flatT w
    let u := Reindex.flatU w
    let T := Instance.T w
    (∀ i, Representable (t i)) ∧ (∀ i, Representable (u i)) ∧
    (∀ i j, Representable (Spectrum.H t u T i j)) ∧
    (∀ i j, Representable (Spectrum.K t T i j)) ∧
    (∀ i, Representable (Spectrum.a t u T i)) ∧
    (∀ i, Representable (Spectrum.b u i)) ∧ Representable (Instance.tau w) := by
  classical
  dsimp only
  obtain ⟨h₁,h₂,hθ,_⟩ := cluster_values w
  have ht (i) : Reindex.flatT w i ∈ F := h₁ _
  have hu (i) : Reindex.flatU w i ∈ F := h₂ _
  have hT : Instance.T w ∈ F := F.intCast_mem _
  have hC : Instance.C w ∈ F := offset_mem _ _ _ hu ht hT
  have rep {x : ℝ} (hx : x ∈ F) : Representable x :=
    RingHom.mem_fieldRange.mp hx
  refine ⟨fun i => rep (ht i), fun i => rep (hu i), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    apply rep
    exact ite_mem (F.add_mem (F.mul_mem hT (ht i.1))
      (F.mul_mem (natCast_mem F i.2.val) (hu i.1))) F.zero_mem
  · intro i j
    apply rep
    exact ite_mem (F.add_mem (F.neg_mem (F.mul_mem hT (ht i.1))) (natCast_mem F i.2.val)) F.zero_mem
  · intro i
    apply rep
    exact ite_mem (F.add_mem (natCast_mem F 2) (F.mul_mem (F.div_mem (natCast_mem F 3)
      (F.pow_mem hT 2)) (F.sum_mem (fun j _ => F.div_mem (hu j) (F.pow_mem (F.sub_mem
        (ht i.1) (ht j)) 2))))) F.zero_mem
  · intro i
    exact rep (ite_mem (hu i.1) F.zero_mem)
  · exact rep (F.add_mem hC (F.div_mem hθ (F.mul_mem (natCast_mem F 2) (F.pow_mem hT 2))))

#print axioms rational_sign_data
#print axioms rational_outputs

end RankOne.RationalData
