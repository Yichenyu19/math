import CP20.TubeSheetParity

/-!
# A first-order jet calculus in Gauss norm
-/
noncomputable section
open PowerSeries IsUltrametricDist Finset
namespace CP20.Tate
variable {K ι : Type} [NormedField K] {A B F G P Q : PowerSeries K} {δ : ℝ}

structure JetBound (A F P : PowerSeries K) (δ : ℝ) : Prop where
  base : Cap F 1
  value : Cap A 1
  nearby : Cap (A-F) δ
  next : Cap (A-F-P) (δ^2)
  fades : Fades A

theorem JetBound.fixed (h : Cap F 1) (hf : Fades F) (hδ : 0 ≤ δ) :
    JetBound F F 0 δ := by
  refine ⟨h,h,?_,?_,hf⟩
  · rw [sub_self];exact Cap.zero hδ
  rw [sub_self,sub_zero];exact Cap.zero (sq_nonneg _)

theorem JetBound.scalar (c : K) (hc : ‖c‖ ≤ 1) (hδ : 0 ≤ δ) :
    JetBound (C c) (C c) 0 δ :=
  JetBound.fixed ((Cap.C _).mono hc) (by rw [← Polynomial.coe_C];exact fades_poly _) hδ

variable [IsUltrametricDist K]

theorem Cap.plus (a : Cap A δ) (b : Cap B δ) : Cap (A+B) δ := by
  simpa only [max_self] using a.add b

theorem Cap.minus (a : Cap A δ) (b : Cap B δ) : Cap (A-B) δ := by
  simpa only [max_self] using a.sub b

theorem JetBound.add (h : JetBound A F P δ) (h' : JetBound B G Q δ) :
    JetBound (A+B) (F+G) (P+Q) δ := by
  refine ⟨h.base.plus h'.base,h.value.plus h'.value,?_,?_,h.fades.add h'.fades⟩
  · rw [add_sub_add_comm];exact h.nearby.plus h'.nearby
  rw [add_sub_add_comm,add_sub_add_comm];exact h.next.plus h'.next

theorem JetBound.sub (h : JetBound A F P δ) (h' : JetBound B G Q δ) :
    JetBound (A-B) (F-G) (P-Q) δ := by
  refine ⟨h.base.minus h'.base,h.value.minus h'.value,?_,?_,h.fades.sub h'.fades⟩
  · rw [sub_sub_sub_comm];exact h.nearby.minus h'.nearby
  rw [show A-B-(F-G)-(P-Q) = A-F-P-(B-G-Q) by ring]
  exact h.next.minus h'.next

theorem JetBound.mul (h : JetBound A F P δ) (h' : JetBound B G Q δ) :
    JetBound (A*B) (F*G) (P*G+F*Q) δ := by
  refine ⟨h.base.mul_unit h'.base,h.value.mul_unit h'.value,?_,?_,h.fades.mul h'.fades⟩
  · rw [show A*B-F*G = (A-F)*B+F*(B-G) by ring]
    exact (h.nearby.mul_unit h'.value).plus (h.base.unit_mul h'.nearby)
  rw [show A*B-F*G-(P*G+F*Q) = (A-F-P)*G+F*(B-G-Q)+(A-F)*(B-G) by ring]
  refine ((h.next.mul_unit h'.base).plus (h.base.unit_mul h'.next)).plus ?_
  rw [sq];exact h.nearby.mul h'.nearby

theorem JetBound.sum {a f p : ι → PowerSeries K} {S : Finset ι}
    (hδ : 0 ≤ δ) (h : ∀ i ∈ S, JetBound (a i) (f i) (p i) δ) :
    JetBound (∑ i ∈ S, a i) (∑ i ∈ S, f i) (∑ i ∈ S, p i) δ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact JetBound.fixed (Cap.zero zero_le_one) (fades_zero K) hδ
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end CP20.Tate
