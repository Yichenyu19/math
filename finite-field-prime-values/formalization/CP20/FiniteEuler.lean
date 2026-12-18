import CP20.ShortProfile

/-!
# Expanding the finite Euler product

At each prime choose either no column or one column. This bijects
with the pairwise-disjoint prime sets used in the short coefficients.
The expansion works over an arbitrary commutative semiring.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Euler
variable {K ι R : Type} [Field K] [Fintype ι] [CommSemiring R]

def allConfigs (U : Finset K[X]) (ι : Type) [Fintype ι] : Finset (ι → Finset K[X]) :=
  (Fintype.piFinset (fun _ : ι => U.powerset)).filter separate

theorem mem_allConfigs {U : Finset K[X]} {A : ι → Finset K[X]} :
    A ∈ allConfigs U ι ↔ (∀ i, A i ⊆ U) ∧ separate A := by
  simp only [allConfigs,Finset.mem_filter,Fintype.mem_piFinset,Finset.mem_powerset]

def paint {U : Finset K[X]} (f : ↥U → Option ι) (i : ι) :=
  (Finset.univ.filter (fun P => f P = some i)).image Subtype.val

omit [Fintype ι] in
theorem mem_paint {U : Finset K[X]} {f : ↥U → Option ι} {i : ι} {P : K[X]} :
    P ∈ paint f i ↔ ∃ h : P ∈ U, f ⟨P,h⟩ = some i := by
  simp only [paint,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨Y,hy⟩,h,rfl⟩
    exact ⟨hy,h⟩
  · rintro ⟨h,hf⟩
    exact ⟨⟨_,h⟩,hf,rfl⟩

theorem paint_mem {U : Finset K[X]} (f : ↥U → Option ι) :
    paint f ∈ allConfigs U ι := by
  rw [mem_allConfigs]
  refine ⟨fun i _ hp => (mem_paint.mp hp).choose,fun i j hij => ?_⟩
  refine Finset.disjoint_left.mpr fun P hi hj => ?_
  obtain ⟨_,he⟩ := mem_paint.mp hi
  obtain ⟨_,he'⟩ := mem_paint.mp hj
  exact hij (Option.some.inj (he.symm.trans he'))

omit [Fintype ι] in
theorem paint_inj {U : Finset K[X]} : Function.Injective (paint (U:=U) (ι:=ι)) := by
  intro f g he
  funext P
  have h (i : ι) : f P = some i ↔ g P = some i := by
    have h0 : P.val ∈ paint f i ↔ P.val ∈ paint g i := by rw [he]
    rw [mem_paint,mem_paint] at h0
    exact ⟨fun h => (h0.mp ⟨P.property,h⟩).choose_spec,fun h =>
      (h0.mpr ⟨P.property,h⟩).choose_spec⟩
  cases hf : f P with
  | none =>
    cases hg : g P with
    | none => rfl
    | some i => exact hf.symm.trans ((h i).mpr hg)
  | some i => exact ((h i).mp hf).symm

theorem paint_surj {U : Finset K[X]} {A : ι → Finset K[X]} (hA : A ∈ allConfigs U ι) :
    ∃ f : ↥U → Option ι, paint f = A := by
  obtain ⟨hu,hd⟩ := mem_allConfigs.mp hA
  let f (P : ↥U) := if h : ∃ i, P.val ∈ A i then some h.choose else none
  refine ⟨f,funext fun i => Finset.ext fun P => ?_⟩
  rw [mem_paint]
  constructor
  · rintro ⟨h,hf⟩
    simp only [f] at hf
    split at hf
    · rename_i hh
      exact (Option.some.inj hf) ▸ hh.choose_spec
    · contradiction
  · intro h
    have hh : ∃ j, P ∈ A j := ⟨i,h⟩
    have he : hh.choose = i := by
      by_contra he
      exact Finset.disjoint_left.mp (hd he) hh.choose_spec h
    refine ⟨hu i h,?_⟩
    simp only [f,dite_eq_left hh,he]

theorem finite_product (U : Finset K[X]) (w : ι → K[X] → R) :
    (∏ P ∈ U, (1 + ∑ i, w i P)) =
      ∑ A ∈ allConfigs U ι, ∏ i, ∏ P ∈ A i, w i P := by
  let g : ↥U → Option ι → R := fun P i => Option.elim i 1 (fun j => w j P.val)
  have hg : ∏ P ∈ U, (1 + ∑ i, w i P) = ∏ P : ↥U, ∑ i, g P i := by
    rw [← Finset.prod_coe_sort U (fun P => (1 + ∑ i, w i P))]
    exact Finset.prod_congr rfl fun P _ => (Fintype.sum_option (g P)).symm
  rw [hg,Fintype.prod_sum g]
  refine Finset.sum_bij (fun f _ => paint f) (fun f _ => paint_mem f)
    (fun _ _ _ _ h => paint_inj h) ?_ ?_
  · intro A hA
    obtain ⟨f,h⟩ := paint_surj hA
    exact ⟨f,Finset.mem_univ _,h⟩
  · intro f _
    have he (i : ι) : ∏ P ∈ paint f i, w i P =
        ∏ P : ↥U, if f P = some i then w i P.val else 1 := by
      rw [paint,Finset.prod_image Subtype.val_injective.injOn,Finset.prod_filter]
    simp_rw [he]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun P _ => ?_
    unfold g
    cases f P with
    | none => simp
    | some i => simp

end CP20.Euler
