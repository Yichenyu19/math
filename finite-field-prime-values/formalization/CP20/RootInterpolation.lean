import CP20.GenericParameters
import Mathlib.LinearAlgebra.Lagrange

/-!
# Section 6: interpolation at generic roots

For H,B over a field K and a low-degree polynomial A with generic
coefficients, a root z of (H+A)(B(Z))-cZ satisfies
A(B(z))=c z-H(B(z)). Distinct roots give distinct nodes.
We perform interpolation inside the intermediate field of those
roots; no irreducibility assertion about an incidence scheme is used.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Monodromy
variable {K E : Type} [Field K] [Field E] [Algebra K E] {m : ℕ}
variable {A : E[X]} {H B : K[X]} {c : K}

theorem interpolate_inside (L : IntermediateField K E) {v : Fin m → E}
    (hi : Function.Injective v) (hv : ∀ i, v i ∈ L) (hr : ∀ i, A.eval (v i) ∈ L)
    (hd : A.degree < (m:WithBot ℕ)) : ∀ j, A.coeff j ∈ L := by
  let w : Fin m → L := fun i => ⟨v i,hv i⟩
  let r : Fin m → L := fun i => ⟨A.eval (v i),hr i⟩
  let T := Lagrange.interpolate Finset.univ w r
  let f := L.val.toRingHom
  have hw : Function.Injective w := fun _ _ h => hi (congrArg Subtype.val h)
  have he : A = T.map f := by
    refine eq_of_degrees_lt_of_eval_index_eq Finset.univ hi.injOn
      (by simpa using hd) (degree_map_le.trans_lt (Lagrange.degree_interpolate_lt r hw.injOn)) ?_
    intro i _
    change (r i).val = (T.map f).eval (f (w i))
    rw [eval_map_apply,show T.eval (w i) = r i from
      Lagrange.eval_interpolate_at_node r hw.injOn (Finset.mem_univ i)]
    rfl
  intro j
  rw [he,coeff_map]
  exact (T.coeff j).property

def family (B H : K[X]) (c : K) (A : E[X]) : E[X] :=
  ((H.map (algebraMap K E))+A).comp (B.map (algebraMap K E)) - C (algebraMap K E c)*X

theorem family_root {z : E} :
    (family B H c A).IsRoot z ↔
      A.eval (aeval z B) = algebraMap K E c * z - aeval (aeval z B) H := by
  rw [IsRoot,family,eval_sub,eval_comp,eval_add,eval_mul,eval_C,eval_X,sub_eq_zero,
    eval_map,eval_map,← aeval_def,← aeval_def,add_comm,eq_sub_iff_add_eq]

theorem distinct_nodes (hc : c ≠ 0) {z : Fin m → E} (hi : Function.Injective z)
    (hz : ∀ i, (family B H c A).IsRoot (z i)) :
    Function.Injective (fun i => aeval (z i) B) := by
  intro i j he
  change aeval (z i) B = aeval (z j) B at he
  have hi' := family_root.mp (hz i)
  rw [he,family_root.mp (hz j)] at hi'
  exact hi (mul_left_cancel₀ ((map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hc)
    (sub_left_inj.mp hi'.symm))

theorem aeval_inside (L : IntermediateField K E) {x : E} (hx : x ∈ L) (P : K[X]) :
    aeval x P ∈ L := by
  change aeval (L.val (⟨x,hx⟩ : L)) P ∈ L
  rw [aeval_algHom_apply]
  exact (aeval (⟨x,hx⟩ : L) P).property

def low (A : E[X]) (m : ℕ) (i : Fin m) : E := A.coeff i.val

theorem root_basis (hc : c ≠ 0) (hd : A.degree < (m:WithBot ℕ))
    (ha : IsTranscendenceBasis K (low A m))
    {z : Fin m → E} (hi : Function.Injective z)
    (hz : ∀ i, (family B H c A).IsRoot (z i)) :
    IsTranscendenceBasis K z := by
  let L := IntermediateField.adjoin K (Set.range z)
  have hv (i : Fin m) : z i ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  have hw (i : Fin m) : aeval (z i) B ∈ L := aeval_inside L (hv i) B
  refine replace_parameters ha (fun i => interpolate_inside L (distinct_nodes hc hi hz)
    hw ?_ hd i.val)
  intro j
  rw [family_root.mp (hz j)]
  exact L.sub_mem (L.mul_mem (L.algebraMap_mem c) (hv j)) (aeval_inside L (hw j) H)

end CP20.Monodromy
