import CP20.Pencil

/-!
# Separability and two-point interpolation in the residual pencil
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Monodromy
variable {K E : Type} [Field K] [Field E] [Algebra K E] {t : ℕ}
variable {x : Fin t → E} {H : K[X]}

theorem pencil_separable [IsAlgClosed E] (ht : 2 ≤ t) (hx : IsTranscendenceBasis K x) :
    (pencil H x).Separable := by
  rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed E E]
  intro z
  rw [coe_aeval_eq_eval]
  by_contra! h
  obtain ⟨hv,hv'⟩ := h
  have hh : IsTranscendenceBasis K (splice x z z) := by
    apply splice_basis (ht:=ht) hx
    intro L hz _ hh
    have hu := upper_inside H L hh hz
    have h1 : x (oneIdx ht) ∈ L := by
      rw [pencil_split ht,Polynomial.derivative_add,Polynomial.derivative_add,
        derivative_C_mul_X,derivative_C,add_zero,eval_add,eval_C] at hv'
      rw [eq_neg_of_add_eq_zero_right hv']
      exact L.neg_mem hu.2
    refine ⟨?_,h1⟩
    have h0 := (pencil_root ht H x z).mp hv
    rw [eq_neg_of_add_eq_zero_right h0]
    exact L.neg_mem (L.add_mem hu.1 (L.mul_mem h1 hz))
  have he := hh.1.injective ((splice_zero ht x z z).trans (splice_one ht x z z).symm)
  exact zero_ne_one (congrArg Fin.val he)

theorem recover_linear {x y z w u v : E} (hne : z ≠ w)
    (hx : x + u*z + v = 0) (hy : y + u*w + v = 0) :
    u = (y-x)/(z-w) ∧ v = -(x + u*z) := by
  refine ⟨(eq_div_iff (sub_ne_zero.mpr hne)).mpr ?_,eq_neg_of_add_eq_zero_right hx⟩
  have he : x + u*z = y + u*w := add_right_cancel (hx.trans hy.symm)
  rw [mul_sub,sub_eq_sub_iff_add_eq_add,add_comm (u*z)]
  exact he

theorem two_parameter_basis (ht : 2 ≤ t) (hx : IsTranscendenceBasis K x)
    {z w : E} {B : K[X]} (hne : aeval z B ≠ aeval w B)
    (hz : (pencil H x).IsRoot (aeval z B)) (hw : (pencil H x).IsRoot (aeval w B)) :
    IsTranscendenceBasis K (splice x z w) := by
  apply splice_basis (ht:=ht) hx
  intro L hl hl' hh
  have hu := aeval_inside L hl B
  have hv := aeval_inside L hl' B
  have hu' := (upper_inside H L hh hu).1
  have hv' := (upper_inside H L hh hv).1
  obtain ⟨h1,h0⟩ := recover_linear hne ((pencil_root ht H x _).mp hz)
    ((pencil_root ht H x _).mp hw)
  have h1' : x (oneIdx ht) ∈ L := h1.symm ▸ L.div_mem (L.sub_mem hv' hu') (L.sub_mem hu hv)
  refine ⟨?_,h1'⟩
  rw [h0]
  exact L.neg_mem (L.add_mem hu' (L.mul_mem h1' hu))

end CP20.Monodromy
