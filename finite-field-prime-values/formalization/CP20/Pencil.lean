import CP20.PaperSmallSupport

/-!
# Two free coefficients of the middle-disc residual polynomial
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Monodromy
variable {K E : Type} [Field K] [Field E] [Algebra K E] {t : ℕ}

def zeroIdx (ht : 2 ≤ t) : Fin t := ⟨0,by omega⟩
def oneIdx (ht : 2 ≤ t) : Fin t := ⟨1,ht⟩
def highSet (ht : 2 ≤ t) : Finset (Fin t) := (Finset.univ.erase (zeroIdx ht)).erase (oneIdx ht)

def splice (x : Fin t → E) (z w : E) (i : Fin t) : E :=
  if i.val = 0 then z else if i.val = 1 then w else x i

omit [Field E] in
theorem splice_zero (ht : 2 ≤ t) (x : Fin t → E) (z w : E) :
    splice x z w (zeroIdx ht) = z := rfl
omit [Field E] in
theorem splice_one (ht : 2 ≤ t) (x : Fin t → E) (z w : E) :
    splice x z w (oneIdx ht) = w := rfl

omit [Field E] in
theorem splice_high {ht : 2 ≤ t} {i : Fin t} (hi : i ∈ highSet ht)
    (x : Fin t → E) (z w : E) : splice x z w i = x i := by
  obtain ⟨hne,hne'⟩ := Finset.mem_erase.mp hi
  rw [splice,ite_eq_right (show i.val ≠ 0 from fun h => (Finset.mem_erase.mp hne').1 (Fin.ext h)),
    ite_eq_right (show i.val ≠ 1 from fun h => hne (Fin.ext h))]

def upper (ht : 2 ≤ t) (H : K[X]) (x : Fin t → E) : E[X] :=
  H.map (algebraMap K E) + ∑ i ∈ highSet ht, C (x i) * X ^ i.val

def pencil (H : K[X]) (x : Fin t → E) : E[X] := H.map (algebraMap K E) + parameters x

theorem pencil_split (ht : 2 ≤ t) (H : K[X]) (x : Fin t → E) :
    pencil H x = upper ht H x + C (x (oneIdx ht))*X + C (x (zeroIdx ht)) := by
  let f := fun i : Fin t => C (x i) * X ^ i.val
  have h0 := Finset.sum_erase_add Finset.univ f (Finset.mem_univ (zeroIdx ht))
  have h1 := Finset.sum_erase_add (Finset.univ.erase (zeroIdx ht)) f
    (Finset.mem_erase.mpr ⟨show oneIdx ht ≠ zeroIdx ht from fun h =>
      one_ne_zero (congrArg Fin.val h),Finset.mem_univ (oneIdx ht)⟩)
  change H.map (algebraMap K E) + ∑ i, f i = _
  rw [← h0,← h1]
  simp only [f,upper,highSet,oneIdx,zeroIdx,pow_one,pow_zero,mul_one,add_assoc]

theorem pencil_root (ht : 2 ≤ t) (H : K[X]) (x : Fin t → E) (z : E) :
    (pencil H x).IsRoot z ↔
      (upper ht H x).eval z + x (oneIdx ht)*z + x (zeroIdx ht) = 0 := by
  rw [IsRoot,pencil_split ht,eval_add,eval_add,eval_mul,eval_C,eval_X,eval_C]

theorem upper_inside {ht : 2 ≤ t} {x : Fin t → E} (H : K[X])
    (L : IntermediateField K E) (hx : ∀ i ∈ highSet ht, x i ∈ L)
    {z : E} (hz : z ∈ L) :
    (upper ht H x).eval z ∈ L ∧ (derivative (upper ht H x)).eval z ∈ L := by
  let U : L[X] := H.map (algebraMap K L) +
    ∑ i : ↥(highSet ht), C (⟨x i.val,hx i.val i.property⟩ : L) * X ^ i.val.val
  have hu : U.map L.val.toRingHom = upper ht H x := by
    rw [show U = _ from rfl,Polynomial.map_add,Polynomial.map_map,Polynomial.map_sum]
    unfold upper
    rw [← Finset.sum_attach (highSet ht),Finset.attach_eq_univ]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl (fun i _ => ?_))
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
    rfl
  rw [← hu,derivative_map]
  have he (P : L[X]) : (P.map L.val.toRingHom).eval z ∈ L := by
    change (P.map L.val.toRingHom).eval (L.val.toRingHom ⟨z,hz⟩) ∈ L
    rw [eval_map_apply]
    exact (P.eval ⟨z,hz⟩).property
  exact ⟨he _,he _⟩

theorem splice_basis {ht : 2 ≤ t} {x : Fin t → E} (hx : IsTranscendenceBasis K x)
    {z w : E}
    (h : let L := IntermediateField.adjoin K (Set.range (splice x z w))
         z ∈ L → w ∈ L → (∀ i ∈ highSet ht, x i ∈ L) →
         x (zeroIdx ht) ∈ L ∧ x (oneIdx ht) ∈ L) :
    IsTranscendenceBasis K (splice x z w) := by
  let L := IntermediateField.adjoin K (Set.range (splice x z w))
  have ha (i : Fin t) : splice x z w i ∈ L := IntermediateField.subset_adjoin _ _
    (Set.mem_range_self i)
  have hhi (i) (hi : i ∈ highSet ht) : x i ∈ L := by rw [← splice_high hi x z w];exact ha i
  have he := h (ha (zeroIdx ht)) (ha (oneIdx ht)) hhi
  refine replace_parameters hx ?_
  intro i
  by_cases h0 : i = zeroIdx ht
  · exact h0.symm ▸ he.1
  by_cases h1 : i = oneIdx ht
  · exact h1.symm ▸ he.2
  exact hhi i (Finset.mem_erase.mpr ⟨h1,Finset.mem_erase.mpr ⟨h0,Finset.mem_univ _⟩⟩)

end CP20.Monodromy
