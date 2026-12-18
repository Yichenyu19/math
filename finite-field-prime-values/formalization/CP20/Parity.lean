import CP20
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# The binary character computation in CP20 §1

This module keeps the signs on a single input separate from the claim that
their products are constant on a class. Only coordinates used by a relation
need have nonzero sign; in particular no condition is imposed on separable
indices by the character argument.
-/

noncomputable section

namespace CP20.Parity
open scoped Classical

abbrev B := ZMod 2

variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module B V]

/-- The column map of a binary representation, including the empty tuple. -/
def columns (v : ι → V) : (ι → B) →ₗ[B] V where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]

/-- Equation (1), allowing the subcollection e=2 to be empty.
`v i` is used only at indices with e_i = 2. -/
def relations (e : ι → ℕ) (v : ι → V) : Submodule B (ι → B) where
  carrier := {x | (∀ i, e i = 1 → x i = 0) ∧
    columns (fun i => if e i = 2 then v i else 0) x = 0}
  zero_mem' := ⟨fun _ _ => rfl, map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx, ax⟩ ⟨hy, ay⟩
    exact ⟨fun i h => by simp [hx i h, hy i h], by rw [map_add, ax, ay, zero_add]⟩
  smul_mem' := by
    rintro a x ⟨hx, ax⟩
    exact ⟨fun i h => by simp [hx i h], by rw [map_smul, ax, smul_zero]⟩

theorem mem_relations (e : ι → ℕ) (v : ι → V) (x : ι → B) :
    x ∈ relations e v ↔ (∀ i, e i = 1 → x i = 0) ∧
      ∑ i ∈ Finset.univ.filter (fun i => e i = 2), x i • v i = 0 := by
  simp only [relations, Submodule.mem_mk, columns,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_filter]
  simp [apply_ite]

theorem all_separable (v : ι → V) : relations (fun _ => 1) v = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  change x = 0
  exact funext fun i => hx.1 i rfl

theorem all_quadratic (v : ι → V) :
    relations (fun _ => 2) v = LinearMap.ker (columns v) := by
  ext x
  simp [mem_relations, columns]

def supp (x : ι → B) : Finset ι := Finset.univ.filter fun i => x i = 1

@[simp] theorem mem_supp {x : ι → B} {i : ι} : i ∈ supp x ↔ x i = 1 := by
  simp [supp]

theorem bit (b : B) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact .inl rfl
  · exact .inr rfl

theorem columns_apply (v : ι → V) (x : ι → B) :
    columns v x = ∑ i ∈ supp x, v i := by
  change ∑ i, x i • v i = _
  rw [supp, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by rcases bit (x i) with h|h <;> simp [h]

theorem mem_ker_iff (v : ι → V) (x : ι → B) :
    x ∈ LinearMap.ker (columns v) ↔ ∑ i ∈ supp x, v i = 0 := by
  rw [LinearMap.mem_ker, columns_apply]

/-- Genuine enumeration of the elements of R; no basis or listing is input. -/
def vectors (R : Submodule B (ι → B)) : List R := by
  classical
  exact (Finset.univ : Finset R).toList

theorem vectors_nodup (R : Submodule B (ι → B)) : (vectors R).Nodup := by
  classical
  exact Finset.nodup_toList _

@[simp] theorem mem_vectors (R : Submodule B (ι → B)) (x : R) : x ∈ vectors R := by
  classical
  simp [vectors]

theorem vectors_length (R : Submodule B (ι → B)) :
    (vectors R).length = 2 ^ Module.finrank B R := by
  classical
  rw [vectors, Finset.length_toList, Finset.card_univ,
    Module.card_eq_pow_finrank (K := B), ZMod.card]

theorem translate_perm (R : Submodule B (ι → B)) (a : R) :
    ((vectors R).map (a + ·)).Perm (vectors R) := by
  refine (List.perm_ext_iff_of_nodup ((vectors_nodup R).map
    (fun _ _ h => add_left_cancel h)) (vectors_nodup R)).mpr ?_
  intro x
  exact iff_of_true (List.mem_map.mpr ⟨x - a, mem_vectors _ _, by rw [add_comm, sub_add_cancel]⟩)
    (mem_vectors _ _)

/-- The Möbius product on the support of a binary vector. -/
def epsilon (μ : ι → ℤ) (x : ι → B) : ℤ := ∏ i ∈ supp x, μ i

/-- The character is the product with the *target* sign. -/
def weight (μ : ι → ℤ) (x : ι → B) : ℤ := (-1) ^ (supp x).card * epsilon μ x

def correction (R : Submodule B (ι → B)) (μ : ι → ℤ) : ℤ :=
  ((vectors R).map fun x => weight μ x.val).sum

/-- Square-one is restricted to coordinates actually used by R. -/
def Valid (R : Submodule B (ι → B)) (μ : ι → ℤ) : Prop :=
  ∀ x ∈ R, ∀ i ∈ supp x, μ i ^ 2 = 1

theorem valid_inseparable (e : ι → ℕ) (v : ι → V) (μ : ι → ℤ)
    (hs : ∀ i, e i ≠ 1 → μ i ^ 2 = 1) :
    Valid (relations e v) μ := by
  intro x hx i hi
  exact hs i (fun he => zero_ne_one ((hx.1 i he).symm.trans (mem_supp.mp hi)))

theorem weight_prod (μ : ι → ℤ) (x : ι → B) :
    weight μ x = ∏ i, if x i = 1 then -μ i else 1 := by
  rw [weight, epsilon, Finset.pow_card_mul_prod, supp, Finset.prod_filter]
  simp only [neg_one_mul]

theorem weight_add {R : Submodule B (ι → B)} {μ : ι → ℤ} (h : Valid R μ)
    (x y : R) : weight μ (x + y).val = weight μ x.val * weight μ y.val := by
  rw [weight_prod, weight_prod, weight_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  change (if x.val i + y.val i = 1 then -μ i else 1) = _
  rcases bit (x.val i) with hx | hx <;> rcases bit (y.val i) with hy | hy <;>
    simp [hx, hy, show (1 : B) + 1 = 0 by decide]
  exact (show μ i * μ i = 1 by rw [← pow_two]; exact h _ x.property i (mem_supp.mpr hx)).symm

theorem weight_sign {R : Submodule B (ι → B)} {μ : ι → ℤ} (h : Valid R μ)
    (x : R) : weight μ x.val = 1 ∨ weight μ x.val = -1 := by
  apply sq_eq_one_iff.mp
  rw [pow_two, ← weight_add h x x]
  have hz : x + x = 0 := by
    ext i
    change x.val i + x.val i = 0
    rcases bit (x.val i) with hi|hi <;> rw [hi] <;> decide
  rw [hz]
  simp [weight, epsilon, supp]

def Match (R : Submodule B (ι → B)) (μ : ι → ℤ) : Prop :=
  ∀ x ∈ R, epsilon μ x = (-1) ^ (supp x).card

theorem weight_one_iff (μ : ι → ℤ) (x : ι → B) :
    weight μ x = 1 ↔ epsilon μ x = (-1) ^ (supp x).card := by
  rw [weight]
  rcases neg_one_pow_eq_or ℤ (supp x).card with he|he <;> rw [he] <;> simp [neg_eq_iff_eq_neg]

/-- The exact dichotomy after summing, CP20 lines 232–241. -/
theorem correction_eq {R : Submodule B (ι → B)} {μ : ι → ℤ} (hv : Valid R μ) :
    correction R μ =
      if Match R μ then (2 : ℤ) ^ Module.finrank B R else 0 := by
  classical
  rcases CP20.classSum (vectors R) (fun x => weight μ x.val) (· + ·)
    (fun a _ => translate_perm R a) (fun x _ => weight_sign hv x)
    (fun a _ x => weight_add hv a x) with ⟨h,e⟩ | ⟨⟨x,_,hx⟩,e⟩
  · have good : Match R μ := fun y hy =>
      (weight_one_iff μ y).mp (h ⟨y,hy⟩ (mem_vectors _ _))
    rw [ite_eq_left good, correction, e, vectors_length]
    simp
  · have bad : ¬ Match R μ := fun good =>
      (show (1 : ℤ) ≠ -1 by decide)
        (((weight_one_iff μ _).mpr (good _ x.property)).symm.trans hx)
    rw [ite_eq_right bad]
    exact e

end CP20.Parity
