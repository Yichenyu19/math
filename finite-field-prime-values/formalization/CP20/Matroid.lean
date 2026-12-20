import CP20.Parity

/-!
# CP20, Corollary 2.3: linear algebra

This module does not assume the wanted conclusion about the correction. The last
lemma in the file is an implication: its input is the product law for all
relations. A separate polynomial argument must provide that input.
-/
noncomputable section
namespace CP20.Parity
open scoped Classical

variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module B V]

theorem columns_range (v : ι → V) :
    LinearMap.range (columns v) = Submodule.span B (Set.range v) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [columns_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span (Set.mem_range_self i)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    simp [columns, Pi.single_apply]

theorem relation_dim (v : ι → V) :
    Module.finrank B (LinearMap.ker (columns v)) =
      Fintype.card ι - Module.finrank B (Submodule.span B (Set.range v)) := by
  have h := (columns v).finrank_range_add_finrank_ker
  rw [columns_range, Module.finrank_fintype_fun_eq_card] at h
  omega

theorem relation_count (v : ι → V) :
    (vectors (LinearMap.ker (columns v))).length =
      2 ^ (Fintype.card ι - Module.finrank B (Submodule.span B (Set.range v))) := by
  rw [vectors_length, relation_dim]

def EvenRelations (v : ι → V) : Prop :=
  ∀ x ∈ LinearMap.ker (columns v), Even (supp x).card

/-- Factoring a linear functional through a column map, without assuming that
the columns span the entire ambient field. -/
theorem extend_via_kernel {E : Type} [AddCommGroup E] [Module B E]
    (L : E →ₗ[B] V) (S : E →ₗ[B] B)
    (h : ∀ x, L x = 0 → S x = 0) : ∃ φ : V →ₗ[B] B, ∀ x, φ (L x) = S x := by
  obtain ⟨g,hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨φ,hφ⟩ := (S.comp g).exists_extend
  refine ⟨φ, fun x => ?_⟩
  have hh : L (g (L.rangeRestrict x)) = L x :=
    congrArg Subtype.val (LinearMap.congr_fun hg (L.rangeRestrict x))
  have heq := h (g (L.rangeRestrict x) - x) (by rw [map_sub, hh, sub_self])
  rw [map_sub, sub_eq_zero] at heq
  exact (LinearMap.congr_fun hφ (L.rangeRestrict x)).trans heq

theorem even_iff_functional (v : ι → V) :
    EvenRelations v ↔ ∃ φ : V →ₗ[B] B, ∀ i, φ (v i) = 1 := by
  classical
  constructor
  · intro he
    let S := columns (fun _ : ι => (1 : B))
    have hs : ∀ x, columns v x = 0 → S x = 0 := by
      intro x hx
      rw [show S x = _ from columns_apply (fun _ : ι => (1 : B)) x]
      simpa using (he x (LinearMap.mem_ker.mpr hx)).natCast_zmod_two
    obtain ⟨φ,hφ⟩ := extend_via_kernel (columns v) S hs
    exact ⟨φ,fun i => by simpa [S, columns, Pi.single_apply] using hφ (Pi.single i 1)⟩
  · rintro ⟨φ,hφ⟩ x hx
    apply ZMod.natCast_eq_zero_iff_even.mp
    have h := congrArg φ ((mem_ker_iff v x).mp hx)
    simpa [map_sum,hφ] using h

/-- A hyperplane not through the origin is the fibre at one of a nonzero
functional. The empty family is allowed in a nontrivial ambient space. -/
def InAffineHyperplane (v : ι → V) : Prop :=
  ∃ φ : V →ₗ[B] B, φ ≠ 0 ∧ ∀ i, φ (v i) = 1

theorem even_iff_hyperplane [Nontrivial V] (v : ι → V) :
    EvenRelations v ↔ InAffineHyperplane v := by
  rw [even_iff_functional]
  constructor
  · rintro ⟨φ,hφ⟩
    cases isEmpty_or_nonempty ι with
    | inl h =>
      obtain ⟨ψ,hψ⟩ := exists_ne (0 : V →ₗ[B] B)
      exact ⟨ψ,hψ,fun i => (h.false i).elim⟩
    | inr h =>
      obtain ⟨i⟩ := h
      exact ⟨φ,fun he => by simpa [he] using hφ i,hφ⟩
  · rintro ⟨φ,_,h⟩
    exact ⟨φ,h⟩

theorem subset_form [DecidableEq ι] (v : ι → V) :
    EvenRelations v ↔ ∀ H : Finset ι, (∑ i ∈ H, v i) = 0 → Even H.card := by
  constructor
  · intro he H hH
    let x : ι → B := fun i => if i ∈ H then 1 else 0
    have hs : supp x = H := by ext i; simp [x]
    have hm : x ∈ LinearMap.ker (columns v) :=
      (mem_ker_iff v x).mpr (hs.symm ▸ hH)
    exact hs ▸ he x hm
  · intro h x hx
    exact h _ ((mem_ker_iff v x).mp hx)

theorem match_iff_of_law (v : ι → V) (μ : ι → ℤ) (f n : ℕ)
    (law : ∀ x ∈ LinearMap.ker (columns v),
      epsilon μ x = predicted f n ^ (supp x).card) :
    Match (LinearMap.ker (columns v)) μ ↔ Odd (f * (n / 2)) ∨ EvenRelations v := by
  by_cases h : f * (n / 2) % 2 = 0
  · have hp : predicted f n = 1 := ite_eq_left h
    have hno : ¬Odd (f * (n / 2)) := by rw [Nat.odd_iff]; omega
    simp only [Match, EvenRelations, hno, false_or]
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    rw [law x hx, hp, one_pow, eq_comm]
    exact neg_one_pow_eq_one_iff_even (by decide)
  · have hp : predicted f n = -1 := ite_eq_right h
    have ho : Odd (f * (n / 2)) := by rw [Nat.odd_iff]; omega
    exact iff_of_true (fun x hx => by rw [law x hx, hp]) (.inl ho)

/-- The sign-law premise is kept visible until it is discharged by §2. -/
theorem correction_of_law (v : ι → V) (μ : ι → ℤ) (f n : ℕ)
    (hv : Valid (LinearMap.ker (columns v)) μ)
    (law : ∀ x ∈ LinearMap.ker (columns v),
      epsilon μ x = predicted f n ^ (supp x).card) :
    correction (LinearMap.ker (columns v)) μ =
      if Odd (f * (n / 2)) ∨ EvenRelations v then
        (2 : ℤ) ^ (Fintype.card ι - Module.finrank B (Submodule.span B (Set.range v)))
      else 0 := by
  rw [correction_eq hv, match_iff_of_law v μ f n law, relation_dim]
  split <;> simp_all

end CP20.Parity
