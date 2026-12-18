import CP20.OrbitRotations

/-!
# An invariant product at a nonmodular orbit

Averaging need not involve division: the orbit of a point under a
group acting through automorphisms has cardinality prime to p as
soon as the kernel has p-prime index.
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm MulAction Subgroup
namespace CP20.Monodromy
variable {p : ℕ}

theorem orbit_product {P L : Type} [CommGroup P] [Group L] [Finite P]
    (ρ : L →* MulAut P) (hidx : ¬p ∣ ρ.ker.index) (v : P) :
    ∃ O : Finset P, ¬p ∣ O.card ∧ (∀ u ∈ O, ∃ l : L, ρ l v = u) ∧
      ∀ l : L, ρ l (∏ u ∈ O, u) = ∏ u ∈ O, u := by
  let : MulAction L P := MulAction.compHom P ρ
  have hle : ρ.ker ≤ stabilizer L v := by
    intro l hl
    change ρ l = 1 at hl
    rw [mem_stabilizer_iff]
    change ρ l v = v
    rw [hl]
    rfl
  let O := (Set.toFinite (orbit L v)).toFinset
  have hm (x : P) : x ∈ O ↔ x ∈ orbit L v := Set.Finite.mem_toFinset _
  refine ⟨O,?_,fun u hu => mem_orbit_iff.mp ((hm u).mp hu),?_⟩
  · have hh := index_dvd_of_le hle
    rw [index_stabilizer,Set.ncard_eq_toFinset_card] at hh
    exact fun h => hidx (h.trans hh)
  intro l
  rw [map_prod]
  refine Finset.prod_equiv (ρ l).toEquiv ?_ (fun _ _ => rfl)
  intro i
  rw [hm,hm]
  change i ∈ orbit L v ↔ l • i ∈ orbit L v
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨l*g,mul_smul _ _ _⟩
  rintro ⟨g,hg⟩
  change g • v = l • i at hg
  exact mem_orbit_iff.mpr ⟨l⁻¹*g,by rw [mul_smul,hg,inv_smul_smul]⟩

theorem product_agrees {P α : Type} [CommGroup P] [MulAction P α]
    {v : P} {x : α} {O : Finset P} (h : ∀ u ∈ O, u • x = v • x) :
    (∏ u ∈ O, u) • x = v^O.card • x := by
  induction O using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,mul_comm,mul_smul,h a (Finset.mem_insert_self _ _),
      ← mul_smul,mul_comm,mul_smul,ih (fun u hu => h u (Finset.mem_insert_of_mem hu)),
      Finset.card_insert_of_notMem ha,pow_succ',mul_smul]

end CP20.Monodromy
