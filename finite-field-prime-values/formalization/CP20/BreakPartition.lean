import CP20.MiddleResidue

/-!
# A proposed half-partition cannot survive the residual pair action
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Monodromy
variable {K E : Type} [Field K] [Field E] [Algebra K E] {m t n : ℕ}
variable {a : K}

theorem distinct_partner (z : E) {A : Finset E} (ha : 2 < A.card) :
    ∃ w ∈ A, separate z w := by
  have hb : ({z,1-z} : Finset E).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
  obtain ⟨w,hw,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (hb.trans_lt ha)
  refine ⟨w,hw,?_⟩
  intro he
  have hf : (z-w)*(z+w-1) = 0 := by
    calc
      _ = z^2-z-(w^2-w) := by ring
      _ = _ := sub_eq_zero.mpr he
  apply hn
  rw [Finset.mem_insert,Finset.mem_singleton]
  rcases mul_eq_zero.mp hf with h|h
  · exact Or.inl (sub_eq_zero.mp h).symm
  exact Or.inr (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_zero.mp h)))

theorem middle_breaks_half [CharP E 2] [IsAlgClosed E] (ht : 2 ≤ t) (hm : t ≤ m)
    (ha : a ≠ 0) {x : Fin t → E} (hx : IsTranscendenceBasis K x)
    {A : Finset E} (hs : A ⊆ (middle a m n x).roots.toFinset)
    (hl : 2 < A.card) (hu : A.card < 2*m) :
    ∃ σ : E ≃ₐ[K] E, (∀ i, σ (x i) = x i) ∧
      ∃ z ∈ A, ∃ w ∈ A, separate z w ∧ σ z ∉ A ∧ σ w ∈ A ∧
        (middle a m n x).IsRoot (σ z) ∧ (middle a m n x).IsRoot (σ w) := by
  obtain ⟨hc,_,hp⟩ := middle_residue (n:=n) ht hm ha hx
  rw [Fintype.card_coe] at hc
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨w,hw,hw'⟩ := distinct_partner z hl
  obtain ⟨z',hz',hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (hu.trans_eq hc.symm)
  obtain ⟨w',hw'',hw'''⟩ := distinct_partner z' hl
  have hr (b : E) (hb : b ∈ (middle a m n x).roots.toFinset) :
      (middle a m n x).IsRoot b := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hb)
  obtain ⟨σ,hσ,hzσ,hwσ⟩ := hp z w z' w' (hr z (hs hz)) (hr w (hs hw))
    (hr z' hz') (hr w' (hs hw'')) hw' hw'''
  refine ⟨σ,hσ,z,hz,w,hw,hw',?_⟩
  rw [hzσ,hwσ]
  exact ⟨hn,hw'',hr _ hz',hr _ (hs hw'')⟩

theorem paper_no_halves [CharP K 2] (hm : 9 ≤ m) (ha : a ≠ 0)
    {A : Finset (Ambient K (m-7))}
    (hs : A ⊆ (middle a m n (coordinate K (m-7))).roots.toFinset) (hl : A.card = m) :
    ∃ σ : Ambient K (m-7) ≃ₐ[K] Ambient K (m-7),
      (∀ i, σ (coordinate K (m-7) i) = coordinate K (m-7) i) ∧
      ∃ z ∈ A, ∃ w ∈ A, σ z ∉ A ∧ σ w ∈ A := by
  obtain ⟨σ,hσ,z,hz,w,hw,_,hn,hi,_⟩ := middle_breaks_half
    (by omega) (by omega) ha (coordinate_basis K (m-7)) hs (by omega) (by omega)
  exact ⟨σ,hσ,z,hz,w,hw,hn,hi⟩

end CP20.Monodromy
