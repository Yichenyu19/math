import GreavesWindowMobiusLimit

/-! Marked subset lifts: the large-prime mark is an old coordinate,
not one of the free small variables.  On the open off-diagonal
region, the true labels are distinct at every atomic test point. -/

open Set Filter Finset Real MeasureTheory
open scoped ENNReal NNReal Topology BigOperators

namespace GreavesMertens

noncomputable def markedSubsetMerge {I : Type*} [DecidableEq I] (T : Finset I) :
    ((ℝ × (T → ℝ)) × (Remaining T → ℝ)) ≃ᵐ (ℝ × (I → ℝ)) :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl ℝ).prodCongr (subsetMerge T))

theorem markedSubsetMerge_continuous {I : Type*} [DecidableEq I] (T : Finset I) :
    Continuous (markedSubsetMerge T) :=
  continuous_fst.fst.prodMk ((subsetMerge_continuous T).comp (continuous_fst.snd.prodMk continuous_snd))

variable {I P Q : Type*} [Fintype I] [Fintype P] [Fintype Q] [DecidableEq I] [DecidableEq P]

noncomputable def selectedMarkedAtoms (x : P → ℝ) (b : Q → ℝ) (w : P → ℝ≥0) (t : Q → ℝ≥0)
    (F : Q → Finset P → ℝ) (T : Finset I) (positive : Bool) : FiniteMeasure (ℝ × (T → ℝ)) :=
  finiteAtoms Finset.univ (fun qz : Q × (T → P) => (b qz.1,x ∘ qz.2))
    (fun qz => t qz.1 * selectedTupleWeight w (F qz.1) positive qz.2)

noncomputable def windowMarkedSubsetLift (x : P → ℝ) (b : Q → ℝ) (w v : P → ℝ≥0) (t : Q → ℝ≥0)
    (F : Q → Finset P → ℝ) (T : Finset I) (positive : Bool) : FiniteMeasure (ℝ × (I → ℝ)) :=
  packetLift (markedSubsetMerge T) (selectedMarkedAtoms x b w t F T positive) (freeTupleAtoms x v T)

theorem window_marked_lift_as_atoms (x : P → ℝ) (b : Q → ℝ) (w v : P → ℝ≥0) (t : Q → ℝ≥0)
    (F : Q → Finset P → ℝ) (T : Finset I) (positive : Bool) :
    windowMarkedSubsetLift x b w v t F T positive =
      finiteAtoms Finset.univ (fun qz : Q × (I → P) => (b qz.1,x ∘ qz.2))
        (fun qz => t qz.1 * windowLiftWeight w v (F qz.1) T positive qz.2) := by
  classical
  unfold windowMarkedSubsetLift selectedMarkedAtoms freeTupleAtoms
  rw [finiteAtoms_lift_exact,Finset.univ_product_univ]
  unfold finiteAtoms
  let e := Equiv.piEquivPiSubtypeProd (fun i : I => i ∈ T) (fun _ => P)
  let e' := ((Equiv.refl Q).prodCongr e).trans (Equiv.prodAssoc Q (T → P) (Remaining T → P)).symm
  rw [← e'.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  have hp : (subsetMerge T) (x ∘ (e a.2).1,x ∘ (e a.2).2) = x ∘ a.2 := by
    funext i
    simp only [subsetMerge,MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,e,Equiv.piEquivPiSubtypeProd_apply]
    split_ifs <;> rfl
  change ((t a.1 * selectedTupleWeight w (F a.1) positive (e a.2).1) * tupleProductWeight v (e a.2).2) •
      finiteAtom (b a.1, subsetMerge T (x ∘ (e a.2).1,x ∘ (e a.2).2)) =
      (t a.1 * windowLiftWeight w v (F a.1) T positive a.2) • finiteAtom (b a.1,x ∘ a.2)
  rw [hp,windowLiftWeight,mul_assoc]
  rfl

theorem marked_subset_signed_reference {I : Type*} [Fintype I] [DecidableEq I]
    (T : Finset I) (ρ : FiniteMeasure ℝ) (β : Measure ℝ) [SigmaFinite β] :
    ((β.prod (Measure.pi (fun _ : T => (ρ : Measure ℝ)))).prod
      (FiniteMeasure.pi (fun _ : Remaining T => ρ) : Measure (Remaining T → ℝ))).map (markedSubsetMerge T) =
      β.prod (Measure.pi (fun _ : I => (ρ : Measure ℝ))) := by
  unfold markedSubsetMerge
  rw [MeasurableEquiv.coe_trans,← Measure.map_map (MeasurableEquiv.measurable _) MeasurableEquiv.prodAssoc.measurable,
    Measure.prodAssoc_prod]
  change Measure.map (Prod.map id (subsetMerge T))
      (β.prod ((Measure.pi (fun _ : T => (ρ : Measure ℝ))).prod
        (FiniteMeasure.pi (fun _ : Remaining T => ρ) : Measure (Remaining T → ℝ)))) = _
  rw [← Measure.map_prod_map β _ measurable_id (subsetMerge T).measurable,
    Measure.map_id]
  congr 1
  exact reference_subsetMerge_eq T ρ

theorem marked_actual_local_mobius_comparison (x : P → ℝ) (b : Q → ℝ)
    (w v : P → ℝ≥0) (t : Q → ℝ≥0) (F : Q → Finset P → ℝ)
    {G : Set (ℝ × (I → ℝ))} (hG : MeasurableSet G)
    (hwv : ∀ q (z : I → P), (b q,x ∘ z) ∈ G → ∀ i, v (z i) = w (z i))
    (hinj : ∀ q (z : I → P), (b q,x ∘ z) ∈ G → Function.Injective z)
    (hidentity : ∀ q (z : I → P), (b q,x ∘ z) ∈ G → Function.Injective z →
       (∑ T : Finset I, (-1:ℝ)^(Fintype.card I-T.card)*F q (T.image z)) = 0) :
    let P₀ := alternatingPositive Finset.univ subsetMobiusParity
      (fun T : Finset I => windowMarkedSubsetLift x b w v t F T true) (fun T : Finset I => windowMarkedSubsetLift x b w v t F T false)
    let N₀ := alternatingNegative Finset.univ subsetMobiusParity
      (fun T : Finset I => windowMarkedSubsetLift x b w v t F T true) (fun T : Finset I => windowMarkedSubsetLift x b w v t F T false)
    (P₀ : Measure (ℝ × (I → ℝ))).restrict G = (N₀ : Measure (ℝ × (I → ℝ))).restrict G := by
  classical
  simp_rw [window_marked_lift_as_atoms]
  let x' (a : Q × (I → P)) := (b a.1,x ∘ a.2)
  let up (T : Finset I) (a : Q × (I → P)) :=
    t a.1 * windowLiftWeight w v (F a.1) T true a.2
  let dn (T : Finset I) (a : Q × (I → P)) :=
    t a.1 * windowLiftWeight w v (F a.1) T false a.2
  have hz : (finiteAtoms Finset.univ x' (fun _ => 0) : FiniteMeasure (ℝ × (I → ℝ))) = 0 := by
    unfold finiteAtoms
    simp
  have hh := atomic_mobius_local_error Finset.univ x' Finset.univ subsetMobiusParity up dn (fun _ => True) hG
    (by
      intro a _ ha _
      have hi := hinj a.1 a.2 ha
      simp_rw [up,dn,windowLiftWeight_eq_on w v (F a.1) _ _ a.2 (hwv a.1 a.2 ha),
        fullLiftWeight_of_injective w (F a.1) _ _ hi,NNReal.coe_mul,← mul_assoc,
        ← mul_sub,signedWeight_toNNReal_diff,subsetMobiusParity_to_real]
      simp_rw [mul_left_comm ((-1:ℝ)^_) (((t a.1 : ℝ)*(tupleProductWeight w a.2 : ℝ))) _]
      rw [← Finset.mul_sum,hidentity a.1 a.2 ha hi,mul_zero])
  simp only [ite_true,hz,add_zero] at hh
  exact le_antisymm hh.1 hh.2

#print axioms window_marked_lift_as_atoms
#print axioms marked_subset_signed_reference
#print axioms marked_actual_local_mobius_comparison
end GreavesMertens
