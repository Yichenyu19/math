import GreavesMarkedSubsetLift

/-! Local marked signed Möbius passage with the very same extracted
joint correction measures and the same whole marked axis reference. -/

open Set Filter Finset Real MeasureTheory
open scoped ENNReal NNReal Topology BigOperators

namespace GreavesMertens

theorem window_marked_mobius_signed_limit {I ι : Type*} [Fintype I] [DecidableEq I]
    {l : Filter ι} [l.NeBot] (P Q : ι → Type*) [∀ j, Fintype (P j)] [∀ j, Fintype (Q j)]
    [∀ j, DecidableEq (P j)]
    (x : ∀ j, P j → ℝ) (b : ∀ j, Q j → ℝ) (w v : ∀ j, P j → ℝ≥0)
    (t : ∀ j, Q j → ℝ≥0) (F : ∀ j, Q j → Finset (P j) → ℝ)
    {G : Set (ℝ × (I → ℝ))} (hG : IsOpen G)
    (hgood : ∀ᶠ j in l, ∀ q (z : I → P j), (b j q,x j ∘ z) ∈ G →
      (∀ i, v j (z i) = w j (z i)) ∧ Function.Injective z ∧
      ((∑ T : Finset I, (-1:ℝ)^(Fintype.card I-T.card)*F j q (T.image z)) = 0))
    (ρ : FiniteMeasure ℝ) (hρ : Tendsto (fun j => oneAtomLaw (x j) (v j)) l (𝓝 ρ))
    (β : Measure ℝ) [SigmaFinite β]
    (limit : (T : Finset I) → Bool → FiniteMeasure (ℝ × (T → ℝ)))
    (hlim : ∀ T sign, Tendsto (fun j => selectedMarkedAtoms (x j) (b j) (w j) (t j) (F j) T sign) l
        (𝓝 (limit T sign))) :
    ∀ᵐ z ∂β.prod (Measure.pi (fun _ : I => (ρ : Measure ℝ))), z ∈ G →
      (∑ T : Finset I, (-1:ℝ)^(Fintype.card I-T.card) *
         (((limit T true : Measure (ℝ × (T → ℝ))).rnDeriv
            (β.prod (Measure.pi (fun _ : T => (ρ : Measure ℝ)))) (z.1,fun i => z.2 i)).toReal -
         ((limit T false : Measure (ℝ × (T → ℝ))).rnDeriv
            (β.prod (Measure.pi (fun _ : T => (ρ : Measure ℝ)))) (z.1,fun i => z.2 i)).toReal)) = 0 := by
  classical
  let ref : Measure (ℝ × (I → ℝ)) := β.prod (Measure.pi (fun _ : I => (ρ : Measure ℝ)))
  let lift (sign : Bool) (T : Finset I) := packetLift (markedSubsetMerge T) (limit T sign)
    (FiniteMeasure.pi (fun _ : Remaining T => ρ))
  let pre (sign : Bool) (T : Finset I) (j : ι) := windowMarkedSubsetLift (x j) (b j) (w j) (v j) (t j) (F j) T sign
  let err (_ : ι) : FiniteMeasure (ℝ × (I → ℝ)) := 0
  have hpre (sign : Bool) (T : Finset I) : Tendsto (pre sign T) l (𝓝 (lift sign T)) := by
    unfold pre lift windowMarkedSubsetLift
    simp_rw [freeTupleAtoms_eq_pi]
    exact packetLift_tendsto (markedSubsetMerge T) (markedSubsetMerge_continuous T) (hlim T sign)
      (finiteMeasure_pi_const_tendsto hρ)
  have hh := local_alternating_density_vanishes Finset.univ subsetMobiusParity hG (pre true) (pre false)
    (lift true) (lift false) (fun T _ => hpre true T) (fun T _ => hpre false T) err
    (by simpa only [err,FiniteMeasure.zero_mass] using (tendsto_const_nhds : Tendsto (fun _ : ι => (0:ℝ≥0)) l (𝓝 0)))
    (hlocal:=by
      filter_upwards [hgood] with j hj
      have h := marked_actual_local_mobius_comparison (x j) (b j) (w j) (v j) (t j) (F j) hG.measurableSet
        (fun q z hz => (hj q z hz).1) (fun q z hz => (hj q z hz).2.1) (fun q z hz _ => (hj q z hz).2.2)
      exact ⟨by simpa only [err,add_zero] using h.le,by simpa only [err,add_zero] using h.ge⟩) ref
  have hproj (T : Finset I) :
      ∀ᵐ z ∂ref,
        ((lift true T : Measure (ℝ × (I → ℝ))).rnDeriv ref z).toReal -
        ((lift false T : Measure (ℝ × (I → ℝ))).rnDeriv ref z).toReal =
        ((limit T true : Measure (ℝ × (T → ℝ))).rnDeriv (β.prod (Measure.pi (fun _ : T => (ρ : Measure ℝ))))
          (z.1,fun i => z.2 i)).toReal -
        ((limit T false : Measure (ℝ × (T → ℝ))).rnDeriv (β.prod (Measure.pi (fun _ : T => (ρ : Measure ℝ))))
          (z.1,fun i => z.2 i)).toReal := by
    have hr := packetLift_signed_reference_density (markedSubsetMerge T) (limit T true) (limit T false)
      (FiniteMeasure.pi (fun _ : Remaining T => ρ)) (β.prod (Measure.pi (fun _ : T => (ρ : Measure ℝ))))
    have hRef := marked_subset_signed_reference T ρ β
    rw [hRef] at hr
    exact hr
  have hp : ∀ᵐ z ∂ref, ∀ T, _ := ae_all_iff.mpr hproj
  filter_upwards [hh,hp] with z hz hprojz hzG
  have h := hz hzG
  simpa only [hprojz,subsetMobiusParity_to_real] using h

#print axioms window_marked_mobius_signed_limit
end GreavesMertens
