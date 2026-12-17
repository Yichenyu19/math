import GreavesCommonReferenceProducts

/-! Global extraction plus compatible open-window bounds gives the
local Möbius identity for the Radon–Nikodym densities.  The auxiliary
free prime reference laws are the only window-restricted pieces.
The selected signed measures need not converge after cutting the
sharp boundary of a window. -/

open Set Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal BigOperators

namespace GreavesMertens

theorem window_mobius_signed_limit {I ι : Type*} [Fintype I] [DecidableEq I]
    {l : Filter ι} [l.NeBot] (P : ι → Type*) [∀ j, Fintype (P j)] [∀ j, DecidableEq (P j)]
    (x : ∀ j, P j → ℝ) (w v : ∀ j, P j → ℝ≥0) (F : ∀ j, Finset (P j) → ℝ)
    (ε : ι → ℝ≥0) (L C : ℝ≥0) (hL : 1 ≤ L) (he : Tendsto ε l (𝓝 0))
    {G : Set (I → ℝ)} (hG : IsOpen G)
    (hgood : ∀ᶠ j in l,
      (∀ p, v j p ≤ ε j) ∧ (∑ p : P j, v j p) ≤ L ∧
      (∀ (T : Finset I) b, (selectedTupleAtoms (x j) (w j) (F j) T b).mass ≤ C) ∧
      ∀ z : I → P j, (x j ∘ z) ∈ G →
        (∀ i, v j (z i) = w j (z i)) ∧
        (Function.Injective z → (∑ T : Finset I, (-1:ℝ)^(Fintype.card I-T.card)*F j (T.image z)) = 0))
    (ρ : FiniteMeasure ℝ) (hρ : Tendsto (fun j => oneAtomLaw (x j) (v j)) l (𝓝 ρ))
    (limit : (T : Finset I) → Bool → FiniteMeasure (T → ℝ))
    (hlim : ∀ T b, Tendsto (fun j => selectedTupleAtoms (x j) (w j) (F j) T b) l (𝓝 (limit T b))) :
    ∀ᵐ z ∂Measure.pi (fun _ : I => (ρ : Measure ℝ)), z ∈ G →
      (∑ T : Finset I, (-1:ℝ)^(Fintype.card I-T.card) *
        (((limit T true : Measure (T → ℝ)).rnDeriv (Measure.pi (fun _ : T => (ρ : Measure ℝ)))
            (fun i => z i)).toReal -
         ((limit T false : Measure (T → ℝ)).rnDeriv (Measure.pi (fun _ : T => (ρ : Measure ℝ)))
            (fun i => z i)).toReal)) = 0 := by
  classical
  let ref : FiniteMeasure (I → ℝ) := FiniteMeasure.pi (fun _ : I => ρ)
  let lift (b : Bool) (T : Finset I) := packetLift (subsetMerge T) (limit T b)
    (FiniteMeasure.pi (fun _ : Remaining T => ρ))
  let pre (b : Bool) (T : Finset I) (j : ι) := windowSubsetSignedLift (x j) (w j) (v j) (F j) b T
  let err (j : ι) := (windowTupleCollisionError (x j) (w j) (v j) (F j) : FiniteMeasure (I → ℝ))
  have hbound :
      ∀ᶠ j in l, (err j).mass ≤ ε j * (2 * (Fintype.card (Finset I) : ℝ≥0) *
         (Fintype.card I : ℝ≥0)^2 * L^(Fintype.card I) * C) := by
    filter_upwards [hgood] with j hj
    by_cases hp : Nonempty (P j)
    · exact window_total_collision_mass_le (x j) (w j) (v j) (F j) (Classical.choice hp) (ε j) L C hj.1 hL hj.2.1 hj.2.2.1
    · have hzi (z : I → P j) : Function.Injective z := fun i _ _ => hp ⟨z i⟩ |>.elim
      simp [err,windowTupleCollisionError,finiteAtoms_mass,hzi]
  have herr : Tendsto (fun j => (err j).mass) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_mul] using he.mul_const _) (.of_forall fun _ => zero_le) hbound
  have hpre (b : Bool) (T : Finset I) : Tendsto (pre b T) l (𝓝 (lift b T)) := by
    unfold pre lift windowSubsetSignedLift
    simp_rw [freeTupleAtoms_eq_pi]
    exact packetLift_tendsto (subsetMerge T) (subsetMerge_continuous T) (hlim T b)
      (finiteMeasure_pi_const_tendsto hρ)
  have hh := local_alternating_density_vanishes Finset.univ subsetMobiusParity hG (pre true) (pre false)
    (lift true) (lift false) (fun T _ => hpre true T) (fun T _ => hpre false T) err herr
    (hlocal:=by
      filter_upwards [hgood] with j hj
      exact window_actual_local_mobius_comparison (x j) (w j) (v j) (F j) hG.measurableSet
        (fun z hz => (hj.2.2.2 z hz).1) (fun z hz => (hj.2.2.2 z hz).2)) (ref : Measure (I → ℝ))
  have hproj (T : Finset I) :
      ∀ᵐ z ∂(ref : Measure (I → ℝ)),
        ((lift true T : Measure (I → ℝ)).rnDeriv ref z).toReal -
        ((lift false T : Measure (I → ℝ)).rnDeriv ref z).toReal =
        ((limit T true : Measure (T → ℝ)).rnDeriv (Measure.pi (fun _ : T => (ρ : Measure ℝ)))
          (fun i => z i)).toReal -
        ((limit T false : Measure (T → ℝ)).rnDeriv (Measure.pi (fun _ : T => (ρ : Measure ℝ)))
          (fun i => z i)).toReal := by
    have hr := packetLift_signed_reference_density (subsetMerge T) (limit T true) (limit T false)
      (FiniteMeasure.pi (fun _ : Remaining T => ρ)) (Measure.pi (fun _ : T => (ρ : Measure ℝ)))
    have hRef : ((Measure.pi (fun _ : T => (ρ : Measure ℝ))).prod
        (FiniteMeasure.pi (fun _ : Remaining T => ρ) : Measure (Remaining T → ℝ))).map (subsetMerge T) = (ref : Measure (I → ℝ)) :=
      reference_subsetMerge_eq T ρ
    rw [hRef] at hr
    change _ at hr
    exact hr
  have hp : ∀ᵐ z ∂(ref : Measure (I → ℝ)), ∀ T, _ := ae_all_iff.mpr hproj
  filter_upwards [hh,hp] with z hz hprojz hzG
  have h := hz hzG
  simpa only [hprojz,subsetMobiusParity_to_real] using h

#print axioms window_mobius_signed_limit
end GreavesMertens
