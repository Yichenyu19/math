import GreavesR36References

open Filter MeasureTheory Set
open scoped Topology ENNReal
noncomputable section
namespace GreavesMertens

def selectedMarkedLimit {I : Type*} [Fintype I] [LinearOrder I]
    (lim : (n : ℕ) → Bool → FiniteMeasure (ℝ × (Fin n → ℝ))) (T : Finset I) (sgn : Bool) :
    FiniteMeasure (ℝ × (T → ℝ)) :=
  (lim T.card sgn).map (fun z => (z.1,
    MeasurableEquiv.piCongrLeft (fun _ : T => ℝ) (T.orderIsoOfFin rfl).toEquiv z.2))

theorem selectedMarkedLimit_density {I : Type*} [Fintype I] [LinearOrder I]
    (lim : (n : ℕ) → Bool → FiniteMeasure (ℝ × (Fin n → ℝ))) (T : Finset I) (sgn : Bool) :
    ∀ᵐ z ∂markPrimeReference.prod (Measure.pi (fun _ : T => smallPrimeReference)),
      (selectedMarkedLimit lim T sgn : Measure (ℝ × (T → ℝ))).rnDeriv
        (markPrimeReference.prod (Measure.pi (fun _ : T => smallPrimeReference))) z =
      (lim T.card sgn : Measure (ℝ × (Fin T.card → ℝ))).rnDeriv (orderedCorrectionReference T.card)
        (z.1,fun i => z.2 ((T.orderIsoOfFin rfl) i)) := by
  let f := MeasurableEquiv.piCongrLeft (fun _ : T => ℝ) (T.orderIsoOfFin rfl).toEquiv
  let e := (MeasurableEquiv.refl ℝ).prodCongr f
  have hmap := e.measurableEmbedding.rnDeriv_map (lim T.card sgn : Measure (ℝ × (Fin T.card → ℝ)))
    (orderedCorrectionReference T.card)
  have hρ : (orderedCorrectionReference T.card).map e =
      markPrimeReference.prod (Measure.pi (fun _ : T => smallPrimeReference)) :=
    ((MeasurePreserving.id markPrimeReference).prod (measurePreserving_piCongrLeft
      (fun _ : T => smallPrimeReference) (T.orderIsoOfFin rfl).toEquiv)).map_eq
  rw [← hρ,e.measurableEmbedding.ae_map_iff]
  have he : (selectedMarkedLimit lim T sgn : Measure (ℝ × (T → ℝ))) =
      (lim T.card sgn : Measure _).map e := rfl
  rw [he]
  filter_upwards [hmap] with z hz
  rw [hz]
  have hh : (z.1,fun i => (e z).2 ((T.orderIsoOfFin rfl) i)) = z := by
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (T.orderIsoOfFin rfl).toEquiv z.2 j
  exact congrArg ((lim T.card sgn : Measure _).rnDeriv (orderedCorrectionReference T.card)) hh.symm

theorem restrictMarkedCoordinates_ae {I X Y : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] [MeasurableSpace Y] (T : Finset I)
    (ρ : Measure X) (β : Measure Y) [SigmaFinite ρ] [SigmaFinite β] :
    Measure.QuasiMeasurePreserving (fun z : Y × (I → X) => (z.1,fun i : T => z.2 i))
      (β.prod (Measure.pi (fun _ : I => ρ))) (β.prod (Measure.pi (fun _ : T => ρ))) := by
  let R := {i : I // i ∉ T}
  have h₁ := ((MeasurePreserving.id β).prod
    (measurePreserving_piEquivPiSubtypeProd (fun _ : I => ρ) (fun i => i ∈ T)))
  rw [Subsingleton.elim (Subtype.fintype (fun i => i ∈ T)) (Finset.Subtype.fintype T)] at h₁
  have h₂ := (measurePreserving_prodAssoc β (Measure.pi (fun _ : T => ρ))
    (Measure.pi (fun _ : R => ρ))).symm
  exact Measure.quasiMeasurePreserving_fst.comp (h₂.comp h₁).quasiMeasurePreserving

theorem rnDeriv_marked_reference_window {I X Y : Type*} [Fintype I]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure (Y × (I → X))) [SigmaFinite μ]
    (ρ : Measure X) (β : Measure Y) [SigmaFinite ρ] [SigmaFinite β] {W : Set X} (hW : MeasurableSet W) :
    μ.rnDeriv (β.prod (Measure.pi fun _ : I => ρ.restrict W))
      =ᵐ[β.prod (Measure.pi fun _ : I => ρ.restrict W)]
      μ.rnDeriv (β.prod (Measure.pi fun _ : I => ρ)) := by
  let S := Set.univ.pi (fun _ : I => W)
  have hS : MeasurableSet S := MeasurableSet.univ_pi (fun _ => hW)
  have he : β.prod (Measure.pi fun _ : I => ρ.restrict W) =
      (β.prod (Measure.pi fun _ : I => ρ)).restrict (Set.univ ×ˢ S) := by
    rw [← Measure.restrict_pi_pi, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [he]
  exact rnDeriv_reference_window _ _ (MeasurableSet.univ.prod hS)

#print axioms selectedMarkedLimit_density
#print axioms restrictMarkedCoordinates_ae
#print axioms rnDeriv_marked_reference_window
end GreavesMertens
