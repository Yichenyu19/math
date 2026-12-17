import GreavesWindowDensityCompatibility

/-! Common global σ-finite references of the R36 signed packet
kernels: dx/x for small coordinates and db/(1-b) for the mark. -/

open Set Real MeasureTheory Filter
open scoped ENNReal NNReal

namespace GreavesMertens

noncomputable def smallPrimeReference : Measure ℝ :=
  (volume.restrict (Set.Ioo 0 (1/2))).withDensity (fun x => ENNReal.ofReal (1/x))

noncomputable def markPrimeReference : Measure ℝ :=
  (volume.restrict (Set.Ioo 0 (1/2))).withDensity (fun b => ENNReal.ofReal (1/(1-b)))

instance : SigmaFinite smallPrimeReference := by unfold smallPrimeReference; infer_instance
instance : SigmaFinite markPrimeReference := by unfold markPrimeReference; infer_instance

noncomputable def orderedSmallReference (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => smallPrimeReference)

noncomputable def orderedCorrectionReference (k : ℕ) : Measure (ℝ × (Fin k → ℝ)) :=
  markPrimeReference.prod (orderedSmallReference k)

instance (k : ℕ) : SigmaFinite (orderedSmallReference k) := by unfold orderedSmallReference; infer_instance
instance (k : ℕ) : SigmaFinite (orderedCorrectionReference k) := by unfold orderedCorrectionReference; infer_instance

theorem smallPrimeReference_restrict_eq {a b : ℝ} (ha : 0 < a) (hb : b < 1/2) :
    smallPrimeReference.restrict (Set.Ioc a b) = (primeReferenceWindow a b ha : Measure ℝ) := by
  unfold smallPrimeReference
  rw [restrict_withDensity measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc]
  have hs : Set.Ioc a b ∩ Set.Ioo (0:ℝ) (1/2) = Set.Ioc a b :=
    Set.inter_eq_left.mpr fun p hp => ⟨ha.trans hp.1,hp.2.trans_lt hb⟩
  rw [hs]
  rfl

theorem smallPrimeReference_absolute : smallPrimeReference ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

theorem markPrimeReference_absolute : markPrimeReference ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

instance : NullSingletonClass smallPrimeReference :=
  ⟨fun x => smallPrimeReference_absolute (measure_singleton x)⟩

instance : NullSingletonClass markPrimeReference :=
  ⟨fun x => markPrimeReference_absolute (measure_singleton x)⟩

#print axioms smallPrimeReference_restrict_eq
#print axioms smallPrimeReference_absolute
#print axioms markPrimeReference_absolute
end GreavesMertens
