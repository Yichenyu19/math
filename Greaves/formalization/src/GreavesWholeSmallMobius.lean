import GreavesWholeWindowCover
import GreavesActualSmallMobiusLimit
import GreavesDefectLimits
import GreavesSortedPackets

/-! The actual small-packet U kernel satisfies the level-one
Möbius identity globally over the common ordered reference. -/

open Set Filter Finset Real MeasureTheory
open scoped ENNReal NNReal Topology BigOperators

namespace GreavesMertens

theorem restrictCoordinates_ae {I X : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] (T : Finset I) (ρ : Measure X) [SigmaFinite ρ] :
    Measure.QuasiMeasurePreserving (fun z : I → X => fun i : T => z i)
      (Measure.pi (fun _ : I => ρ)) (Measure.pi (fun _ : T => ρ)) := by
  have h := (measurePreserving_piEquivPiSubtypeProd (fun _ : I => ρ) (fun i => i ∈ T)).quasiMeasurePreserving
  rw [Subsingleton.elim (Subtype.fintype (fun i => i ∈ T)) (Finset.Subtype.fintype T)] at h
  exact (Measure.quasiMeasurePreserving_fst).comp h

theorem selectedSmallLimit_density {I : Type*} [Fintype I] [LinearOrder I]
    (lim : (n : ℕ) → Bool → FiniteMeasure (Fin n → ℝ)) (T : Finset I) (sgn : Bool) :
    ∀ᵐ z ∂Measure.pi (fun _ : T => smallPrimeReference),
      (selectedSmallLimit lim T sgn : Measure (T → ℝ)).rnDeriv
        (Measure.pi (fun _ : T => smallPrimeReference)) z =
      (lim T.card sgn : Measure (Fin T.card → ℝ)).rnDeriv (orderedSmallReference T.card)
        (fun i => z ((T.orderIsoOfFin rfl) i)) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : T => ℝ) (T.orderIsoOfFin rfl).toEquiv
  have hmap := e.measurableEmbedding.rnDeriv_map (lim T.card sgn : Measure (Fin T.card → ℝ))
    (orderedSmallReference T.card)
  have hρ : (orderedSmallReference T.card).map e = Measure.pi (fun _ : T => smallPrimeReference) := by
    unfold orderedSmallReference e
    exact Measure.pi_map_piCongrLeft (T.orderIsoOfFin rfl).toEquiv (fun _ : T => smallPrimeReference)
  rw [← hρ,e.measurableEmbedding.ae_map_iff]
  unfold selectedSmallLimit
  simp only [FiniteMeasure.toMeasure_map]
  filter_upwards [hmap] with z hz
  rw [hz]
  congr 1
  funext j
  exact (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : T => ℝ) (T.orderIsoOfFin rfl).toEquiv z j).symm

theorem whole_small_mobius_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (D h₀ B δ : ι → ℝ) (S E : ι → Finset ℕ) (θ : ι → ℕ → ℝ) (c : ι → Finset ℕ → ℝ)
    (hD : Tendsto D l atTop) (hh₀ : Tendsto h₀ l (𝓝 0))
    (hg : ∀ᶠ j in l, PrimeSignData (D j) (h₀ j) (B j) (δ j) (S j) (E j) (θ j) (c j))
    (lim : (k : ℕ) → Bool → FiniteMeasure (Fin k → ℝ))
    (hlim : ∀ k b, Tendsto (fun j => actualSmallOrdered (D j) (S j) (E j) (θ j) (c j) k b) l (𝓝 (lim k b)))
    (k : ℕ) :
    ∀ᵐ z ∂orderedSmallReference k, 1 < ∑ i, z i →
      GreavesSecondOrder.packetMobius
        (GreavesSecondOrder.kernelOnPacket
          (fun j y => ((lim j true : Measure (Fin j → ℝ)).rnDeriv (orderedSmallReference j) y).toReal -
            ((lim j false : Measure (Fin j → ℝ)).rnDeriv (orderedSmallReference j) y).toReal) z) Finset.univ = 0 := by
  classical
  let p (z : Fin k → ℝ) :=
    1 < ∑ i, z i →
      (∑ T : Finset (Fin k), (-1:ℝ)^(k-T.card) *
        (((selectedSmallLimit lim T true : Measure (T → ℝ)).rnDeriv
            (Measure.pi (fun _ : T => smallPrimeReference)) (fun i => z i)).toReal -
         ((selectedSmallLimit lim T false : Measure (T → ℝ)).rnDeriv
            (Measure.pi (fun _ : T => smallPrimeReference)) (fun i => z i)).toReal)) = 0
  have hp : ∀ᵐ z ∂orderedSmallReference k, p z := by
    apply ae_small_from_all_windows
    intro n
    let a := windowLower n
    let b := windowUpper n
    let ρ := primeReferenceWindow a b (windowLower_pos n)
    have h0 := actual_small_mobius_window_limit D h₀ B δ S E θ c hD hh₀ hg lim hlim k
      (windowLower_pos n) (windowLower_le_upper n) (windowUpper_lt n).le
    have he (T : Finset (Fin k)) (b' : Bool) : ∀ᵐ z ∂Measure.pi (fun _ : Fin k => (ρ : Measure ℝ)),
        (selectedSmallLimit lim T b' : Measure (T → ℝ)).rnDeriv
          (Measure.pi (fun _ : T => (ρ : Measure ℝ))) (fun i => z i) =
        (selectedSmallLimit lim T b' : Measure (T → ℝ)).rnDeriv
          (Measure.pi (fun _ : T => smallPrimeReference)) (fun i => z i) := by
      have hW (μ : Measure (T → ℝ)) [SigmaFinite μ] :
          μ.rnDeriv (Measure.pi (fun _ : T => (ρ : Measure ℝ)))
          =ᵐ[Measure.pi (fun _ : T => (ρ : Measure ℝ))]
          μ.rnDeriv (Measure.pi (fun _ : T => smallPrimeReference)) := by
        have hρW : (ρ : Measure ℝ) = smallPrimeReference.restrict (Set.Ioc a b) :=
          (smallPrimeReference_restrict_eq (windowLower_pos n) (windowUpper_lt n)).symm
        simp_rw [hρW]
        exact rnDeriv_product_reference_window _ _ measurableSet_Ioc
      exact (restrictCoordinates_ae T (ρ : Measure ℝ)).ae (hW (selectedSmallLimit lim T b' : Measure (T → ℝ)))
    filter_upwards [h0,ae_all_iff.mpr (fun T => he T true),ae_all_iff.mpr (fun T => he T false)]
      with z hz hzT hzF hW hsize
    simp only [ρ,a,b] at hzT hzF
    simpa only [hzT,hzF] using (hz (show z ∈ smallOversizeWindow a b from ⟨hW,hsize⟩))
  have hR (T : Finset (Fin k)) (sgn : Bool) := (restrictCoordinates_ae T smallPrimeReference).ae
    (selectedSmallLimit_density lim T sgn)
  filter_upwards [hp,ae_all_iff.mpr (fun T => hR T true),ae_all_iff.mpr (fun T => hR T false)]
    with z hz hu hd hsize
  have hm := hz hsize
  unfold GreavesSecondOrder.packetMobius GreavesSecondOrder.kernelOnPacket GreavesSecondOrder.sortedPacket
    GreavesSecondOrder.packetOrderEmb
  rw [Finset.powerset_univ,Finset.card_univ,Fintype.card_fin]
  simpa only [hu,hd,Finset.coe_orderIsoOfFin_apply,Finset.orderEmbOfFin_apply] using hm

theorem OrderedDefectLimits.small_mobius (s : ActualR36DefectSequence) (L : OrderedDefectLimits s) (k : ℕ) :
    ∀ᵐ z ∂orderedSmallReference k, 1 < ∑ i, z i →
      GreavesSecondOrder.packetMobius (GreavesSecondOrder.kernelOnPacket L.d z) Finset.univ = 0 := by
  exact whole_small_mobius_limit (fun j => (s.D j : ℝ)) defectVanishing defectCutoff defectVanishing
     s.deleted s.exceptions s.probabilities s.coefficients (s.D_tendsto.mono_left L.refines)
     (tendsto_defectVanishing.mono_left L.refines) (Eventually.of_forall fun j => (s.normalized j).1)
     L.U L.small_tendsto k

#print axioms whole_small_mobius_limit
#print axioms OrderedDefectLimits.small_mobius
end GreavesMertens
