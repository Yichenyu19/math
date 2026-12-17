import GreavesWholeWindowCover
import GreavesActualMarkedMobiusLimit
import GreavesSelectedMarkedDensity
import GreavesOrderedVanishing
import GreavesSortedPackets
import GreavesMarkDiagonal

/-! Whole-reference marked correction level conditions after taking
the real signed RN densities. The negative correction disappears by
the previously checked true sign-loss theorem. -/

open Set Filter Finset Real MeasureTheory
open scoped ENNReal NNReal Topology BigOperators

namespace GreavesMertens

theorem whole_marked_mobius_off_diagonal {ι : Type*} {l : Filter ι} [l.NeBot]
    (D h₀ B δ : ι → ℝ) (S E : ι → Finset ℕ) (θ : ι → ℕ → ℝ) (c : ι → Finset ℕ → ℝ)
    (hD : Tendsto D l atTop) (hh₀ : Tendsto h₀ l (𝓝 0))
    (hg : ∀ᶠ j in l, PrimeSignData (D j) (h₀ j) (B j) (δ j) (S j) (E j) (θ j) (c j))
    (lim : (k : ℕ) → Bool → FiniteMeasure (ℝ × (Fin k → ℝ)))
    (hlim : ∀ k b, Tendsto (fun j => actualCorrectionOrdered (D j) (S j) (E j) (θ j) (c j) k b) l (𝓝 (lim k b)))
    (k : ℕ) :
    ∀ᵐ z ∂orderedCorrectionReference k, Function.Injective z.2 → z.1 < ∑ i, z.2 i →
      GreavesSecondOrder.packetMobius
        (GreavesSecondOrder.kernelOnPacket
          (fun j y => ((lim j true : Measure (ℝ × (Fin j → ℝ))).rnDeriv (orderedCorrectionReference j) (z.1,y)).toReal -
            ((lim j false : Measure (ℝ × (Fin j → ℝ))).rnDeriv (orderedCorrectionReference j) (z.1,y)).toReal)
          z.2) Finset.univ = 0 := by
  classical
  let p (z : ℝ × (Fin k → ℝ)) :=
    Function.Injective z.2 → z.1 < ∑ i, z.2 i →
      (∑ T : Finset (Fin k), (-1:ℝ)^(k-T.card) *
        (((selectedMarkedLimit lim T true : Measure (ℝ × (T → ℝ))).rnDeriv
            (markPrimeReference.prod (Measure.pi (fun _ : T => smallPrimeReference))) (z.1,fun i => z.2 i)).toReal -
         ((selectedMarkedLimit lim T false : Measure (ℝ × (T → ℝ))).rnDeriv
            (markPrimeReference.prod (Measure.pi (fun _ : T => smallPrimeReference))) (z.1,fun i => z.2 i)).toReal)) = 0
  have hp : ∀ᵐ z ∂orderedCorrectionReference k, p z := by
    apply ae_marked_from_all_windows
    intro n
    let a := windowLower n
    let b := windowUpper n
    let ρ := primeReferenceWindow a b (windowLower_pos n)
    have h0 := actual_marked_mobius_window_limit D h₀ B δ S E θ c hD hh₀ hg lim hlim k
      (windowLower_pos n) (windowLower_le_upper n) (windowUpper_lt n).le
    have he (T : Finset (Fin k)) (sgn : Bool) :
        ∀ᵐ z ∂markPrimeReference.prod (Measure.pi (fun _ : Fin k => (ρ : Measure ℝ))),
        (selectedMarkedLimit lim T sgn : Measure (ℝ × (T → ℝ))).rnDeriv
          (markPrimeReference.prod (Measure.pi (fun _ : T => (ρ : Measure ℝ)))) (z.1,fun i => z.2 i) =
        (selectedMarkedLimit lim T sgn : Measure (ℝ × (T → ℝ))).rnDeriv
          (markPrimeReference.prod (Measure.pi (fun _ : T => smallPrimeReference))) (z.1,fun i => z.2 i) := by
      have hW (μ : Measure (ℝ × (T → ℝ))) [SigmaFinite μ] :
          μ.rnDeriv (markPrimeReference.prod (Measure.pi (fun _ : T => (ρ : Measure ℝ))))
          =ᵐ[markPrimeReference.prod (Measure.pi (fun _ : T => (ρ : Measure ℝ)))]
          μ.rnDeriv (markPrimeReference.prod (Measure.pi (fun _ : T => smallPrimeReference))) := by
        have hρW : (ρ : Measure ℝ) = smallPrimeReference.restrict (Set.Ioc a b) :=
          (smallPrimeReference_restrict_eq (windowLower_pos n) (windowUpper_lt n)).symm
        simp_rw [hρW]
        exact rnDeriv_marked_reference_window _ _ _ measurableSet_Ioc
      exact (restrictMarkedCoordinates_ae T (ρ : Measure ℝ) markPrimeReference).ae
        (hW (selectedMarkedLimit lim T sgn : Measure (ℝ × (T → ℝ))))
    filter_upwards [h0,ae_all_iff.mpr (fun T => he T true),ae_all_iff.mpr (fun T => he T false)]
      with z hz hzT hzF hW hj hsize
    have h := hz (show z ∈ markedOversizeWindow a b from ⟨hW,hj,hsize⟩)
    change _ = 0
    simp only [ρ,a,b] at hzT hzF
    simpa only [show @actualMarkedSubsetLimit = @selectedMarkedLimit from rfl,hzT,hzF] using h
  have hR (T : Finset (Fin k)) (sgn : Bool) :=
    (restrictMarkedCoordinates_ae T smallPrimeReference markPrimeReference).ae
      (selectedMarkedLimit_density lim T sgn)
  filter_upwards [hp,ae_all_iff.mpr (fun T => hR T true),ae_all_iff.mpr (fun T => hR T false)]
    with z hz hu hd hj hsize
  have hm := hz hj hsize
  unfold GreavesSecondOrder.packetMobius GreavesSecondOrder.kernelOnPacket GreavesSecondOrder.sortedPacket
    GreavesSecondOrder.packetOrderEmb
  rw [Finset.powerset_univ,Finset.card_univ,Fintype.card_fin]
  simpa only [hu,hd,Finset.coe_orderIsoOfFin_apply,Finset.orderEmbOfFin_apply] using hm

theorem OrderedDefectLimits.marked_mobius_off_diagonal (s : ActualR36DefectSequence)
    (L : OrderedDefectLimits s) (k : ℕ) :
    ∀ᵐ z ∂orderedCorrectionReference k, Function.Injective z.2 → z.1 < ∑ i, z.2 i →
      GreavesSecondOrder.packetMobius (GreavesSecondOrder.kernelOnPacket (L.v true z.1) z.2) Finset.univ = 0 := by
  have h := whole_marked_mobius_off_diagonal (fun j => (s.D j : ℝ)) defectVanishing defectCutoff defectVanishing
     s.deleted s.exceptions s.probabilities s.coefficients (s.D_tendsto.mono_left L.refines)
     (tendsto_defectVanishing.mono_left L.refines) (Eventually.of_forall fun j => (s.normalized j).1)
     L.C L.corr_tendsto k
  have h₀ (n : ℕ) : ∀ᵐ z ∂orderedCorrectionReference n,
      (L.C n false : Measure (ℝ × (Fin n → ℝ))).rnDeriv (orderedCorrectionReference n) z = 0 := by
    rw [L.losses.2 n,FiniteMeasure.toMeasure_zero]
    exact Measure.rnDeriv_zero _
  have hsub (T : Finset (Fin k)) :
      ∀ᵐ z ∂orderedCorrectionReference k,
        (L.C T.card false : Measure (ℝ × (Fin T.card → ℝ))).rnDeriv (orderedCorrectionReference T.card)
          (z.1,GreavesSecondOrder.sortedPacket T z.2) = 0 := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : T => ℝ) (T.orderIsoOfFin rfl).toEquiv
    have he : (orderedSmallReference T.card).map e = Measure.pi (fun _ : T => smallPrimeReference) := by
      unfold orderedSmallReference e
      exact Measure.pi_map_piCongrLeft (T.orderIsoOfFin rfl).toEquiv (fun _ : T => smallPrimeReference)
    have he' : MeasurePreserving e (orderedSmallReference T.card) (Measure.pi (fun _ : T => smallPrimeReference)) :=
      ⟨e.measurable,he⟩
    have hq := ((MeasurePreserving.id markPrimeReference).prod (he'.symm e)).quasiMeasurePreserving
    have hh := hq.ae (h₀ T.card)
    exact (restrictMarkedCoordinates_ae T smallPrimeReference markPrimeReference).ae hh
  filter_upwards [h,ae_all_iff.mpr hsub] with z hz hz₀ hj hsize
  have hm := hz hj hsize
  unfold GreavesSecondOrder.packetMobius GreavesSecondOrder.kernelOnPacket at hm ⊢
  simpa only [hz₀,ENNReal.toReal_zero,sub_zero,OrderedDefectLimits.v] using hm

theorem OrderedDefectLimits.marked_mobius (s : ActualR36DefectSequence)
    (L : OrderedDefectLimits s) (k : ℕ) :
    ∀ᵐ z ∂orderedCorrectionReference k, z.1 < ∑ i, z.2 i →
      GreavesSecondOrder.packetMobius (GreavesSecondOrder.kernelOnPacket (L.v true z.1) z.2) Finset.univ = 0 := by
  have hi : ∀ᵐ z ∂orderedCorrectionReference k, Function.Injective z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ:=markPrimeReference) (ν:=orderedSmallReference k)).ae
      (nonatomic_pi_injective smallPrimeReference)
  filter_upwards [hi,L.marked_mobius_off_diagonal s k] with z hj hm
  exact hm hj

#print axioms OrderedDefectLimits.marked_mobius
#print axioms whole_marked_mobius_off_diagonal
#print axioms OrderedDefectLimits.marked_mobius_off_diagonal
end GreavesMertens
