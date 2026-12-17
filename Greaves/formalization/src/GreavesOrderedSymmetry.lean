import GreavesActualOrderedLimits
import GreavesLocalPacketLift

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
noncomputable section
namespace GreavesMertens

def coordinatePermutation {k : ℕ} (e : Equiv.Perm (Fin k)) :
    (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) where
  toFun z := z ∘ e
  invFun z := z ∘ e.symm
  left_inv z := by funext i; simp
  right_inv z := by funext i; simp
  measurable_toFun := Measurable.of_eval (fun i => measurable_pi_apply (e i))
  measurable_invFun := Measurable.of_eval (fun i => measurable_pi_apply (e.symm i))

theorem reference_permutation {k : ℕ} (e : Equiv.Perm (Fin k)) (ρ : Measure ℝ) [SigmaFinite ρ] :
    MeasurePreserving (coordinatePermutation e) (Measure.pi fun _ => ρ) (Measure.pi fun _ => ρ) := by
  have he : ⇑(coordinatePermutation e) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) e.symm) := by
    funext z i
    have hs := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e.symm z (e i)
    rw [Equiv.symm_apply_apply] at hs
    exact hs.symm
  rw [he]
  exact measurePreserving_piCongrLeft (fun _ => ρ) e.symm

theorem ordered_preimage_eq {k : ℕ} (e : Equiv.Perm (Fin k))
    (S : Finset ℕ) (x : ℕ → ℝ) (f : Finset ℕ → ℝ) {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) :
    (orderedPacketPositiveMeasure S x k f : Measure (Fin k → ℝ)) (coordinatePermutation e ⁻¹' A) =
      (orderedPacketPositiveMeasure S x k f : Measure (Fin k → ℝ)) A := by
  classical
  simp only [orderedPacketPositiveMeasure, FiniteMeasure.toMeasure_sum, Measure.coe_finsetSum,
    Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro T _
  rw [finiteAtoms_apply _ _ _ ((coordinatePermutation e).measurable hA),finiteAtoms_apply _ _ _ hA]
  let y := fun (σ : Equiv.Perm (Fin k)) (i : Fin k) =>
    x (orderedLabels T.val (Finset.mem_powersetCard.mp T.property).2 σ i)
  let w := fun _ : Fin k → ℝ => ((f T.val).toNNReal : ℝ≥0∞)
  let u := fun σ : Equiv.Perm (Fin k) => A.indicator w (y σ)
  change (∑ σ, (coordinatePermutation e ⁻¹' A).indicator w (y σ)) = ∑ σ, u σ
  rw [← Equiv.sum_comp (Equiv.mulRight e) u]
  apply Finset.sum_congr rfl
  intro σ _
  have hx : coordinatePermutation e (y σ) = y (Equiv.mulRight e σ) := rfl
  by_cases h : coordinatePermutation e (y σ) ∈ A
  · rw [Set.indicator_of_mem (show y σ ∈ coordinatePermutation e ⁻¹' A from h)]
    unfold u
    rw [Set.indicator_of_mem (hx ▸ h)]
  · rw [Set.indicator_of_notMem (show y σ ∉ coordinatePermutation e ⁻¹' A from h)]
    unfold u
    rw [Set.indicator_of_notMem (hx ▸ h)]

theorem actualSmall_permute {k : ℕ} (e : Equiv.Perm (Fin k))
    (D : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ) (p : Bool) :
    (actualSmallOrdered D S E θ c k p).map (coordinatePermutation e) =
      actualSmallOrdered D S E θ c k p := by
  apply FiniteMeasure.toMeasure_injective
  ext A hA
  rw [FiniteMeasure.map_apply' _ (coordinatePermutation e).measurable.aemeasurable hA]
  exact ordered_preimage_eq e _ _ _ hA

def markPermutation {k : ℕ} (e : Equiv.Perm (Fin k)) :
    (ℝ × (Fin k → ℝ)) ≃ᵐ (ℝ × (Fin k → ℝ)) :=
  (MeasurableEquiv.refl ℝ).prodCongr (coordinatePermutation e)

theorem actualCorrection_permute {k : ℕ} (e : Equiv.Perm (Fin k))
    (D : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ) (p : Bool) :
    (actualCorrectionOrdered D S E θ c k p).map (markPermutation e) =
      actualCorrectionOrdered D S E θ c k p := by
  apply FiniteMeasure.toMeasure_injective
  ext A hA
  rw [FiniteMeasure.map_apply' _ (markPermutation e).measurable.aemeasurable hA]
  simp only [actualCorrectionOrdered, FiniteMeasure.toMeasure_sum,Measure.coe_finsetSum,
    Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro q _
  let r (z : Fin k → ℝ) := (1-primePosition D q,z)
  have hr : Measurable r := measurable_const.prodMk measurable_id
  simp only [FiniteMeasure.toMeasure_smul,Measure.smul_apply]
  rw [FiniteMeasure.map_apply' _ hr.aemeasurable ((markPermutation e).measurable hA),
      FiniteMeasure.map_apply' _ hr.aemeasurable hA]
  congr 1
  exact ordered_preimage_eq e _ _ _ (hr hA)

theorem invariant_density_of_tendsto {X ι : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] [T2Space (FiniteMeasure X)]
    {V : Filter ι} [V.NeBot] {μ : ι → FiniteMeasure X} {M : FiniteMeasure X}
    (hM : Tendsto μ V (𝓝 M)) (e : X ≃ᵐ X) (he : Continuous e)
    (hμ : ∀ j, (μ j).map e = μ j)
    (ρ : Measure X) [SigmaFinite ρ] (hr : MeasurePreserving e ρ ρ) :
    ∀ᵐ z ∂ρ, ((M : Measure X).rnDeriv ρ (e z)).toReal =
      ((M : Measure X).rnDeriv ρ z).toReal := by
  have ht : Tendsto (fun j => (μ j).map e) V (𝓝 (M.map e)) :=
    ((FiniteMeasure.continuous_map he).tendsto M).comp hM
  have heq := tendsto_nhds_unique ht (hM.congr' (Eventually.of_forall fun j => (hμ j).symm))
  have heq' : (M : Measure X).map e = M := by rw [← FiniteMeasure.toMeasure_map,heq]
  have hd := e.measurableEmbedding.rnDeriv_map (M : Measure X) ρ
  rw [heq',hr.map_eq] at hd
  filter_upwards [hd] with z hz
  exact congrArg ENNReal.toReal hz

theorem smallLimit_symmetry {ι : Type*} {V : Filter ι} [V.NeBot]
    {D : ι → ℝ} {S E : ι → Finset ℕ} {θ : ι → ℕ → ℝ} {c : ι → Finset ℕ → ℝ}
    {k : ℕ} {p : Bool} {M : FiniteMeasure (Fin k → ℝ)}
    (hM : Tendsto (fun j => actualSmallOrdered (D j) (S j) (E j) (θ j) (c j) k p) V (𝓝 M))
    (e : Equiv.Perm (Fin k)) (ρ : Measure ℝ) [SigmaFinite ρ] :
    let μ := Measure.pi (fun _ : Fin k => ρ)
    ∀ᵐ z ∂μ, ((M : Measure _).rnDeriv μ (z ∘ e)).toReal =
      ((M : Measure _).rnDeriv μ z).toReal := by
  exact invariant_density_of_tendsto hM (coordinatePermutation e)
    (continuous_pi (fun i => continuous_apply (e i)))
    (fun j => actualSmall_permute e _ _ _ _ _ _) _ (reference_permutation e ρ)

theorem correctionLimit_symmetry {ι : Type*} {V : Filter ι} [V.NeBot]
    {D : ι → ℝ} {S E : ι → Finset ℕ} {θ : ι → ℕ → ℝ} {c : ι → Finset ℕ → ℝ}
    {k : ℕ} {p : Bool} {M : FiniteMeasure (ℝ × (Fin k → ℝ))}
    (hM : Tendsto (fun j => actualCorrectionOrdered (D j) (S j) (E j) (θ j) (c j) k p) V (𝓝 M))
    (e : Equiv.Perm (Fin k)) (ρ ν : Measure ℝ) [SigmaFinite ρ] [SigmaFinite ν] :
    let μ := ν.prod (Measure.pi (fun _ : Fin k => ρ))
    ∀ᵐ z ∂μ, ((M : Measure _).rnDeriv μ (z.1,z.2 ∘ e)).toReal =
      ((M : Measure _).rnDeriv μ z).toReal := by
  have hc : Continuous (markPermutation e) :=
    continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (e i)).comp continuous_snd)
  exact invariant_density_of_tendsto hM (markPermutation e) hc
    (fun j => actualCorrection_permute e _ _ _ _ _ _) _
    ((MeasurePreserving.id ν).prod (reference_permutation e ρ))

#print axioms reference_permutation
#print axioms ordered_preimage_eq
#print axioms actualSmall_permute
#print axioms actualCorrection_permute
#print axioms invariant_density_of_tendsto
#print axioms smallLimit_symmetry
#print axioms correctionLimit_symmetry
end GreavesMertens
