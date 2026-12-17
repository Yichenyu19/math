import GreavesSmallExtension
import GreavesMajorantDominates

open MeasureTheory Set Filter GreavesSecondOrder GreavesQuadratic
open scoped ENNReal BigOperators
namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 900000

local instance : SigmaFinite positiveAxis := by unfold positiveAxis; infer_instance
local instance : NullSingletonClass positiveAxis := by unfold positiveAxis; infer_instance

theorem strictLabels_ae_eq_smallLabels (c : ℝ) (n : ℕ) :
    ∀ᵐ z ∂positiveBox n, strictLabels c z = smallLabels c z := by
  have h : ∀ᵐ z ∂positiveBox n, ∀ i, z i ≠ c := by
    rw [ae_all_iff]
    intro i
    have ha : ∀ᵐ x ∂positiveAxis, x ≠ c := by
      simpa only [mem_compl_iff,mem_singleton_iff] using
        (ae_iff.mpr (by simpa using (measure_singleton c : positiveAxis {c} = 0)) : ∀ᵐ x ∂positiveAxis, x ∈ ({c} : Set ℝ)ᶜ)
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => positiveAxis) i).ae ha
  filter_upwards [h] with z hz
  ext i
  simp only [mem_strictLabels,smallLabels,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (hz i)⟩

theorem extendSmallSym_multi_nonpositive {c : ℝ} {D : Kernel}
    (hs : ∀ n (e : Equiv.Perm (Fin n)), ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n,
      D n (z ∘ e) = D n z)
    (hmulti : ∀ n, 2 ≤ n → ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n, D n z ≤ 0)
    (n : ℕ) : ∀ᵐ z ∂positiveBox n, 2 ≤ (smallLabels c z).card → extendSmallSym c D n z ≤ 0 := by
  have hAll : ∀ᵐ z ∂positiveBox n, ∀ S : Finset (Fin n),
      sortedPacket S z ∈ strictTuple c S.card → 2 ≤ S.card →
        kernelOnPacket (symmetrizeSmall D) z S ≤ 0 := by
    rw [ae_all_iff]
    intro S
    have h : ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) S.card,
        2 ≤ S.card → symmetrizeSmall D S.card z ≤ 0 := by
      by_cases hC : 2 ≤ S.card
      · filter_upwards [symmetrizeSmall_ae hs S.card,hmulti S.card hC] with z he hz
        intro _
        rwa [he]
      · exact ae_of_all _ (fun _ h => (hC h).elim)
    rw [← restrict_strictTuple,ae_restrict_iff' (measurableSet_strictTuple c S.card)] at h
    exact (sortedPacket_quasiMeasurePreserving_measure positiveAxis S).ae h
  filter_upwards [hAll,strictLabels_ae_eq_smallLabels c n] with z hz he
  intro hsize
  apply hz (strictLabels c z) _ (he ▸ hsize)
  simpa [strictTuple,sortedPacket,packetOrderEmb] using (fun i =>
    (mem_strictLabels c z _).1 (Finset.orderEmbOfFin_mem (strictLabels c z) rfl i))

theorem extendSmallSym_smallMultiNonpositive {D : Kernel}
    (hs : ∀ n (e : Equiv.Perm (Fin n)),
      ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase (1/2)) n, D n (z ∘ e) = D n z)
    (hmulti : ∀ n, 2 ≤ n →
      ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase (1/2)) n, D n z ≤ 0) :
    smallMultiNonpositive (extendSmallSym (1/2) D) :=
  extendSmallSym_multi_nonpositive hs hmulti

theorem extendSmallSym_parameter_smallMultiNonpositive {γ : Type*} [MeasurableSpace γ]
    {ν : Measure γ} {D : γ → Kernel}
    (hs : ∀ᵐ u ∂ν, ∀ n (e : Equiv.Perm (Fin n)),
      ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase (1/2)) n, D u n (z ∘ e) = D u n z)
    (hmulti : ∀ᵐ u ∂ν, ∀ n, 2 ≤ n →
      ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase (1/2)) n, D u n z ≤ 0) :
    ∀ᵐ u ∂ν, smallMultiNonpositive (extendSmallSym (1/2) (D u)) := by
  filter_upwards [hs,hmulti] with u hsu hmu
  exact extendSmallSym_smallMultiNonpositive hsu hmu

theorem cutoffCost_neg_extendSmallSym {c : ℝ} {D : Kernel}
    (hs : ∀ n (e : Equiv.Perm (Fin n)), ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n,
      D n (z ∘ e) = D n z) :
    cutoffCost c (negKernel (extendSmallSym c D)) =
      ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ z, (ENNReal.ofReal (-D n z) * ∏ i, ENNReal.ofReal (z i)⁻¹)
          ∂GreavesSupport.tupleMeasure (openWindowBase c) n := by
  rw [cutoffCost_as_packet_integrals]
  have haxis := openWindow_eq_cutoffAxis c
  unfold cutoffAxis at haxis
  rw [← haxis]
  congr with n
  congr 1
  apply lintegral_congr_ae
  filter_upwards [extendSmallSym_ae hs n] with z hz
  simp only [GreavesQuadratic.ennKernel,negKernel,hz]

theorem measurable_extendSmall_joint (c : ℝ) {γ : Type*} [MeasurableSpace γ]
    {D : γ → Kernel} (hm : ∀ n, Measurable (fun p : γ × (Fin n → ℝ) => D p.1 n p.2))
    (n : ℕ) : Measurable (fun p : γ × (Fin n → ℝ) => extendSmall c (D p.1) n p.2) := by
  classical
  let f (S : Finset (Fin n)) (p : γ × (Fin n → ℝ)) :=
    ({p | strictLabels c p.2 = S} : Set (γ × (Fin n → ℝ))).indicator
      (fun p => kernelOnPacket (D p.1) p.2 S) p
  have hF : (fun p : γ × (Fin n → ℝ) => extendSmall c (D p.1) n p.2) =
      fun p => ∑ S : Finset (Fin n), f S p := by
    funext p
    rw [Finset.sum_eq_single (strictLabels c p.2)]
    · simp [f,extendSmall]
    · intro S _ hS
      exact Set.indicator_of_notMem (fun h => hS h.symm) _
    · simp
  rw [hF]
  refine Finset.measurable_sum _ (fun S _ => ?_)
  exact ((hm S.card).comp (measurable_fst.prodMk
    (((sortedPacket_quasiMeasurePreserving S).measurable).comp measurable_snd))).indicator
    (measurable_snd (measurableSet_strictLabels c S))

theorem measurable_symmetrizeSmall_joint {γ : Type*} [MeasurableSpace γ]
    {D : γ → Kernel} (hm : ∀ n, Measurable (fun p : γ × (Fin n → ℝ) => D p.1 n p.2))
    (n : ℕ) : Measurable (fun p : γ × (Fin n → ℝ) => symmetrizeSmall (D p.1) n p.2) := by
  classical
  apply Measurable.div _ measurable_const
  refine Finset.measurable_sum _ (fun e _ => ?_)
  have he : Measurable (fun p : γ × (Fin n → ℝ) => p.2 ∘ e) :=
    Measurable.of_eval (fun i => (measurable_pi_apply (e i)).comp measurable_snd)
  exact (hm n).comp (measurable_fst.prodMk he)

theorem measurable_extendSmallSym_joint (c : ℝ) {γ : Type*} [MeasurableSpace γ]
    {D : γ → Kernel} (hm : ∀ n, Measurable (fun p : γ × (Fin n → ℝ) => D p.1 n p.2))
    (n : ℕ) : Measurable (fun p : γ × (Fin n → ℝ) => extendSmallSym c (D p.1) n p.2) :=
  measurable_extendSmall_joint c (D := fun u => symmetrizeSmall (D u))
    (measurable_symmetrizeSmall_joint hm) n

#print axioms measurable_extendSmall_joint
#print axioms measurable_symmetrizeSmall_joint
#print axioms measurable_extendSmallSym_joint

/-- Unnormalized real density and its normalized positive spectral order. -/
def smallRealDensity (D : Kernel) (n : ℕ) (z : Fin n → ℝ) : ℝ :=
  D n z * ∏ i, (z i)⁻¹

def smallPositiveOrder (c : ℝ) (D : Kernel) (n : ℕ) : ℝ≥0∞ :=
  (n.factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ z, ENNReal.ofReal (smallRealDensity D n z)
      ∂GreavesSupport.tupleMeasure (openWindowBase c) n

lemma small_positive_order_integrand (c : ℝ) (D : Kernel) (n : ℕ) :
    ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n,
      ENNReal.ofReal (smallRealDensity D n z) =
        ENNReal.ofReal (D n z) * ∏ i, ENNReal.ofReal (z i)⁻¹ := by
  rw [← restrict_strictTuple]
  filter_upwards [ae_mono Measure.restrict_le_self (positiveBox_ae n)] with z hz
  have hpos : ∀ i : Fin n, 0 ≤ (z i)⁻¹ := fun i => inv_nonneg.mpr (hz i).le
  rw [smallRealDensity,ENNReal.ofReal_mul' (Finset.prod_nonneg (fun i _ => hpos i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hpos i)]

theorem cutoffCost_extendSmallSym_eq_smallPositiveOrders {c : ℝ} {D : Kernel}
    (hs : ∀ n (e : Equiv.Perm (Fin n)), ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n,
      D n (z ∘ e) = D n z) :
    cutoffCost c (extendSmallSym c D) = ∑' n, smallPositiveOrder c D n := by
  rw [cutoffCost_extendSmallSym hs]
  apply tsum_congr
  intro n
  unfold smallPositiveOrder
  congr 1
  apply lintegral_congr_ae
  filter_upwards [small_positive_order_integrand c D n] with z hz
  exact hz.symm

theorem cutoffCost_neg_extendSmallSym_eq_smallPositiveOrders {c : ℝ} {D : Kernel}
    (hs : ∀ n (e : Equiv.Perm (Fin n)), ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n,
      D n (z ∘ e) = D n z) :
    cutoffCost c (negKernel (extendSmallSym c D)) = ∑' n, smallPositiveOrder c (negKernel D) n := by
  rw [cutoffCost_neg_extendSmallSym hs]
  apply tsum_congr
  intro n
  unfold smallPositiveOrder
  congr 1
  apply lintegral_congr_ae
  filter_upwards [small_positive_order_integrand c (negKernel D) n] with z hz
  exact hz.symm

theorem signedCost_extendSmallSym_series {c : ℝ} {D : Kernel}
    (hs : ∀ n (e : Equiv.Perm (Fin n)), ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n,
      D n (z ∘ e) = D n z)
    (hI : ∀ n, Integrable (smallRealDensity D n)
      (GreavesSupport.tupleMeasure (openWindowBase c) n))
    (hS : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ *
      ∫ z, |smallRealDensity D n z| ∂GreavesSupport.tupleMeasure (openWindowBase c) n)) :
    (cutoffCost c (extendSmallSym c D)).toReal -
      (cutoffCost c (negKernel (extendSmallSym c D))).toReal =
      ∑' n : ℕ, (n.factorial : ℝ)⁻¹ *
        ∫ z, smallRealDensity D n z ∂GreavesSupport.tupleMeasure (openWindowBase c) n := by
  let μ (n : ℕ) := GreavesSupport.tupleMeasure (openWindowBase c) n
  let A (n : ℕ) : ℝ := (n.factorial : ℝ)⁻¹ * ∫ z, |smallRealDensity D n z| ∂μ n
  have hAn (n : ℕ) : 0 ≤ A n :=
    mul_nonneg (inv_nonneg.mpr (by positivity)) (integral_nonneg (fun z => abs_nonneg _))
  have hFac (n : ℕ) : ENNReal.ofReal (n.factorial : ℝ)⁻¹ = (n.factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.factorial_pos n),ENNReal.ofReal_natCast]
  have hA (n : ℕ) : ENNReal.ofReal (A n) = (n.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ z, ENNReal.ofReal |smallRealDensity D n z| ∂μ n := by
    unfold A
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)),hFac]
    congr 1
    apply ofReal_integral_eq_lintegral_ofReal
    · simpa only [Real.norm_eq_abs] using (hI n).norm
    · exact ae_of_all _ (fun z => abs_nonneg _)
  have hneg (n : ℕ) (z : Fin n → ℝ) : smallRealDensity (negKernel D) n z = -smallRealDensity D n z := by
    simp [smallRealDensity,negKernel]
  have hP (n : ℕ) : smallPositiveOrder c D n ≤ ENNReal.ofReal (A n) := by
    rw [hA,smallPositiveOrder]
    apply mul_le_mul_right
    apply lintegral_mono
    intro z
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hN (n : ℕ) : smallPositiveOrder c (negKernel D) n ≤ ENNReal.ofReal (A n) := by
    rw [hA,smallPositiveOrder]
    apply mul_le_mul_right
    apply lintegral_mono
    intro z
    simp only [hneg]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  have hTop : (∑' n, ENNReal.ofReal (A n)) < ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hAn hS]
    exact ENNReal.ofReal_lt_top
  have hPt : (∑' n, smallPositiveOrder c D n) < ∞ :=
    (ENNReal.tsum_le_tsum hP).trans_lt hTop
  have hNt : (∑' n, smallPositiveOrder c (negKernel D) n) < ∞ :=
    (ENNReal.tsum_le_tsum hN).trans_lt hTop
  rw [cutoffCost_extendSmallSym_eq_smallPositiveOrders hs,
    cutoffCost_neg_extendSmallSym_eq_smallPositiveOrders hs,
    ENNReal.tsum_toReal_eq (fun n => (ENNReal.lt_top_of_tsum_ne_top hPt.ne n).ne),
    ENNReal.tsum_toReal_eq (fun n => (ENNReal.lt_top_of_tsum_ne_top hNt.ne n).ne),
    ← (ENNReal.summable_toReal hPt.ne).tsum_sub (ENNReal.summable_toReal hNt.ne)]
  apply tsum_congr
  intro n
  simp only [smallPositiveOrder,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,hneg]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hI n),mul_sub]

#print axioms small_positive_order_integrand
#print axioms cutoffCost_extendSmallSym_eq_smallPositiveOrders
#print axioms cutoffCost_neg_extendSmallSym_eq_smallPositiveOrders
#print axioms signedCost_extendSmallSym_series

#print axioms strictLabels_ae_eq_smallLabels
#print axioms extendSmallSym_multi_nonpositive
#print axioms extendSmallSym_smallMultiNonpositive
#print axioms extendSmallSym_parameter_smallMultiNonpositive
#print axioms cutoffCost_neg_extendSmallSym

end
end GreavesMarkedBudget
