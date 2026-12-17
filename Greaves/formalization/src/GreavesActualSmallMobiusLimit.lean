import GreavesActualWindowInputs
import GreavesWindowMobiusLimit

/-! Instantiation of the local RN transfer with actual R36 small
primes, the exact coefficient transform, and true level-one data. -/

open Set Filter Finset Real MeasureTheory
open scoped ENNReal NNReal Topology BigOperators

namespace GreavesMertens

noncomputable def selectedSmallLimit {I : Type*} [Fintype I] [LinearOrder I]
    (lim : (k : ℕ) → Bool → FiniteMeasure (Fin k → ℝ)) (T : Finset I) (b : Bool) :
    FiniteMeasure (T → ℝ) :=
  (lim T.card b).map (MeasurableEquiv.piCongrLeft (fun _ : T => ℝ) (T.orderIsoOfFin rfl).toEquiv)

def smallOversizeWindow {I : Type*} [Fintype I] (a b : ℝ) : Set (I → ℝ) :=
  {z | (∀ i, z i ∈ Set.Ioo a b) ∧ 1 < ∑ i, z i}

theorem smallOversizeWindow_open {I : Type*} [Fintype I] (a b : ℝ) :
    IsOpen (smallOversizeWindow (I:=I) a b) := by
  have he : smallOversizeWindow (I:=I) a b =
      (⋂ i : I, (fun z : I → ℝ => z i) ⁻¹' Set.Ioo a b) ∩
        (fun z : I → ℝ => ∑ i, z i) ⁻¹' Set.Ioi 1 := by
    ext z
    simp only [smallOversizeWindow,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_preimage,Set.mem_Ioi]
  rw [he]
  exact (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)).inter
     (isOpen_Ioi.preimage (continuous_finsetSum _ (fun i _ => continuous_apply i)))

theorem actual_small_mobius_window_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (D h₀ B δ : ι → ℝ) (S E : ι → Finset ℕ) (θ : ι → ℕ → ℝ) (c : ι → Finset ℕ → ℝ)
    (hD : Tendsto D l atTop) (hh₀ : Tendsto h₀ l (𝓝 0))
    (hg : ∀ᶠ j in l, PrimeSignData (D j) (h₀ j) (B j) (δ j) (S j) (E j) (θ j) (c j))
    (lim : (k : ℕ) → Bool → FiniteMeasure (Fin k → ℝ))
    (hlim : ∀ k b, Tendsto (fun j => actualSmallOrdered (D j) (S j) (E j) (θ j) (c j) k b) l (𝓝 (lim k b)))
    (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin k => (primeReferenceWindow a b ha : Measure ℝ)),
      z ∈ smallOversizeWindow a b →
      (∑ T : Finset (Fin k), (-1:ℝ)^(k-T.card) *
        (((selectedSmallLimit lim T true : Measure (T → ℝ)).rnDeriv
            (Measure.pi (fun _ : T => (primeReferenceWindow a b ha : Measure ℝ))) (fun i => z i)).toReal -
         ((selectedSmallLimit lim T false : Measure (T → ℝ)).rnDeriv
            (Measure.pi (fun _ : T => (primeReferenceWindow a b ha : Measure ℝ))) (fun i => z i)).toReal)) = 0 := by
  classical
  let P j := ↥(smallPrimes (D j) (S j) (E j))
  let x (j : ι) := primePosition (D j) ∘ (Subtype.val : P j → ℕ)
  let w j : P j → ℝ≥0 := actualSmallWeight (D j) (S j) (E j) (θ j)
  let v j : P j → ℝ≥0 := actualSmallWindowWeight (D j) a b (S j) (E j) (θ j)
  let F j : Finset (P j) → ℝ := primeSubtypeCoeff _ (coefficientKernel (c j))
  let ρ := primeReferenceWindow a b ha
  obtain ⟨hρ,hε,hcap⟩ := actualSmallWindow_inputs D h₀ B δ S E θ c hD hh₀ hg ha hab hb
  let L := ρ.mass+1
  have hL : 1 ≤ L := le_add_left le_rfl
  have hW : ∀ᶠ j in l, (∑ p : P j, v j p) ≤ L := by
    have hlt : ρ.mass < L := by simp [L]
    filter_upwards [hρ.mass.eventually (gt_mem_nhds hlt)] with j hj
    exact le_of_lt (by simpa only [oneAtomLaw,finiteAtoms_mass] using hj)
  have hs (j : ι) (T : Finset (Fin k)) (sign : Bool)
      (hj : PrimeSignData (D j) (h₀ j) (B j) (δ j) (S j) (E j) (θ j) (c j)) :
      selectedTupleAtoms (x j) (w j) (F j) T sign =
        (actualSmallOrdered (D j) (S j) (E j) (θ j) (c j) T.card sign).map
          (MeasurableEquiv.piCongrLeft (fun _ : T => ℝ) (T.orderIsoOfFin rfl).toEquiv) := by
    exact orderedPacket_coordinate_reindex T (smallPrimes (D j) (S j) (E j))
      (primePosition (D j)) (odds (θ j)) (coefficientKernel (c j)) sign
      (fun p hp => (odds_nonneg_retained (S j) (E j) (θ j) hj.prob p (Finset.mem_filter.mp hp).1).1)
  have hS (T : Finset (Fin k)) (sign : Bool) :
      Tendsto (fun j => selectedTupleAtoms (x j) (w j) (F j) T sign) l (𝓝 (selectedSmallLimit lim T sign)) := by
    have hc := (Homeomorph.piCongrLeft (Y:=fun _ : T => ℝ) (T.orderIsoOfFin rfl).toEquiv).continuous
    exact ((FiniteMeasure.continuous_map hc).tendsto _ |>.comp (hlim T.card sign)).congr' (hg.mono fun j hj => (hs j T sign hj).symm)
  have hD' := hD.eventually (eventually_gt_atTop (1:ℝ))
  have hgood : ∀ᶠ j in l,
      (∀ p, v j p ≤ (2/(D j)^a).toNNReal) ∧ (∑ p : P j, v j p) ≤ L ∧
      (∀ (T : Finset (Fin k)) sign, (selectedTupleAtoms (x j) (w j) (F j) T sign).mass ≤ (k.factorial:ℝ≥0)) ∧
      ∀ z : Fin k → P j, (x j ∘ z) ∈ smallOversizeWindow a b →
        (∀ i, v j (z i) = w j (z i)) ∧
         (Function.Injective z → (∑ T : Finset (Fin k), (-1:ℝ)^(Fintype.card (Fin k)-T.card)*F j (T.image z)) = 0) := by
    filter_upwards [hg,hD',hcap,hW] with j hj hjD hjcap hjw
    refine ⟨hjcap,hjw,?_,?_⟩
    · intro T sign
      rw [hs j T sign hj]
      refine (FiniteMeasure.mass_map_le (MeasurableEquiv.measurable _).aemeasurable).trans
        ((actual_ordered_small_bounds hjD _ _ _ _ hj T.card sign).1.trans ?_)
      have hcard : T.card ≤ k := by simpa only [Fintype.card_fin] using T.card_le_univ
      exact_mod_cast Nat.factorial_le hcard
    · intro z hG
      have hG' : (∀ i, x j (z i) ∈ Set.Ioo a b) ∧ 1 < ∑ i, x j (z i) := hG
      refine ⟨?_,?_⟩
      · intro i
        exact if_pos ⟨(hG'.1 i).1,(hG'.1 i).2.le⟩
      · intro hi
        simp_rw [F,primeSubtypeCoeff,Finset.image_image]
        exact actual_tuple_small_mobius_zero (Subtype.val ∘ z) (Subtype.val_injective.comp hi)
          (c j) (primePosition (D j)) (retainedPrimes (D j) (S j) (E j))
          (fun i => (Finset.mem_filter.mp (z i).property).1) hj.level hG'.2
  have hh := window_mobius_signed_limit P x w v F (fun j => (2/(D j)^a).toNNReal)
    L (k.factorial:ℝ≥0) hL hε (smallOversizeWindow_open (I:=Fin k) a b) hgood ρ hρ (selectedSmallLimit lim) hS
  simpa only [Fintype.card_fin] using hh

#print axioms actual_small_mobius_window_limit
end GreavesMertens
