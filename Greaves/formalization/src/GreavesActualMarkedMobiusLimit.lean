import GreavesActualMarkedLaw

/-! Actual marked correction level-one identities on off-diagonal
small-prime windows. The mark itself is never truncated. -/

open Set Filter Finset Real MeasureTheory
open scoped ENNReal NNReal Topology BigOperators

namespace GreavesMertens

noncomputable def actualMarkedSubsetLimit {I : Type*} [Fintype I] [LinearOrder I]
    (lim : (k : ℕ) → Bool → FiniteMeasure (ℝ × (Fin k → ℝ))) (T : Finset I) (b : Bool) :
    FiniteMeasure (ℝ × (T → ℝ)) :=
  (lim T.card b).map (fun z => (z.1,MeasurableEquiv.piCongrLeft
    (fun _ : T => ℝ) (T.orderIsoOfFin rfl).toEquiv z.2))

def markedOversizeWindow {I : Type*} [Fintype I] (a b : ℝ) : Set (ℝ × (I → ℝ)) :=
  {z | (∀ i, z.2 i ∈ Set.Ioo a b) ∧ Function.Injective z.2 ∧ z.1 < ∑ i, z.2 i}

theorem markedOversizeWindow_open {I : Type*} [Fintype I] [DecidableEq I] (a b : ℝ) :
    IsOpen (markedOversizeWindow (I:=I) a b) := by
  let E (i j : I) := {z : ℝ × (I → ℝ) | i ≠ j → z.2 i ≠ z.2 j}
  have hE (i j : I) : IsOpen (E i j) := by
    by_cases h : i = j
    · have he : E i j = Set.univ := by ext; simp [E,h]
      rw [he]; exact isOpen_univ
    · have he : E i j = {z : ℝ × (I → ℝ) | z.2 i = z.2 j}ᶜ := by ext; simp [E,h]
      rw [he]
      exact (isClosed_eq ((continuous_apply i).comp continuous_snd)
        ((continuous_apply j).comp continuous_snd)).isOpen_compl
  have he : markedOversizeWindow (I:=I) a b =
      (⋂ i : I, (fun z : ℝ × (I → ℝ) => z.2 i) ⁻¹' Set.Ioo a b) ∩
        (⋂ i, ⋂ j, E i j) ∩ {z | z.1 < ∑ i, z.2 i} := by
    ext z
    simp only [markedOversizeWindow,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_preimage,E]
    constructor
    · rintro ⟨hw,hj,h⟩
      exact ⟨⟨hw,fun i j hij he => hij (hj he)⟩,h⟩
    · rintro ⟨⟨hw,hj⟩,h⟩
      exact ⟨hw,fun i j he => by by_contra hn; exact hj i j hn he,h⟩
  rw [he]
  exact ((isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage ((continuous_apply i).comp continuous_snd)).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (hE i))).inter
     (isOpen_lt continuous_fst ((continuous_finsetSum _ (fun i _ => continuous_apply i)).comp continuous_snd))

theorem actual_marked_mobius_window_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (D h₀ B δ : ι → ℝ) (S E : ι → Finset ℕ) (θ : ι → ℕ → ℝ) (c : ι → Finset ℕ → ℝ)
    (hD : Tendsto D l atTop) (hh₀ : Tendsto h₀ l (𝓝 0))
    (hg : ∀ᶠ j in l, PrimeSignData (D j) (h₀ j) (B j) (δ j) (S j) (E j) (θ j) (c j))
    (lim : (k : ℕ) → Bool → FiniteMeasure (ℝ × (Fin k → ℝ)))
    (hlim : ∀ k b, Tendsto (fun j => actualCorrectionOrdered (D j) (S j) (E j) (θ j) (c j) k b) l (𝓝 (lim k b)))
    (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    ∀ᵐ z ∂markPrimeReference.prod (Measure.pi (fun _ : Fin k => (primeReferenceWindow a b ha : Measure ℝ))),
      z ∈ markedOversizeWindow a b →
      (∑ T : Finset (Fin k), (-1:ℝ)^(k-T.card) *
        (((actualMarkedSubsetLimit lim T true : Measure (ℝ × (T → ℝ))).rnDeriv
            (markPrimeReference.prod (Measure.pi (fun _ : T => (primeReferenceWindow a b ha : Measure ℝ))))
             (z.1,fun i => z.2 i)).toReal -
         ((actualMarkedSubsetLimit lim T false : Measure (ℝ × (T → ℝ))).rnDeriv
            (markPrimeReference.prod (Measure.pi (fun _ : T => (primeReferenceWindow a b ha : Measure ℝ))))
             (z.1,fun i => z.2 i)).toReal)) = 0 := by
  classical
  let P j := ↥(smallPrimes (D j) (S j) (E j))
  let Q j := ↥(largePrimes (D j) (S j) (E j))
  let x (j : ι) := primePosition (D j) ∘ (Subtype.val : P j → ℕ)
  let b' (j : ι) (q : Q j) := 1-primePosition (D j) q.val
  let w j : P j → ℝ≥0 := actualSmallWeight (D j) (S j) (E j) (θ j)
  let v j : P j → ℝ≥0 := actualSmallWindowWeight (D j) a b (S j) (E j) (θ j)
  let t (j : ι) (q : Q j) : ℝ≥0 := (θ j q.val).toNNReal
  let F (j : ι) (q : Q j) : Finset (P j) → ℝ := primeSubtypeCoeff _ (packetCorrection (c j) q.val)
  let ρ := primeReferenceWindow a b ha
  obtain ⟨hρ,_,_⟩ := actualSmallWindow_inputs D h₀ B δ S E θ c hD hh₀ hg ha hab hb
  have hS (T : Finset (Fin k)) (sign : Bool) :
      Tendsto (fun j => selectedMarkedAtoms (x j) (b' j) (w j) (t j) (F j) T sign)
        l (𝓝 (actualMarkedSubsetLimit lim T sign)) := by
    have hc := (Homeomorph.piCongrLeft (Y:=fun _ : T => ℝ) (T.orderIsoOfFin rfl).toEquiv).continuous
    have hcont : Continuous (fun z : ℝ × (Fin T.card → ℝ) => (z.1,
      MeasurableEquiv.piCongrLeft (fun _ : T => ℝ) (T.orderIsoOfFin rfl).toEquiv z.2)) :=
      continuous_fst.prodMk (hc.comp continuous_snd)
    exact ((FiniteMeasure.continuous_map hcont).tendsto _ |>.comp (hlim T.card sign)).congr'
      (hg.mono fun j hj => (actualCorrectionSelected_reindex T (S j) (E j) (θ j) (c j) hj sign).symm)
  have hgood : ∀ᶠ j in l, ∀ q (z : Fin k → P j), (b' j q,x j ∘ z) ∈ markedOversizeWindow a b →
      (∀ i, v j (z i) = w j (z i)) ∧ Function.Injective z ∧
       ((∑ T : Finset (Fin k), (-1:ℝ)^(Fintype.card (Fin k)-T.card)*F j q (T.image z)) = 0) := by
    filter_upwards [hg] with j hj q z hG
    obtain ⟨hW,hi,hs⟩ := hG
    have hiz : Function.Injective z := fun i j he => hi (congrArg (x _) he)
    refine ⟨fun i => if_pos ⟨(hW i).1,(hW i).2.le⟩,hiz,?_⟩
    simp_rw [F,primeSubtypeCoeff,Finset.image_image]
    have hq : q.val ∉ smallPrimes (D j) (S j) (E j) :=
      fun hq => Finset.disjoint_left.mp (split_primes_disjoint (D j) (S j) (E j)) hq q.property
    have hR : insert q.val (smallPrimes (D j) (S j) (E j)) ⊆ retainedPrimes (D j) (S j) (E j) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl|hp
      · exact (Finset.mem_filter.mp q.property).1
      · exact (Finset.mem_filter.mp hp).1
    exact actual_tuple_correction_mobius_zero (Subtype.val ∘ z) (Subtype.val_injective.comp hiz)
      (c j) (primePosition (D j)) (smallPrimes (D j) (S j) (E j)) q.val hq (fun i => (z i).property)
      (fun _ hA => hj.level _ (hA.trans hR)) hs
  have h := window_marked_mobius_signed_limit P Q x b' w v t F (markedOversizeWindow_open (I:=Fin k) a b)
    hgood ρ hρ markPrimeReference (actualMarkedSubsetLimit lim) hS
  simpa only [Fintype.card_fin] using h

#print axioms actual_marked_mobius_window_limit
end GreavesMertens
