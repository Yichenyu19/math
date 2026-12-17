import GreavesMarginSequence

/-! Ordered one- and many-outer-atom inequalities on actual primes.
The strict slack permits passing the inequalities on open windows. -/
noncomputable section
namespace GreavesMertens
open Finset Filter
open scoped BigOperators Topology
set_option maxHeartbeats 2400000

def largeParameter (D : ℝ) (q : ℕ) := 1-primePosition D q

theorem large_tuple_packet_checks {D h₀ B δ : ℝ} (hD : 1 < D)
    (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ)
    (h : PrimeSignData D h₀ B δ S E θ c) {A : Finset ℕ}
    (hA : A ⊆ smallPrimes D S E) {k : ℕ} (q : Fin k ↪ ℕ)
    (hq : ∀ i, q i ∈ largePrimes D S E) :
    let Q := (univ : Finset (Fin k)).map q
    (A ∪ Q ⊆ retainedPrimes D S E) ∧
    packetSize (primePosition D) (A ∪ Q) ≤ packetSize (primePosition D) A+(k : ℝ) ∧
    ((A ∪ Q).card : ℝ)-packetSize (primePosition D) (A ∪ Q) =
      (A.card : ℝ)-packetSize (primePosition D) A + ∑ i, largeParameter D (q i) ∧
    coefficientKernel c (A ∪ Q) = coefficientKernel c A-∑ i,packetCorrection c (q i) A := by
  let X := smallPrimes D S E
  let Y := largePrimes D S E
  let Q := (univ : Finset (Fin k)).map q
  have hQ : Q ⊆ Y := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    exact hq i
  have hRet : A ∪ Q ⊆ retainedPrimes D S E :=
    (union_subset_union hA hQ).trans (split_primes_union D S E).le
  have hRet' : A ∪ Y ⊆ retainedPrimes D S E :=
    (union_subset_union hA Subset.rfl).trans (split_primes_union D S E).le
  have hd : Disjoint A Y := (split_primes_disjoint D S E).mono_left hA
  have hdQ : Disjoint A Q := hd.mono_right hQ
  refine ⟨hRet,?_,?_,?_⟩
  · rw [packetSize_union_of_disjoint _ hdQ]
    apply add_le_add_right
    unfold packetSize Q
    rw [sum_map]
    calc
      _ ≤ ∑ _ : Fin k,(1:ℝ) := sum_le_sum (fun i _ =>
        (position_retained_bounds hD S E (mem_filter.mp (hq i)).1).2)
      _ = _ := by simp
  · rw [card_union_of_disjoint hdQ,packetSize_union_of_disjoint _ hdQ]
    rw [show Q.card = k by simp [Q]]
    unfold largeParameter
    rw [sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_add]
    have hs : packetSize (primePosition D) Q = ∑ i, primePosition D (q i) := by
      simp only [Q,packetSize,sum_map]
    rw [hs]
    ring
  · have hs := coefficient_kernel_large_split (primePosition D) c A Y hd
      (fun p hp => (position_retained_bounds hD S E (hRet' hp)).1)
      (fun p hp => (mem_filter.mp hp).2)
      (fun p hp => h.level p (hp.trans hRet')) Q hQ
    simpa only [Q,sum_map] using hs

theorem ordered_empty_correction_bound {D h₀ B δ : ℝ} (hD : 1 < D)
    (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ)
    (h : PrimeSignData D h₀ B δ S E θ c) {k : ℕ} (q : Fin k ↪ ℕ)
    (hq : ∀ i,q i ∈ largePrimes D S E)
    {ε : ℝ} (hδ : δ ≤ ε) (hB : (k : ℝ) < B)
    (hSum : 1+ε < ∑ i,largeParameter D (q i)) :
    coefficientKernel c ∅ ≤ ∑ i,packetCorrection c (q i) ∅ := by
  let Q := (univ : Finset (Fin k)).map q
  obtain ⟨hS,hSize,hGain,hSplit⟩ := large_tuple_packet_checks hD S E θ c h
    (A := ∅) (empty_subset _) q hq
  have hx0 : packetSize (primePosition D) (∅ : Finset ℕ) = 0 := by simp [packetSize]
  change packetSize (primePosition D) (∅ ∪ Q) ≤ packetSize (primePosition D) ∅ + (k : ℝ) at hSize
  change ((∅ ∪ Q).card : ℝ) - packetSize (primePosition D) (∅ ∪ Q) =
    ((∅ : Finset ℕ).card : ℝ)-packetSize (primePosition D) ∅+∑ i,largeParameter D (q i) at hGain
  rw [hx0,zero_add] at hSize
  simp only [hx0,card_empty,Nat.cast_zero,sub_zero,zero_add] at hGain
  have ha := h.allowed (∅ ∪ Q) hS (hSize.trans_lt hB)
    (by rw [hGain]; exact (add_le_add_right hδ 1).trans_lt hSum)
  rw [hSplit] at ha
  linarith

theorem ordered_singleton_correction_forgets {D h₀ B δ : ℝ} (hD : 1 < D)
    (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ)
    (h : PrimeSignData D h₀ B δ S E θ c) {p q : ℕ}
    (hp : p ∈ smallPrimes D S E) (hq : q ∈ largePrimes D S E)
    (hPQ : largeParameter D q < primePosition D p) :
    packetCorrection c q {p} = packetCorrection c q ∅ := by
  have pne : q ≠ p := (mem_filter.mp hq).2.not_ge ∘ (fun he => he ▸ (mem_filter.mp hp).2)
  have hR : insert q ((∅ : Finset ℕ) ∪ {p}) ⊆ retainedPrimes D S E := by
    intro r hr
    simp only [empty_union,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact (mem_filter.mp hq).1
    · exact (mem_filter.mp hp).1
  simpa only [empty_union] using first_difference_ignores_set (primePosition D) c q ∅ {p}
    (by simpa using pne) (fun r hr => (position_retained_bounds hD S E (hR hr)).1)
    (by simpa [largeParameter] using hPQ) (fun T hT => h.level T (hT.trans hR))

theorem ordered_many_singleton_bound {D h₀ B δ : ℝ} (hD : 1 < D)
    (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ)
    (h : PrimeSignData D h₀ B δ S E θ c) {p : ℕ}
    (hp : p ∈ smallPrimes D S E) {k : ℕ} (q : Fin k ↪ ℕ)
    (hq : ∀ i,q i ∈ largePrimes D S E)
    {ε : ℝ} (hδ : δ ≤ ε) (hB : (k : ℝ)+1 < B)
    (hbelow : ∀ i, largeParameter D (q i) < primePosition D p)
    (hSum : primePosition D p+ε < ∑ i,largeParameter D (q i)) :
    coefficientKernel c {p} ≤ ∑ i, packetCorrection c (q i) ∅ := by
  let Q := (univ : Finset (Fin k)).map q
  obtain ⟨hS,hSize,hGain,hSplit⟩ := large_tuple_packet_checks hD S E θ c h
    (A := {p}) (singleton_subset_iff.mpr hp) q hq
  have hx := (mem_filter.mp hp).2
  have hx1 : packetSize (primePosition D) ({p} : Finset ℕ) = primePosition D p := by simp [packetSize]
  change packetSize (primePosition D) ({p} ∪ Q) ≤ packetSize (primePosition D) {p} + (k : ℝ) at hSize
  change (({p} ∪ Q).card : ℝ) - packetSize (primePosition D) ({p} ∪ Q) =
    (({p} : Finset ℕ).card : ℝ)-packetSize (primePosition D) {p}+∑ i,largeParameter D (q i) at hGain
  rw [hx1] at hSize
  simp only [hx1,card_singleton,Nat.cast_one] at hGain
  have ha := h.allowed ({p} ∪ Q) hS
    (by linarith only [hSize,hx,hB])
    (by linarith only [hGain,hSum,hδ])
  rw [hSplit] at ha
  have he : (∑ i,packetCorrection c (q i) {p}) =
      ∑ i,packetCorrection c (q i) ∅ :=
    sum_congr rfl (fun i _ => ordered_singleton_correction_forgets hD S E θ c h hp (hq i) (hbelow i))
  rw [he] at ha
  linarith

theorem ordered_one_singleton_bound {D h₀ B δ : ℝ} (hD : 1 < D)
    (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ)
    (h : PrimeSignData D h₀ B δ S E θ c) {p q : ℕ}
    (hp : p ∈ smallPrimes D S E) (hq : q ∈ largePrimes D S E)
    {ε : ℝ} (hδ : δ ≤ ε) (hB : 2 < B) (hAbove : primePosition D p+ε < largeParameter D q) :
    coefficientKernel c {p} ≤ packetCorrection c q {p} := by
  let e : Fin 1 ↪ ℕ := ⟨fun _ => q,fun _ _ _ => Subsingleton.elim _ _⟩
  let Q := (univ : Finset (Fin 1)).map e
  obtain ⟨hS,hSize,hGain,hSplit⟩ := large_tuple_packet_checks hD S E θ c h
    (A := {p}) (singleton_subset_iff.mpr hp) e (fun _ => hq)
  have hx := (mem_filter.mp hp).2
  have hx1 : packetSize (primePosition D) ({p} : Finset ℕ) = primePosition D p := by simp [packetSize]
  change packetSize (primePosition D) ({p} ∪ Q) ≤ packetSize (primePosition D) {p} + ((1 : ℕ) : ℝ) at hSize
  rw [hx1,Nat.cast_one] at hSize
  have ha := h.allowed ({p} ∪ Q) hS
    (by linarith only [hSize,hx,hB])
    (by simp only [packetSize,sum_singleton,card_singleton,Nat.cast_one,Fin.sum_univ_one] at hGain
        change (({p} ∪ Q).card : ℝ)-packetSize (primePosition D) ({p} ∪ Q) =
          1-primePosition D p+largeParameter D q at hGain
        linarith only [hGain,hAbove,hδ])
  rw [hSplit,Fin.sum_univ_one] at ha
  change coefficientKernel c {p}-packetCorrection c q {p} ≤ 0 at ha
  linarith

theorem posPart_le_sum_posPart_of {k : ℕ} (d : ℝ) (g : Fin k → ℝ)
    (h : d ≤ ∑ i,g i) : posPart d ≤ ∑ i,posPart (g i) := by
  unfold posPart
  exact max_le (h.trans (sum_le_sum (fun i _ => le_max_left _ _))) (sum_nonneg (fun i _ => le_max_right _ _))

theorem posPart_le_posPart_of {d g : ℝ} (h : d ≤ g) : posPart d ≤ posPart g :=
  max_le_max_right _ h

end GreavesMertens
#print axioms GreavesMertens.large_tuple_packet_checks
#print axioms GreavesMertens.ordered_empty_correction_bound
#print axioms GreavesMertens.ordered_many_singleton_bound
#print axioms GreavesMertens.ordered_one_singleton_bound
