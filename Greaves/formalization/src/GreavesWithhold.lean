import GreavesBulkCore

/-! Exact withholding on the actual integer columns of the original law.
A packet is a finite set of distinct free prime labels. The supplied weights
may be the average of the K and K+1 normalized reciprocal packet laws. -/

noncomputable section
namespace GreavesBulk

open Finset
open scoped BigOperators
open GreavesReserves GreavesRounding GreavesLabels

def packetColumn (l : ℕ) (s : Finset ℕ) : ℕ := l * ∏ p ∈ s, p

def reserveWeight (S : Finset ℕ) (F : Finset (Finset ℕ)) (ρ : ℝ)
    (w : Finset ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ l ∈ S, ∑ s ∈ F, if packetColumn l s = n then (ρ/(l : ℝ))*w s else 0

private lemma packet_disjoint (free : Finset ℕ) {l : ℕ} {s : Finset ℕ}
    (hl : ∀ p ∈ l.primeFactors, p ∉ free) (hs : s ⊆ free) :
    Disjoint l.primeFactors s :=
  disjoint_left.mpr fun p hp hs' => hl p hp (hs hs')

private lemma packet_column_support (free : Finset ℕ) {l : ℕ} {s : Finset ℕ}
    (hl : Squarefree l) (hno : ∀ p ∈ l.primeFactors, p ∉ free)
    (hs : s ⊆ free) (hfree : ∀ p ∈ free, Nat.Prime p) :
    (packetColumn l s).primeFactors ∩ free = s := by
  have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => hfree p (hs hp)
  have hp : (∏ p ∈ s, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hpr p hp).ne_zero
  rw [packetColumn, Nat.primeFactors_mul hl.ne_zero hp, Nat.primeFactors_prod hpr]
  ext p
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨h|h,hf⟩
    · exact False.elim (hno p h hf)
    · exact h
  · exact fun h => ⟨Or.inr h, hs h⟩

/-- The product encoding of a base and its free packet is injective on the
actual reserve columns. -/
theorem packetColumn_injective (free : Finset ℕ) {l l' : ℕ} {s s' : Finset ℕ}
    (hl : Squarefree l) (hl' : Squarefree l')
    (hno : ∀ p ∈ l.primeFactors, p ∉ free) (hno' : ∀ p ∈ l'.primeFactors, p ∉ free)
    (hs : s ⊆ free) (hs' : s' ⊆ free) (hfree : ∀ p ∈ free, Nat.Prime p)
    (h : packetColumn l s = packetColumn l' s') : l = l' ∧ s = s' := by
  have hs_eq : s = s' := by
    rw [← packet_column_support free hl hno hs hfree,
      ← packet_column_support free hl' hno' hs' hfree, h]
  subst s'
  have hp : 0 < ∏ p ∈ s, p :=
    Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun p hp => (hfree p (hs hp)).ne_zero)
  exact ⟨Nat.eq_of_mul_eq_mul_right hp h, rfl⟩

/-- Short divisor predicates of the actual reservation products split as
in R37: see just the base, or one free prime. -/
theorem reserve_short_hits (P free : Finset ℕ) (X l d : ℕ) (s : Finset ℕ)
    (hl : Squarefree l) (hls : l.primeFactors ⊆ P \ free)
    (hs : s ⊆ free) (hf : ∀ p ∈ free, Nat.Prime p ∧ p ∈ P)
    (hsep : ∀ p ∈ free, ∀ q ∈ P, p ≠ q → X < p*q) (hd : d ≤ X) :
    d ∣ packetColumn l s ↔ if d ∈ free then d ∈ s else d ∣ l := by
  classical
  let A := l.primeFactors ∪ s
  have hno (p : ℕ) (hp : p ∈ l.primeFactors) : p ∉ free := (mem_sdiff.mp (hls hp)).2
  have hP (p : ℕ) (hp : p ∈ A) : p ∈ P := by
    rcases mem_union.mp hp with h|h
    · exact (mem_sdiff.mp (hls h)).1
    · exact (hf p (hs h)).2
  have hpr (p : ℕ) (hp : p ∈ A) : p.Prime := by
    rcases mem_union.mp hp with h|h
    · exact (Nat.mem_primeFactors.mp h).1
    · exact (hf p (hs h)).1
  have hv : (∏ p ∈ A, p) = packetColumn l s := by
    simp only [A, packetColumn]
    rw [prod_union (packet_disjoint free hno hs), Nat.prod_primeFactors_of_squarefree hl]
  have hb : A \ free = l.primeFactors := by
    ext p
    simp only [A, mem_sdiff, mem_union]
    constructor
    · rintro ⟨h|h,hnot⟩
      · exact h
      · exact False.elim (hnot (hs h))
    · intro h
      exact ⟨Or.inl h,hno p h⟩
  have hhit := short_divisor_hit_iff A free X d hpr (fun p hp => (hf p hp).1)
      (fun p _ hp q hq hne => hsep p hp q (hP q hq) hne) hd
  rw [hv, hb, Nat.prod_primeFactors_of_squarefree hl] at hhit
  by_cases h : d ∈ free
  · have he : d ∈ A ↔ d ∈ s := by
      simp [A, show d ∉ l.primeFactors from fun hp => hno d hp h]
    simpa only [ite_eq_left h, he] using hhit
  · simpa only [ite_eq_right h] using hhit

/-- Every reserved product is retained, not just the reserve as an abstract
moment measure. -/
theorem reserved_column_good (S H P free : Finset ℕ) (Dst X l : ℕ) (s : Finset ℕ)
    (hl : l ∈ S)
    (hS : ∀ l ∈ S, Squarefree l ∧ l ≤ Dst ∧ l.primeFactors ⊆ P \ free)
    (hs : s ⊆ free) (hf : ∀ p ∈ free, Nat.Prime p ∧ p ∈ P)
    (hsep : ∀ p ∈ free, ∀ q ∈ P, p ≠ q → X < p*q)
    (hH : ∀ r ∈ H, Dst < r ∧ r ≤ X ∧ r ∉ free) :
    Good H (packetColumn l s) := by
  intro r hr hh
  have hl' := hS l hl
  obtain ⟨hrL,hrX,hrf⟩ := hH r hr
  have h := (reserve_short_hits P free X l r s hl'.1 hl'.2.2 hs hf hsep hrX).mp hh
  rw [ite_eq_right hrf] at h
  exact (not_le_of_gt hrL) ((Nat.le_of_dvd (Nat.pos_of_ne_zero hl'.1.ne_zero) h).trans hl'.2.1)

private theorem reserveWeight_on (S : Finset ℕ) (F : Finset (Finset ℕ)) (ρ : ℝ)
    (w : Finset ℕ → ℝ) (l : ℕ) (s : Finset ℕ) (hl : l ∈ S) (hs : s ∈ F)
    (hinj : ∀ a ∈ S, ∀ t ∈ F, ∀ b ∈ S, ∀ u ∈ F,
      packetColumn a t = packetColumn b u → a = b ∧ t = u) :
    reserveWeight S F ρ w (packetColumn l s) = (ρ/(l : ℝ))*w s := by
  classical
  unfold reserveWeight
  rw [sum_eq_single_of_mem l hl]
  · rw [sum_eq_single_of_mem s hs]
    · simp
    · intro t ht hts
      apply ite_eq_right
      intro he
      exact hts (hinj l hl t ht l hl s hs he).2
  · intro a ha hal
    apply sum_eq_zero
    intro t ht
    apply ite_eq_right
    intro he
    exact hal (hinj a ha t ht l hl s hs he).1

/-- Reservoir weights are explicitly pushed to the actual columns.
The pointwise lower reserve of π ensures domination without assuming the
weighted bulk emerges nonnegative. -/
theorem reserve_column_bounds (C H S P free : Finset ℕ) (F : Finset (Finset ℕ))
    (Dst X : ℕ) (ρ : ℝ) (π : ℕ → ℝ) (w : Finset ℕ → ℝ) (hρ : 0 ≤ ρ)
    (hw : ∀ s ∈ F, 0 ≤ w s) (hπ : ∀ n ∈ C, 0 ≤ π n)
    (hS : ∀ l ∈ S, Squarefree l ∧ l ≤ Dst ∧ l.primeFactors ⊆ P \ free)
    (hF : ∀ s ∈ F, s ⊆ free)
    (hf : ∀ p ∈ free, Nat.Prime p ∧ p ∈ P)
    (hsep : ∀ p ∈ free, ∀ q ∈ P, p ≠ q → X < p*q)
    (hH : ∀ r ∈ H, Dst < r ∧ r ≤ X ∧ r ∉ free)
    (hπpt : ∀ l ∈ S, ∀ s ∈ F, (ρ/(l : ℝ))*w s ≤ π (packetColumn l s)) :
    (∀ n ∈ C, 0 ≤ reserveWeight S F ρ w n ∧ reserveWeight S F ρ w n ≤ π n) ∧
      (∀ n ∈ C, ¬ Good H n → reserveWeight S F ρ w n = 0) := by
  classical
  have hinj : ∀ a ∈ S, ∀ t ∈ F, ∀ b ∈ S, ∀ u ∈ F,
      packetColumn a t = packetColumn b u → a = b ∧ t = u := by
    intro a ha t ht b hb u hu h
    exact packetColumn_injective free (hS a ha).1 (hS b hb).1
      (fun p hp => (mem_sdiff.mp ((hS a ha).2.2 hp)).2)
      (fun p hp => (mem_sdiff.mp ((hS b hb).2.2 hp)).2)
      (hF t ht) (hF u hu) (fun p hp => (hf p hp).1) h
  have hz (n : ℕ) (hh : ¬ ∃ l ∈ S, ∃ s ∈ F, packetColumn l s = n) :
      reserveWeight S F ρ w n = 0 := by
    unfold reserveWeight
    apply sum_eq_zero
    intro l hl
    apply sum_eq_zero
    intro s hs
    exact ite_eq_right (fun he => hh ⟨l,hl,s,hs,he⟩)
  refine ⟨?_, ?_⟩
  · intro n hn
    by_cases h : ∃ l ∈ S, ∃ s ∈ F, packetColumn l s = n
    · obtain ⟨l, hl, s, hs, rfl⟩ := h
      rw [reserveWeight_on S F ρ w l s hl hs hinj]
      exact ⟨mul_nonneg (div_nonneg hρ (by positivity)) (hw s hs), hπpt l hl s hs⟩
    · rw [hz n h]
      exact ⟨le_rfl, hπ n hn⟩
  · intro n _ hg
    apply hz
    rintro ⟨l,hl,s,hs,rfl⟩
    exact hg (reserved_column_good S H P free Dst X l s hl hS (hF s hs) hf hsep hH)

private lemma reserve_moment_sum (C S : Finset ℕ) (F : Finset (Finset ℕ))
    (ρ : ℝ) (w : Finset ℕ → ℝ) (d : ℕ)
    (hC : ∀ l ∈ S, ∀ s ∈ F, packetColumn l s ∈ C) :
    moment C (reserveWeight S F ρ w) d =
      ∑ l ∈ S, ∑ s ∈ F, if d ∣ packetColumn l s then (ρ/(l : ℝ))*w s else 0 := by
  classical
  unfold moment reserveWeight
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [sum_ite_eq]
  simp [hC l hl s hs]

/-- Exact moments at bottom bases and individual free primes, derived by
summing the reserved masses on the actual columns. -/
theorem reserve_short_moments (C S P free : Finset ℕ) (F : Finset (Finset ℕ))
    (Dst X : ℕ) (ρ : ℝ) (w : Finset ℕ → ℝ)
    (hS : ∀ l ∈ S, Squarefree l ∧ l ≤ Dst ∧ l.primeFactors ⊆ P \ free)
    (hF : ∀ s ∈ F, s ⊆ free) (hf : ∀ p ∈ free, Nat.Prime p ∧ p ∈ P ∧ p ≤ X)
    (hsep : ∀ p ∈ free, ∀ q ∈ P, p ≠ q → X < p*q) (hDst : Dst ≤ X)
    (hC : ∀ l ∈ S, ∀ s ∈ F, packetColumn l s ∈ C) (hw : ∑ s ∈ F, w s = 1) :
    (∀ d ∈ S, moment C (reserveWeight S F ρ w) d =
      ρ * multiples S (fun l => (1 : ℝ)/(l : ℝ)) d) ∧
    (∀ p ∈ free, moment C (reserveWeight S F ρ w) p =
      reserveMass S ρ * incidenceMass F w p) := by
  classical
  have hfn : ∀ p ∈ free, Nat.Prime p ∧ p ∈ P := fun p hp => ⟨(hf p hp).1,(hf p hp).2.1⟩
  constructor
  · intro d hd
    have hdf : d ∉ free := by
      intro h
      have hp : d ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨(hf d h).1,dvd_rfl,(hf d h).1.ne_zero⟩
      exact (mem_sdiff.mp ((hS d hd).2.2 hp)).2 h
    have hdX := (hS d hd).2.1.trans hDst
    rw [reserve_moment_sum C S F ρ w d hC]
    unfold multiples
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro l hl
    have he (s : Finset ℕ) (hs : s ∈ F) : d ∣ packetColumn l s ↔ d ∣ l := by
      simpa only [ite_eq_right hdf] using
        reserve_short_hits P free X l d s (hS l hl).1 (hS l hl).2.2 (hF s hs) hfn hsep hdX
    by_cases h : d ∣ l
    · rw [ite_eq_left h]
      have hh : (∑ s ∈ F, if d ∣ packetColumn l s then (ρ/(l : ℝ))*w s else 0) =
          ∑ s ∈ F, (ρ/(l : ℝ))*w s := by
        exact sum_congr rfl (fun s hs => ite_eq_left ((he s hs).mpr h))
      rw [hh, ← mul_sum, hw]
      simp [div_eq_mul_inv]
    · rw [ite_eq_right h, mul_zero]
      exact sum_eq_zero (fun s hs => ite_eq_right (fun h' => h ((he s hs).mp h')))
  · intro p hp
    rw [reserve_moment_sum C S F ρ w p hC]
    unfold reserveMass
    rw [sum_mul]
    apply sum_congr rfl
    intro l hl
    rw [incidenceMass, sum_filter, mul_sum]
    apply sum_congr rfl
    intro s hs
    have he : p ∣ packetColumn l s ↔ p ∈ s := by
      simpa only [ite_eq_left hp] using
        reserve_short_hits P free X l p s (hS l hl).1 (hS l hl).2.2 (hF s hs) hfn hsep (hf p hp).2.2
    by_cases h : p ∈ s
    · simp [h, he.mpr h]
    · have h' : ¬ p ∣ packetColumn l s := fun h' => h (he.mp h')
      simp [h,h']

#print axioms packetColumn_injective
#print axioms reserve_short_hits
#print axioms reserved_column_good
#print axioms reserve_column_bounds
#print axioms reserve_short_moments
end GreavesBulk

#print axioms GreavesBulk.packet_disjoint

#print axioms GreavesBulk.packet_column_support

#print axioms GreavesBulk.reserveWeight_on

#print axioms GreavesBulk.reserve_moment_sum
