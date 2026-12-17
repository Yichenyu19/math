import GreavesActualClass

/-! The three short interval tests and the class-sensitive wall test. -/
noncomputable section
namespace GreavesFinite
open Finset
open scoped BigOperators

def oneIf (P : Prop) : ℝ := by
  classical exact if P then 1 else 0

@[simp] theorem oneIf_of_true {P : Prop} (h : P) : oneIf P = 1 := by classical simp [oneIf,h]
@[simp] theorem oneIf_of_false {P : Prop} (h : ¬P) : oneIf P = 0 := by classical simp [oneIf,h]
theorem oneIf_nonneg (P : Prop) : 0 ≤ oneIf P := by classical by_cases h : P <;> simp [h]
theorem oneIf_le_one (P : Prop) : oneIf P ≤ 1 := by classical by_cases h : P <;> simp [h]

def primeBand (cut X : ℕ) : Finset ℕ := by
  classical exact (Ioc cut X).filter Nat.Prime

@[simp] theorem mem_primeBand {cut X p : ℕ} :
    p ∈ primeBand cut X ↔ cut < p ∧ p ≤ X ∧ p.Prime := by
  classical simp [primeBand, and_assoc]

theorem native_prime_iff (p : ℕ) : p.Prime ↔ IsPrime p := by rw [Nat.prime_def]; rfl

/-- Indicator majorant for squares restricted to primes of the cutoff band.
The first contribution is p|v for p|d; the second is p²|v. -/
def squareTest (cut X d v : ℕ) : ℝ := by
  classical
  exact (∑ p ∈ (primeBand cut X).filter (fun p => p ∣ d), oneIf (p ∣ v)) +
    ∑ p ∈ primeBand cut X, oneIf (p*p ∣ v)

def squareTestMean (cut X d : ℕ) : ℝ := by
  classical
  exact (∑ p ∈ (primeBand cut X).filter (fun p => p ∣ d), (1 : ℝ)/(p : ℝ)) +
    ∑ p ∈ primeBand cut X, (1 : ℝ)/(↑(p*p) : ℝ)

theorem roughPrimes_mul_iff {cut d v : ℕ} (h : IntervalRoughPrimes cut d) :
    IntervalRoughPrimes cut (d*v) ↔ IntervalRoughPrimes cut v := by
  constructor
  · intro h' p hp hv
    exact h' p hp (dvd_mul_of_dvd_right hv d)
  · intro h' p hp hdv
    rcases prime_dvd_mul hp hdv with hd | hv
    · exact h p hp hd
    · exact h' p hp hv

theorem squareTest_nonneg (cut X d v : ℕ) : 0 ≤ squareTest cut X d v := by
  classical
  exact add_nonneg (sum_nonneg fun _ _ => oneIf_nonneg _)
    (sum_nonneg fun _ _ => oneIf_nonneg _)

/-- A square in d*v (d itself squarefree) triggers one of the actual tests. -/
theorem one_le_squareTest_of_bad {cut X d v : ℕ} (hd : Squarefree d)
    (h : ¬ R05NoSquares cut X (d*v)) : 1 ≤ squareTest cut X d v := by
  classical
  unfold R05NoSquares at h
  push Not at h
  obtain ⟨p,hp,hcut,hpx,hdiv⟩ := h
  have hp' := (native_prime_iff p).mpr hp
  have hBand : p ∈ primeBand cut X := mem_primeBand.mpr ⟨hcut,hpx,hp'⟩
  have hpPos := hp'.pos
  by_cases hpd : p ∣ d
  · obtain ⟨a,rfl⟩ := hpd
    have hpa : ¬ p ∣ a := by
      intro ha
      exact hp'.not_isUnit (hd p (by rwa [Nat.mul_dvd_mul_iff_left hpPos]))
    have hpav : p ∣ a*v := by
      rwa [Nat.mul_assoc,Nat.mul_dvd_mul_iff_left hpPos] at hdiv
    have hpv : p ∣ v := (hp'.dvd_mul.mp hpav).resolve_left hpa
    have hmem : p ∈ (primeBand cut X).filter (fun q => q ∣ p*a) :=
      mem_filter.mpr ⟨hBand,Nat.dvd_mul_right ..⟩
    have hle := single_le_sum (s := (primeBand cut X).filter (fun q => q ∣ p*a))
      (f := fun q => oneIf (q ∣ v)) (fun _ _ => oneIf_nonneg _) hmem
    rw [oneIf_of_true hpv] at hle
    unfold squareTest
    exact hle.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => oneIf_nonneg _))
  · have hco := hp'.coprime_iff_not_dvd.mpr hpd
    have hpv : p*p ∣ v := by
      exact (show (p*p).Coprime d by simpa [pow_two] using hco.pow_left 2).dvd_of_dvd_mul_left hdiv
    have hle := single_le_sum (s := primeBand cut X)
      (f := fun q => oneIf (q*q ∣ v)) (fun _ _ => oneIf_nonneg _) hBand
    rw [oneIf_of_true hpv] at hle
    unfold squareTest
    exact hle.trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => oneIf_nonneg _))

theorem admissible_sandwich {cut X d v : ℕ}
    (hd : Squarefree d) (hdr : IntervalRoughPrimes cut d) {lo hi : ℝ}
    (hlo : lo ≤ oneIf (IntervalRoughPrimes cut v))
    (hhi : oneIf (IntervalRoughPrimes cut v) ≤ hi) :
    lo - squareTest cut X d v ≤
      oneIf (IntervalRoughPrimes cut (d*v) ∧ R05NoSquares cut X (d*v)) ∧
    oneIf (IntervalRoughPrimes cut (d*v) ∧ R05NoSquares cut X (d*v)) ≤ hi := by
  classical
  rw [roughPrimes_mul_iff hdr]
  by_cases hr : IntervalRoughPrimes cut v
  · by_cases hs : R05NoSquares cut X (d*v)
    · simp [hr,hs] at hlo hhi ⊢
      exact ⟨by linarith [squareTest_nonneg cut X d v],hhi⟩
    · simp [hr,hs] at hlo hhi ⊢
      exact ⟨by linarith [one_le_squareTest_of_bad hd hs],by linarith⟩
  · simp [hr] at hlo hhi ⊢
    exact ⟨by linarith [squareTest_nonneg cut X d v],hhi⟩

theorem natCast_card_filter_eq_sum_oneIf (F : Finset α) (P : α → Prop)
    [DecidablePred P] :
    ((F.filter P).card : ℝ) = ∑ a ∈ F, oneIf (P a) := by
  classical
  calc
    _ = ∑ _ ∈ F.filter P, (1 : ℝ) := by simp
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases h : P a <;> simp [h]

theorem actualClassM_le_ge_tests {beta tau U X Y u d : ℕ} {t : Bool}
    (hbt : beta ≤ tau) (hu : u ∈ r05Classes beta U t)
    (hu0 : 0 < u) (hd : Squarefree d)
    (hdr : IntervalRoughPrimes (r05Cut beta tau t) d)
    (lo hi : ℕ → ℝ)
    (hlo : ∀ v, lo v ≤ oneIf (IntervalRoughPrimes (r05Cut beta tau t) v))
    (hhi : ∀ v, oneIf (IntervalRoughPrimes (r05Cut beta tau t) v) ≤ hi v) :
    let Q := quotientInterval Y X (u*d)
    let M := (actualClassM beta tau U X Y t u d : ℝ)
    (∑ v ∈ Q, lo v) - (∑ v ∈ Q, squareTest (r05Cut beta tau t) X d v) ≤ M ∧
      M ≤ ∑ v ∈ Q, hi v := by
  classical
  dsimp
  rw [actualClassM_eq_card hbt hu hu0 (Nat.pos_of_ne_zero hd.ne_zero),
    classCofactors,natCast_card_filter_eq_sum_oneIf, ← Finset.sum_sub_distrib]
  exact ⟨sum_le_sum (fun v _ => (admissible_sandwich hd hdr (hlo v) (hhi v)).1),
    sum_le_sum (fun v _ => (admissible_sandwich hd hdr (hlo v) (hhi v)).2)⟩

end GreavesFinite
#print axioms GreavesFinite.one_le_squareTest_of_bad
#print axioms GreavesFinite.actualClassM_le_ge_tests
