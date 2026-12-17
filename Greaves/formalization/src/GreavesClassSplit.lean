import GreavesRoughInterval
import GreavesFactorList

namespace GreavesFinite

theorem r05_cut_split_unique {cut n u m v w : Nat}
    (hu : 0 < u) (hv : 0 < v) (hna : n = u*m) (hnb : n = v*w)
    (hU : IntervalSmallPrimes cut u) (hV : IntervalSmallPrimes cut v)
    (hM : IntervalRoughPrimes cut m) (hW : IntervalRoughPrimes cut w) :
    u = v ∧ m = w := by
  have hUV : u ∣ v :=
    (interval_supports_coprime (Or.inl hu) hU hW).dvd_of_dvd_mul_right
      (hnb ▸ (hna.symm ▸ Nat.dvd_mul_right u m))
  have hVU : v ∣ u :=
    (interval_supports_coprime (Or.inl hv) hV hM).dvd_of_dvd_mul_right
      (hna ▸ (hnb.symm ▸ Nat.dvd_mul_right v w))
  have he : u = v := Nat.dvd_antisymm hUV hVU
  subst v
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hu (hna.symm.trans hnb)⟩

/-- The two parts are precisely the cutoff-filtered prime divisor lists,
with all multiplicities in the integer decomposition retained. -/
theorem r05_cut_support_lists {cut n u m p : Nat}
    (hu : 0 < u) (hm : 0 < m) (he : n = u*m)
    (hU : IntervalSmallPrimes cut u) (hM : IntervalRoughPrimes cut m) :
    (p ∈ primeDivisorList u ↔ p ∈ primeDivisorList n ∧ p ≤ cut) ∧
    (p ∈ primeDivisorList m ↔ p ∈ primeDivisorList n ∧ cut < p) := by
  have hn : 0 < n := he.symm ▸ Nat.mul_pos hu hm
  rw [mem_primeDivisorList_iff hu, mem_primeDivisorList_iff hm, mem_primeDivisorList_iff hn, he]
  constructor
  · constructor
    · rintro ⟨hp, hd⟩
      exact ⟨⟨hp, Nat.dvd_trans hd (Nat.dvd_mul_right _ _)⟩, hU p hp hd⟩
    · rintro ⟨⟨hp, hd⟩, hcut⟩
      rcases prime_dvd_mul hp hd with h | h
      · exact ⟨hp, h⟩
      · have hh := hM p hp h
        omega
  · constructor
    · rintro ⟨hp, hd⟩
      exact ⟨⟨hp, Nat.dvd_trans hd (Nat.dvd_mul_left _ _)⟩, hM p hp hd⟩
    · rintro ⟨⟨hp, hd⟩, hcut⟩
      rcases prime_dvd_mul hp hd with h | h
      · have hh := hU p hp h
        omega
      · exact ⟨hp, h⟩

def R05NoSquares (cut X n : Nat) : Prop :=
  ∀ p, IsPrime p → cut < p → p ≤ X → ¬ p*p ∣ n

def R05TauLabel (beta U u : Nat) : Prop :=
  ∃ p e : Nat, IsPrime p ∧ p ≤ beta ∧ 0 < e ∧ u = p^e ∧ u ≤ U

def R05BetaRow (beta X n : Nat) : Prop :=
  IntervalRoughPrimes beta n ∧ R05NoSquares beta X n

def R05TauRow (beta tau U X u n : Nat) : Prop :=
  R05TauLabel beta U u ∧
    ∃ m : Nat, n = u*m ∧ IntervalRoughPrimes tau m ∧ R05NoSquares tau X m

theorem r05_tau_label_positive {beta U u : Nat} (h : R05TauLabel beta U u) : 0 < u := by
  obtain ⟨p, e, hp, _, _, he, _⟩ := h
  rw [he]
  exact Nat.pow_pos (by have := hp.1; omega)

theorem r05_tau_label_small {beta tau U u : Nat} (hbt : beta ≤ tau)
    (h : R05TauLabel beta U u) : IntervalSmallPrimes tau u := by
  obtain ⟨p, e, hp, hpB, hne, he, _⟩ := h
  intro q hq hqU
  rw [he] at hqU
  have heq : q = p := by
    clear he hne
    induction e with
    | zero =>
      have hh := Nat.dvd_one.mp hqU
      have := hq.1
      omega
    | succ e ih =>
      rw [Nat.pow_succ] at hqU
      rcases prime_dvd_mul hq hqU with hd | hd
      · exact ih hd
      · exact prime_dvd_prime hq hp hd
  omega

theorem r05_beta_tau_disjoint {beta tau U X u n : Nat}
    (hB : R05BetaRow beta X n) (hT : R05TauRow beta tau U X u n) : False := by
  obtain ⟨⟨p, e, hp, hpb, he, hpow, _⟩, m, hn, _, _⟩ := hT
  have hpow' : p ∣ u := by
    rw [hpow]
    exact Nat.dvd_of_pow_dvd (by omega : 1 ≤ e) (Nat.dvd_refl _) |> (by simpa using ·)
  have hd : p ∣ n := hn.symm ▸ Nat.dvd_trans hpow' (Nat.dvd_mul_right u m)
  have hh := hB.1 p hp hd
  omega

theorem r05_tau_label_unique {beta tau U X u v n : Nat} (hbt : beta ≤ tau)
    (hu : R05TauRow beta tau U X u n) (hv : R05TauRow beta tau U X v n) : u = v := by
  obtain ⟨hul, m, hm, hmr, _⟩ := hu
  obtain ⟨hvl, w, hw, hwr, _⟩ := hv
  exact (r05_cut_split_unique (r05_tau_label_positive hul) (r05_tau_label_positive hvl)
    hm hw (r05_tau_label_small hbt hul) (r05_tau_label_small hbt hvl) hmr hwr).1

theorem r05_tau_quotient {beta tau U X u n : Nat} (h : R05TauRow beta tau U X u n) :
    n = u*(n/u) ∧ IntervalRoughPrimes tau (n/u) ∧ R05NoSquares tau X (n/u) := by
  obtain ⟨hl, m, he, hr, hs⟩ := h
  have hdiv : n/u = m := by
    rw [he, Nat.mul_div_cancel_left m (r05_tau_label_positive hl)]
  rw [hdiv]
  exact ⟨he, hr, hs⟩

#print axioms r05_cut_split_unique
#print axioms r05_cut_support_lists
#print axioms r05_tau_label_positive
#print axioms r05_tau_label_small
#print axioms r05_beta_tau_disjoint
#print axioms r05_tau_label_unique
#print axioms r05_tau_quotient

end GreavesFinite
