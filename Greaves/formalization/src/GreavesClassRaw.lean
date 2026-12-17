import GreavesRetained
import GreavesRawFromPackets

namespace GreavesFinite

theorem r05_class_label_small (beta tau U : Nat) (hbt : beta ≤ tau)
    (t : Bool) (u : Nat) (hu : u ∈ r05Classes beta U t) :
    IntervalSmallPrimes (r05Cut beta tau t) u := by
  cases t
  · have he : u = 1 := by simpa [r05Classes] using hu
    subst u
    intro p hp hpd
    have hh := Nat.dvd_one.mp hpd
    have hp1 := hp.1
    omega
  · have h := (r05_mem_tauLabels beta U u).mp (by simpa [r05Classes] using hu)
    exact r05_tau_label_small hbt h

/-- No prime can belong to both sides of a cutoff decomposition, so
distinct-factor counts add exactly. -/
theorem r05_cut_distinct_count {cut u m : Nat} (hu : 0 < u) (hm : 0 < m)
    (hU : IntervalSmallPrimes cut u) (hM : IntervalRoughPrimes cut m) :
    distinctPrimeCount (u*m) = distinctPrimeCount u + distinctPrimeCount m := by
  have hpos := Nat.mul_pos hu hm
  have hdis : ∀ p ∈ primeDivisorList u, p ∉ primeDivisorList m := by
    intro p hp hpm
    obtain ⟨hpp, hpd⟩ := (mem_primeDivisorList_iff hu).mp hp
    have hh := hU p hpp hpd
    have hh' := hM p hpp ((mem_primeDivisorList_iff hm).mp hpm).2
    omega
  have h := distinctPrimeCount_eq_of_list hpos
    (nodup_append_disjoint (primeDivisorList_nodup u) (primeDivisorList_nodup m) hdis)
    (fun p => by
      rw [List.mem_append, mem_primeDivisorList_iff hu, mem_primeDivisorList_iff hm]
      constructor
      · rintro (⟨hp, hd⟩ | ⟨hp, hd⟩)
        · exact ⟨hp, Nat.dvd_trans hd (Nat.dvd_mul_right _ _)⟩
        · exact ⟨hp, Nat.dvd_trans hd (Nat.dvd_mul_left _ _)⟩
      · rintro ⟨hp, hd⟩
        rcases prime_dvd_mul hp hd with hh | hh
        · exact Or.inl ⟨hp, hh⟩
        · exact Or.inr ⟨hp, hh⟩)
  rw [List.length_append] at h
  exact h.symm

theorem r05_class_size_transfer {X U V u m : Nat} (hu : u ≤ X^U) (hm : m ≤ X^V) :
    u*m ≤ X^(U+V) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hu hm

/-- RawTable from the actual two-threshold original partition and
replacement packet tables. No original-row permutation, hBefore, or
original retained-row size assumptions appear in this interface. -/
theorem r05_rawTable_from_classes (beta tau U X Y A : Nat)
    (after : Bool → Nat → List Nat) (K : Bool → Nat)
    (hbt : beta ≤ tau) (hX : 0 < X) (hInterval : Y+X ≤ X^A)
    (hNewSize : ∀ t, ∀ u ∈ r05Classes beta U t, ∀ m ∈ after t u,
      0 < u*m ∧ u*m ≤ X^A)
    (hAfter : ∀ t, ∀ u ∈ r05Classes beta U t, ∀ m ∈ after t u,
      IntervalRoughPacket (r05Cut beta tau t) X m)
    (hShort : ∀ t, ∀ u ∈ r05Classes beta U t, ∀ d : Nat, 0 < d → d ≤ X →
      IntervalRoughPacket (r05Cut beta tau t) X d →
      divisorCount (after t u) id d = divisorCount (r05Before beta tau U X Y t u) id d)
    (hLong : ∀ t, ∀ d : Nat, X < d → IntervalRoughPacket (r05Cut beta tau t) X d →
      divisorCount ((r05Classes beta U t).flatMap (after t)) id d ≤ K t) :
    RawTable (List.range X)
      (intervalIndexValue (intervalCombined (r05Retained beta tau U X Y)
        [false,true] (r05Classes beta U)
        (fun t u => (after t u).map (fun m => u*m))))
        Y X A (1+([false,true].map K).sum) := by
  apply rawTable_from_packet_counts Y X A (r05Retained beta tau U X Y)
    [false,true] (r05Classes beta U) (r05Cut beta tau) (fun _ u => u)
    (r05Before beta tau U X Y) after K hX
  · intro n hn
    have hh := (translatedInterval_mem Y X n).mp (r05_mem_bucket.mp hn).1
    exact ⟨by omega, Nat.le_trans hh.2 hInterval⟩
  · exact fun t _ => hNewSize t
  · exact r05_original_interval_perm beta tau U X Y
  · exact fun t _ u hu => r05_class_label_small beta tau U hbt t u hu
  · exact fun t _ u _ m hm => r05_before_rough beta tau U X Y t u m hm
  · exact fun t _ => hAfter t
  · exact fun t _ => hShort t
  · exact fun t _ => hLong t

#print axioms r05_class_label_small
#print axioms r05_cut_distinct_count
#print axioms r05_class_size_transfer
#print axioms r05_rawTable_from_classes

end GreavesFinite
