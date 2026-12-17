import GreavesClassPartition

namespace GreavesFinite

noncomputable def r05CombinedRows (beta tau U X Y : Nat) (after : Bool → Nat → List Nat) :
    List Nat :=
  intervalCombined (r05Retained beta tau U X Y) [false,true] (r05Classes beta U)
    (fun t u => (after t u).map (fun m => u*m))

theorem r05_retained_original {beta tau U X Y n : Nat}
    (hn : n ∈ r05Retained beta tau U X Y) :
    Y < n ∧ n ≤ Y+X ∧ r05Classify beta tau U X n = none := by
  obtain ⟨hm, hc⟩ := r05_mem_bucket.mp hn
  obtain ⟨hlo, hhi⟩ := (translatedInterval_mem Y X n).mp hm
  exact ⟨hlo, hhi, hc⟩

theorem r05_retained_nodup (beta tau U X Y : Nat) :
    (r05Retained beta tau U X Y).Nodup := by
  unfold r05Retained r05Bucket
  exact List.filter_sublist.nodup (translatedInterval_nodup Y X)

theorem r05_class_label_range {beta U X : Nat} {t : Bool} {u : Nat}
    (hX : 0 < X) (hU : U ≤ X) (hu : u ∈ r05Classes beta U t) : 0 < u ∧ u ≤ X := by
  cases t
  · have he : u = 1 := by simpa [r05Classes] using hu
    omega
  · have h := (r05_mem_tauLabels beta U u).mp (by simpa [r05Classes] using hu)
    have h0 := r05_tau_label_positive h
    obtain ⟨_, _, _, _, _, _, hle⟩ := h
    exact ⟨h0, Nat.le_trans hle hU⟩

/-- Unindexed integer counts for the two actual threshold families.
The original translated-interval contribution is paid only once. -/
theorem r05_combined_counts (beta tau U X Y : Nat) (after : Bool → Nat → List Nat)
    (K : Bool → Nat) (hbt : beta ≤ tau)
    (hAfter : ∀ t, ∀ u ∈ r05Classes beta U t, ∀ m ∈ after t u,
      IntervalRoughPacket (r05Cut beta tau t) X m)
    (hShort : ∀ t, ∀ u ∈ r05Classes beta U t, ∀ d : Nat, 0 < d → d ≤ X →
      IntervalRoughPacket (r05Cut beta tau t) X d →
      divisorCount (after t u) id d = divisorCount (r05Before beta tau U X Y t u) id d)
    (hLong : ∀ t, ∀ d : Nat, X < d → IntervalRoughPacket (r05Cut beta tau t) X d →
      divisorCount ((r05Classes beta U t).flatMap (after t)) id d ≤ K t) :
    (∀ d : Nat, 0 < d → d ≤ X →
      divisorCount (r05CombinedRows beta tau U X Y after) id d = (Y+X)/d - Y/d) ∧
    (∀ d : Nat, X < d →
      divisorCount (r05CombinedRows beta tau U X Y after) id d ≤ 1+K false+K true) := by
  have hLabel : ∀ t ∈ [false,true], ∀ u ∈ r05Classes beta U t,
      IntervalSmallPrimes (r05Cut beta tau t) u := by
    intro t _ u hu
    cases t
    · have he : u = 1 := by simpa [r05Classes] using hu
      subst u
      intro p hp hpd
      have hh := Nat.dvd_one.mp hpd
      have hp1 := hp.1
      omega
    · exact r05_tau_label_small hbt
        ((r05_mem_tauLabels beta U u).mp (by simpa [r05Classes] using hu))
  have h := interval_reconstruct_from_packet_counts Y X (r05Retained beta tau U X Y)
    [false,true] (r05Classes beta U) (r05Cut beta tau) (fun _ u => u)
    (r05Before beta tau U X Y) after K (r05_original_interval_perm beta tau U X Y)
    hLabel (fun t _ u _ m hm => r05_before_rough beta tau U X Y t u m hm)
    (fun t _ => hAfter t) (fun t _ => hShort t) (fun t _ => hLong t)
  simpa only [r05CombinedRows, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
    Nat.add_zero, Nat.add_assoc] using h

#print axioms r05_retained_original
#print axioms r05_retained_nodup
#print axioms r05_class_label_range
#print axioms r05_combined_counts

end GreavesFinite
