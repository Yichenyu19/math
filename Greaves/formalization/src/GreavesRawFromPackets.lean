import GreavesAssembly
import GreavesRoughInterval
import GreavesIntervalIndex

/-!
The verified packet-to-integer count bridge produces the RawTable used
by the deterministic R37 tail. Duplicate integer values are preserved.
-/
namespace GreavesFinite

theorem rawTable_of_interval_counts (rows : List Nat) (Y X A C : Nat) (hX : 0 < X)
    (hRows : ∀ n ∈ rows, 0 < n ∧ n ≤ X^A)
    (hShort : ∀ d : Nat, 0 < d → d ≤ X →
      divisorCount rows id d = (Y+X)/d - Y/d)
    (hLong : ∀ d : Nat, X < d → divisorCount rows id d ≤ C) :
    RawTable (List.range X) (intervalIndexValue rows) Y X A C := by
  obtain ⟨_, hn, hm, hs, hl⟩ :=
    interval_reconstruct_indexed rows Y X C hX hShort hLong
  exact ⟨hn, by simp, fun i hi => (hRows _ (hm i hi)).1,
    fun i hi => (hRows _ (hm i hi)).2, hs, hl⟩

/-- This is the direct interface between the two analytic count-table
obligations and the checked finite tail. The original disjoint partition
is supplied as a permutation, not assumed through its count formula. -/
theorem rawTable_from_packet_counts
    (Y X A : Nat) (retained : List Nat) (ts : List τ)
    (classes : τ → List υ) (cut : τ → Nat) (labels : τ → υ → Nat)
    (before after : τ → υ → List Nat) (K : τ → Nat)
    (hX : 0 < X)
    (hRetained : ∀ n ∈ retained, 0 < n ∧ n ≤ X^A)
    (hNewSize : ∀ t ∈ ts, ∀ u ∈ classes t, ∀ m ∈ after t u,
      0 < labels t u*m ∧ labels t u*m ≤ X^A)
    (hOriginal : (intervalCombined retained ts classes
      (fun t u => (before t u).map (fun m => labels t u*m))).Perm (translatedInterval Y X))
    (hLabel : ∀ t ∈ ts, ∀ u ∈ classes t, IntervalSmallPrimes (cut t) (labels t u))
    (hBefore : ∀ t ∈ ts, ∀ u ∈ classes t, ∀ m ∈ before t u,
      IntervalRoughPrimes (cut t) m ∧
      ∀ p, IsPrime p → cut t < p → p ≤ X → ¬ p*p ∣ m)
    (hAfter : ∀ t ∈ ts, ∀ u ∈ classes t, ∀ m ∈ after t u, IntervalRoughPacket (cut t) X m)
    (hShort : ∀ t ∈ ts, ∀ u ∈ classes t, ∀ d : Nat, 0 < d → d ≤ X →
      IntervalRoughPacket (cut t) X d →
        divisorCount (after t u) id d = divisorCount (before t u) id d)
    (hLong : ∀ t ∈ ts, ∀ d : Nat, X < d → IntervalRoughPacket (cut t) X d →
      divisorCount ((classes t).flatMap (after t)) id d ≤ K t) :
    RawTable (List.range X)
      (intervalIndexValue (intervalCombined retained ts classes
        (fun t u => (after t u).map (fun m => labels t u*m))))
      Y X A (1+(ts.map K).sum) := by
  obtain ⟨hs, hl⟩ := interval_reconstruct_from_packet_counts Y X retained ts classes
    cut labels before after K hOriginal hLabel hBefore hAfter hShort hLong
  apply rawTable_of_interval_counts _ Y X A (1+(ts.map K).sum) hX _ hs hl
  intro n hn
  change n ∈ retained ++ ts.flatMap (fun t =>
    (classes t).flatMap (fun u => (after t u).map (fun m => labels t u*m))) at hn
  rcases List.mem_append.mp hn with hr | hnew
  · exact hRetained n hr
  · obtain ⟨t, ht, hclass⟩ := List.mem_flatMap.mp hnew
    obtain ⟨u, hu, hrows⟩ := List.mem_flatMap.mp hclass
    obtain ⟨m, hm, he⟩ := List.mem_map.mp hrows
    rw [← he]
    exact hNewSize t ht u hu m hm

#print axioms rawTable_of_interval_counts
#print axioms rawTable_from_packet_counts

end GreavesFinite
