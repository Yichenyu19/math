import GreavesClassCounts
import GreavesRepairSupply
import GreavesClassAssembly

namespace GreavesFinite
open Finset
open scoped BigOperators

variable {ι π : Type*} [Fintype ι] [Fintype π] [DecidableEq ι] [DecidableEq π]

noncomputable def r05FinsetValues (I : Finset ι) (v : ι → Nat) : List Nat :=
  I.toList.map v

private theorem r05_tally_filter {α : Type*} (p : α → Bool) (xs : List α) :
    tally p xs = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [tally,h,ih,Nat.add_comm]

/- Change only the row container: numeric values are still a list and
may repeat. Distinct row indices are counted separately. -/
omit [Fintype ι] in
theorem r05_finset_values_count (I : Finset ι) (v : ι → Nat) (d : Nat) :
    divisorCount (r05FinsetValues I v) id d = GreavesLabels.divisorCountOn I v d := by
  classical
  let rows := I.toList.filter (fun i => decide (d ∣ v i))
  have hSet : rows.toFinset = I.filter (fun i => d ∣ v i) := by
    ext i
    simp [rows]
  have hNd : rows.Nodup := List.filter_sublist.nodup I.nodup_toList
  have hlen := List.toFinset_card_of_nodup hNd
  rw [hSet] at hlen
  unfold r05FinsetValues divisorCount GreavesLabels.divisorCountOn
  have ht : tally (fun j : Nat => decide (d ∣ j)) (I.toList.map v) =
      tally (fun i => decide (d ∣ v i)) I.toList := by
    induction I.toList with
    | nil => rfl
    | cons i is ih => simp [tally, ih]
  change tally (fun j : Nat => decide (d ∣ j)) (I.toList.map v) = _
  rw [ht, r05_tally_filter]
  exact hlen.symm

noncomputable def r05ClassIndexRows (classes : List Nat) (cls : ι → ↥classes.toFinset)
    (u : Nat) : Finset ι :=
  univ.filter (fun i => (cls i).val = u)

omit [DecidableEq ι] in
theorem r05_class_index_rows_eq (classes : List Nat) (cls : ι → ↥classes.toFinset)
    (u : ↥classes.toFinset) : r05ClassIndexRows classes cls u.val = GreavesLabels.classRows cls u := by
  ext i
  simp only [r05ClassIndexRows, GreavesLabels.classRows, mem_filter, mem_univ, true_and]
  exact ⟨Subtype.ext, fun h => congrArg Subtype.val h⟩

noncomputable def r05LabeledValues (classes : List Nat) (cls : ι → ↥classes.toFinset)
    (v : ι → Nat) (u : Nat) : List Nat :=
  r05FinsetValues (r05ClassIndexRows classes cls u) v

/-- Every fresh-labeled index goes into precisely one class. -/
theorem r05_labeled_values_joint_count (classes : List Nat) (hcl : classes.Nodup)
    (cls : ι → ↥classes.toFinset) (v : ι → Nat) (d : Nat) :
    divisorCount (classes.flatMap (r05LabeledValues classes cls v)) id d =
      GreavesLabels.divisorCountOn univ v d := by
  classical
  let IX := fun u => (r05ClassIndexRows classes cls u).toList
  have hNd : (classes.flatMap IX).Nodup := by
    apply repair_flatten_labels_nodup classes IX hcl
    · intro u _
      exact (r05ClassIndexRows classes cls u).nodup_toList
    · intro u _ w _ hne i hi hw
      have h1 : (cls i).val = u := by simpa [IX, r05ClassIndexRows] using hi
      have h2 : (cls i).val = w := by simpa [IX, r05ClassIndexRows] using hw
      exact hne (h1.symm.trans h2)
  have hPerm : (classes.flatMap IX).Perm (univ : Finset ι).toList := by
    apply (List.perm_ext_iff_of_nodup hNd (univ : Finset ι).nodup_toList).mpr
    intro i
    simp only [Finset.mem_toList, Finset.mem_univ, iff_true]
    apply List.mem_flatMap.mpr
    refine ⟨(cls i).val, List.mem_toFinset.mp (cls i).property, ?_⟩
    simp [IX, r05ClassIndexRows]
  have hMap : classes.flatMap (r05LabeledValues classes cls v) =
      (classes.flatMap IX).map v := by
    rw [List.map_flatMap]
    rfl
  rw [hMap, interval_divisorCount_perm (hPerm.map v) id d]
  exact r05_finset_values_count univ v d

private theorem r05_joint_append_counts (classes : List Nat) (bulk labels : Nat → List Nat)
    (d : Nat) :
    divisorCount (classes.flatMap (fun u => bulk u ++ labels u)) id d =
      divisorCount (classes.flatMap bulk) id d + divisorCount (classes.flatMap labels) id d := by
  induction classes with
  | nil => rfl
  | cons u classes ih =>
    simp only [List.flatMap_cons, interval_divisorCount_append, ih]
    omega

theorem r05_packet_of_labeled_product (val : π ↪ Nat) (S : Finset π) (cut X : Nat)
    (h : ∀ p ∈ S, (val p).Prime ∧ cut < val p ∧ val p ≤ X) :
    IntervalRoughPacket cut X (GreavesLabels.rowProduct val S) := by
  have hPrime (p : Nat) : p.Prime ↔ IsPrime p := by
    rw [Nat.prime_def]
    rfl
  obtain ⟨hpos, hSq, he⟩ := GreavesLabels.rowProduct_shape val S (fun p hp => (h p hp).1)
  refine ⟨?_, fun p hp => (Nat.squarefree_iff_prime_squarefree.mp hSq) p ((hPrime p).mpr hp)⟩
  intro p hp hpd
  have hm := Nat.mem_primeFactors.mpr ⟨(hPrime p).mpr hp, hpd, Nat.ne_of_gt hpos⟩
  rw [he] at hm
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hm
  exact (h q hq).2

noncomputable def r05AfterWithBulk (classes : List Nat) (cls : ι → ↥classes.toFinset)
    (v : ι → Nat) (bulk : Nat → List Nat) (u : Nat) : List Nat :=
  bulk u ++ r05LabeledValues classes cls v u

/-- The finite labelled output plus the separately rounded bulk gives
exactly the class tables needed by r05_combined_counts. Its long count,
over all classes together, is the old bulk bound plus one. -/
theorem r05_after_with_bulk_counts (classes : List Nat) (hcl : classes.Nodup)
    (cls : ι → ↥classes.toFinset) (val : π ↪ Nat) (free : Finset π)
    (q : ↥classes.toFinset → ↥free → Nat) (base assigned : ι → Finset π)
    (before bulk : Nat → List Nat) (cut X K : Nat)
    (hV : ∀ p, (val p).Prime ∧ cut < val p ∧ val p ≤ X)
    (hBP : ∀ u ∈ classes, ∀ m ∈ bulk u, IntervalRoughPacket cut X m)
    (hShortLab : ∀ g d, 0 < d → d ≤ X →
      GreavesLabels.divisorCountOn (GreavesLabels.classRows cls g)
        (fun i => GreavesLabels.rowProduct val (assigned i)) d =
      GreavesLabels.divisorCountOn (GreavesLabels.classRows cls g)
        (fun i => GreavesLabels.rowProduct val (base i)) d +
      GreavesLabels.prescribedFreeCount val free q g d)
    (hLongLab : ∀ d, X < d → GreavesLabels.divisorCountOn univ
      (fun i => GreavesLabels.rowProduct val (assigned i)) d ≤ 1)
    (hMatch : ∀ u (hu : u ∈ classes) d, 0 < d → d ≤ X → IntervalRoughPacket cut X d →
      divisorCount (bulk u) id d +
        (GreavesLabels.divisorCountOn (GreavesLabels.classRows cls ⟨u,List.mem_toFinset.mpr hu⟩)
          (fun i => GreavesLabels.rowProduct val (base i)) d +
          GreavesLabels.prescribedFreeCount val free q ⟨u,List.mem_toFinset.mpr hu⟩ d) =
      divisorCount (before u) id d)
    (hLongBulk : ∀ d, X < d → IntervalRoughPacket cut X d →
      divisorCount (classes.flatMap bulk) id d ≤ K) :
    let after := r05AfterWithBulk classes cls (fun i => GreavesLabels.rowProduct val (assigned i)) bulk
    (∀ u ∈ classes, ∀ m ∈ after u, IntervalRoughPacket cut X m) ∧
    (∀ u ∈ classes, ∀ d, 0 < d → d ≤ X → IntervalRoughPacket cut X d →
      divisorCount (after u) id d = divisorCount (before u) id d) ∧
    (∀ d, X < d → IntervalRoughPacket cut X d → divisorCount (classes.flatMap after) id d ≤ K+1) := by
  dsimp
  constructor
  · intro u hu m hm
    rcases List.mem_append.mp hm with hb | hl
    · exact hBP u hu m hb
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      exact r05_packet_of_labeled_product val (assigned i) cut X (fun p _ => hV p)
  · constructor
    · intro u hu d hd hdX hR
      unfold r05AfterWithBulk r05LabeledValues
      rw [interval_divisorCount_append, r05_finset_values_count]
      let g : ↥classes.toFinset := ⟨u,List.mem_toFinset.mpr hu⟩
      rw [show r05ClassIndexRows classes cls u = GreavesLabels.classRows cls g
        from r05_class_index_rows_eq classes cls g, hShortLab g d hd hdX]
      exact hMatch u hu d hd hdX hR
    · intro d hd hR
      unfold r05AfterWithBulk
      rw [r05_joint_append_counts, r05_labeled_values_joint_count classes hcl]
      exact Nat.add_le_add (hLongBulk d hd hR) (hLongLab d hd)

/-- Direct composition: construct the finite label assignment, expose
the exact row and class degrees, and retain the List counts including bulk. -/
theorem r05_labeled_after_with_bulk_exists (classes : List Nat) (hcl : classes.Nodup)
    (cls : ι → ↥classes.toFinset) (base : ι → Finset π) (free : Finset π) (val : π ↪ Nat)
    (k : ι → Nat) (q : ↥classes.toFinset → ↥free → Nat) (before bulk : Nat → List Nat)
    (cut X B D M K : Nat) (hbd : 1 ≤ B) (hmd : 1 ≤ M) (hDM : D ≤ M)
    (hV : ∀ p, (val p).Prime ∧ cut < val p ∧ val p ≤ X)
    (hsep : ∀ p ∈ free, ∀ s, p ≠ s → X < val p * val s)
    (hprod : ∀ i, GreavesLabels.rowProduct val (base i) ≤ X)
    (hdis : ∀ i, Disjoint (base i) free)
    (hB : ∀ i, (base i).card + k i ≤ B)
    (hD : ∀ p : ↥free, (∑ g, q g p) ≤ D)
    (hM : ∀ p, (GreavesLabels.appear base p).card ≤ M)
    (hEq : ∀ g, (∑ i ∈ GreavesLabels.classRows cls g, k i) =
      GreavesLabels.thresholdClassTotal free q g)
    (hTot : ∀ i, 2 * B^2 * D * M < GreavesLabels.thresholdClassTotal free q (cls i))
    (hBP : ∀ u ∈ classes, ∀ m ∈ bulk u, IntervalRoughPacket cut X m)
    (hMatch : ∀ u (hu : u ∈ classes) d, 0 < d → d ≤ X → IntervalRoughPacket cut X d →
      divisorCount (bulk u) id d +
        (GreavesLabels.divisorCountOn (GreavesLabels.classRows cls ⟨u,List.mem_toFinset.mpr hu⟩)
          (fun i => GreavesLabels.rowProduct val (base i)) d +
          GreavesLabels.prescribedFreeCount val free q ⟨u,List.mem_toFinset.mpr hu⟩ d) =
      divisorCount (before u) id d)
    (hLongBulk : ∀ d, X < d → IntervalRoughPacket cut X d →
      divisorCount (classes.flatMap bulk) id d ≤ K) :
    ∃ assigned : ι → Finset π,
      (∀ i, assigned i \ free = base i ∧ (assigned i ∩ free).card = k i) ∧
      (∀ g (p : ↥free), (GreavesLabels.inClass assigned (GreavesLabels.classRows cls g) p.val).card
        = q g p) ∧
      let after := r05AfterWithBulk classes cls (fun i => GreavesLabels.rowProduct val (assigned i)) bulk
      (∀ u ∈ classes, ∀ m ∈ after u, IntervalRoughPacket cut X m) ∧
      (∀ u ∈ classes, ∀ d, 0 < d → d ≤ X → IntervalRoughPacket cut X d →
        divisorCount (after u) id d = divisorCount (before u) id d) ∧
      (∀ d, X < d → IntervalRoughPacket cut X d → divisorCount (classes.flatMap after) id d ≤ K+1) := by
  obtain ⟨assigned, hAssigned, hClass, hShort, hLong⟩ :=
    GreavesLabels.labeled_rough_rows_counts cls base free val k q X B D M hbd hmd hDM
      (fun p => ⟨(hV p).1, (hV p).2.2⟩) hsep hprod hdis hB hD hM hEq hTot
  exact ⟨assigned, hAssigned, hClass,
    r05_after_with_bulk_counts classes hcl cls val free q base assigned before bulk
      cut X K hV hBP hShort hLong hMatch hLongBulk⟩

/-- Combine the two independently sourced threshold outputs into the
actual nested list of integer rows, paying one labelled count and one
bulk bound per threshold in addition to the single original-interval hit. -/
theorem r05_combined_after_of_local (beta tau U X Y : Nat) (K : Bool → Nat)
    (hbt : beta ≤ tau)
    (hLocal : ∀ t : Bool, ∃ after : Nat → List Nat,
      (∀ u ∈ r05Classes beta U t, ∀ m ∈ after u, IntervalRoughPacket (r05Cut beta tau t) X m) ∧
      (∀ u ∈ r05Classes beta U t, ∀ d, 0 < d → d ≤ X →
        IntervalRoughPacket (r05Cut beta tau t) X d →
        divisorCount (after u) id d = divisorCount (r05Before beta tau U X Y t u) id d) ∧
      (∀ d, X < d → IntervalRoughPacket (r05Cut beta tau t) X d →
        divisorCount ((r05Classes beta U t).flatMap after) id d ≤ K t+1)) :
    ∃ after : Bool → Nat → List Nat,
      (∀ t, ∀ u ∈ r05Classes beta U t, ∀ m ∈ after t u,
        IntervalRoughPacket (r05Cut beta tau t) X m) ∧
      (∀ d, 0 < d → d ≤ X →
        divisorCount (r05CombinedRows beta tau U X Y after) id d = (Y+X)/d - Y/d) ∧
      (∀ d, X < d →
        divisorCount (r05CombinedRows beta tau U X Y after) id d ≤ 1+(K false+1)+(K true+1)) := by
  classical
  let after : Bool → Nat → List Nat := fun t => Classical.choose (hLocal t)
  have hAfter : ∀ t, ∀ u ∈ r05Classes beta U t, ∀ m ∈ after t u,
      IntervalRoughPacket (r05Cut beta tau t) X m :=
    fun t => (Classical.choose_spec (hLocal t)).1
  have h := r05_combined_counts beta tau U X Y after (fun t => K t+1) hbt hAfter
    (fun t => (Classical.choose_spec (hLocal t)).2.1)
    (fun t => (Classical.choose_spec (hLocal t)).2.2)
  exact ⟨after, hAfter, h⟩

#print axioms r05_tally_filter
#print axioms r05_finset_values_count
#print axioms r05_class_index_rows_eq
#print axioms r05_labeled_values_joint_count
#print axioms r05_joint_append_counts
#print axioms r05_packet_of_labeled_product
#print axioms r05_after_with_bulk_counts
#print axioms r05_labeled_after_with_bulk_exists
#print axioms r05_combined_after_of_local

end GreavesFinite

#print axioms GreavesFinite.r05_tally_filter

#print axioms GreavesFinite.r05_joint_append_counts
