import GreavesFinite

/-!
Finite greedy allocation of exceptional-row repair labels in R37.
The analytic supply of candidate primes is an explicit, separate premise.
The exclusion bound is the largest individual forbidden-list length;
we do not take the union of old factors over all rows.
-/
namespace GreavesFinite

private theorem repair_filter_complement_length (p : β → Bool) (pool : List β) :
    (pool.filter p).length + (pool.filter (fun q => !p q)).length = pool.length := by
  induction pool with
  | nil => simp
  | cons q pool ih =>
    cases h : p q <;> simp [h] <;> omega

/-- Rejecting a finite forbidden list removes at most its length from a
duplicate-free candidate list; the forbidden list itself can repeat. -/
theorem repair_remove_forbidden_size [DecidableEq β] (pool forbidden : List β)
    (hn : pool.Nodup) :
    pool.length ≤ (pool.filter (fun p => decide (p ∉ forbidden))).length +
      forbidden.length := by
  let good : β → Bool := fun p => decide (p ∉ forbidden)
  have hlen := repair_filter_complement_length good pool
  have hle : (pool.filter (fun p => !good p)).length ≤ forbidden.length := by
    apply (List.filter_sublist.nodup hn).length_le_of_subset
    intro p hm
    have h := (List.mem_filter.mp hm).2
    simpa [good] using h
  change pool.length ≤ (pool.filter good).length + forbidden.length
  omega

/-- Allocate J disjoint eligible labels to each row of S, leaving all other
rows unmodified. A single uniform bound F for each row's banned labels
suffices at every greedy step. -/
theorem greedy_repair_allocate [DecidableEq β] (S : List α) (pool : List β)
    (forbidden : α → List β) (J F : Nat)
    (hS : S.Nodup) (hp : pool.Nodup)
    (hF : ∀ i ∈ S, (forbidden i).length ≤ F)
    (hSize : S.length * J + F ≤ pool.length) :
    ∃ rs : α → List β,
      (∀ i ∈ S, (rs i).Nodup ∧ (rs i).length = J ∧
        ∀ p ∈ rs i, p ∈ pool ∧ p ∉ forbidden i) ∧
      (∀ i, i ∉ S → rs i = []) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ p ∈ rs i, p ∉ rs j) := by
  classical
  induction S generalizing pool with
  | nil => exact ⟨fun _ => [], by simp, by simp, by simp⟩
  | cons i S ih =>
    have hiS : i ∈ i :: S := by simp
    have hlocal := hF i hiS
    let good := pool.filter (fun p => decide (p ∉ forbidden i))
    let head := good.take J
    let rest := pool.filter (fun p => decide (p ∉ head))
    have hs : S.length * J + J + F ≤ pool.length := by
      simpa [Nat.add_mul] using hSize
    have hgood : pool.length ≤ good.length + (forbidden i).length :=
      repair_remove_forbidden_size pool (forbidden i) hp
    have hJ : J ≤ good.length := by omega
    have hhLen : head.length = J := by
      simp [head, List.length_take, Nat.min_eq_left hJ]
    have hhN : head.Nodup :=
      (List.take_sublist ..).nodup ((List.filter_sublist (p := fun p => decide (p ∉ forbidden i))).nodup hp)
    have hh : ∀ p ∈ head, p ∈ pool ∧ p ∉ forbidden i := by
      intro p hpm
      have hg : p ∈ good := (List.take_sublist ..).subset hpm
      obtain ⟨hpool, hgood⟩ := List.mem_filter.mp hg
      exact ⟨hpool, of_decide_eq_true hgood⟩
    have hrN : rest.Nodup := List.filter_sublist.nodup hp
    have hr : ∀ p ∈ rest, p ∈ pool ∧ p ∉ head := by
      intro p hpm
      obtain ⟨ha, hb⟩ := List.mem_filter.mp hpm
      exact ⟨ha, of_decide_eq_true hb⟩
    have hrBound : pool.length ≤ rest.length + head.length :=
      repair_remove_forbidden_size pool head hp
    have hrSize : S.length * J + F ≤ rest.length := by omega
    obtain ⟨tail, htail, htailEmpty, htailDis⟩ :=
      ih rest (List.nodup_cons.mp hS).2 hrN
        (fun j hj => hF j (List.mem_cons_of_mem _ hj)) hrSize
    let rs : α → List β := fun j => if j = i then head else tail j
    have hri : rs i = head := by simp [rs]
    have hjTail : ∀ j ∈ S, rs j = tail j := by
      intro j hj
      have hji : j ≠ i := fun he => (List.nodup_cons.mp hS).1 (he ▸ hj)
      simp [rs, hji]
    refine ⟨rs, ?_, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [hri]
        exact ⟨hhN, hhLen, hh⟩
      · rw [hjTail j hj]
        obtain ⟨hnd, hl, hok⟩ := htail j hj
        exact ⟨hnd, hl, fun p hpm => ⟨(hr p (hok p hpm).1).1, (hok p hpm).2⟩⟩
    · intro j hj
      have hji : j ≠ i := fun he => hj (he ▸ hiS)
      have hjS : j ∉ S := fun hm => hj (List.mem_cons_of_mem _ hm)
      simp [rs, hji, htailEmpty j hjS]
    · intro j hj k hk hjk p hjp hkp
      rcases List.mem_cons.mp hj with hj | hj
      · rcases List.mem_cons.mp hk with hk | hk
        · exact hjk (hj.trans hk.symm)
        · rw [hj, hri] at hjp
          rw [hjTail k hk] at hkp
          exact (hr p ((htail k hk).2.2 p hkp).1).2 hjp
      · rcases List.mem_cons.mp hk with hk | hk
        · rw [hk, hri] at hkp
          rw [hjTail j hj] at hjp
          exact (hr p ((htail j hj).2.2 p hjp).1).2 hkp
        · rw [hjTail j hj] at hjp
          rw [hjTail k hk] at hkp
          exact htailDis j hj k hk hjk p hjp hkp

/-- The assigned labels are counted exactly, even if zero labels are wanted. -/
theorem repair_demand_length (xs : List α) (exceptional : α → Bool)
    (rs : α → List β) (J : Nat)
    (hLen : ∀ i ∈ xs, (rs i).length = if exceptional i then J else 0) :
    (xs.flatMap rs).length = (xs.filter exceptional).length * J := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have hi := hLen i (by simp)
    have ht := ih (fun j hj => hLen j (List.mem_cons_of_mem _ hj))
    rw [List.flatMap_cons, List.length_append, hi, ht]
    cases h : exceptional i <;> simp [h, Nat.add_mul, Nat.add_comm]

theorem repair_flatten_labels_nodup (xs : List α) (rs : α → List β)
    (hX : xs.Nodup)
    (hLocal : ∀ i ∈ xs, (rs i).Nodup)
    (hSep : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ rs i, p ∉ rs j) :
    (xs.flatMap rs).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hnot, ht⟩ := List.nodup_cons.mp hX
    rw [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨hLocal i (by simp),
      ih ht (fun j hj => hLocal j (List.mem_cons_of_mem _ hj))
        (fun j hj k hk hjk => hSep j (List.mem_cons_of_mem _ hj)
          k (List.mem_cons_of_mem _ hk) hjk), ?_⟩
    intro p hp q hq he
    subst q
    obtain ⟨j, hj, hq⟩ := List.mem_flatMap.mp hq
    exact hSep i (by simp) j (List.mem_cons_of_mem _ hj)
      (fun he' => hnot (he'.symm ▸ hj)) p hp hq

/-- Application to R37: actual eligible repair primes from a fixed
pool, and no labels on nonexceptional rows. The input forbidden list need
only capture the old factors that occur among the eligible primes. -/
theorem repair_labels_from_pool (xs : List α) (a : α → Nat) (exceptional : α → Bool)
    (pool : List Nat) (forbidden : α → List Nat) (T X J F : Nat)
    (hX : xs.Nodup) (hp : pool.Nodup)
    (hPrime : ∀ p ∈ pool, IsPrime p ∧ T < p ∧ p ≤ X)
    (hF : ∀ i ∈ xs, exceptional i = true → (forbidden i).length ≤ F)
    (hForbidden : ∀ i ∈ xs, exceptional i = true →
      ∀ p ∈ pool, p ∣ a i → p ∈ forbidden i)
    (hSize : (xs.filter exceptional).length * J + F ≤ pool.length) :
    ∃ rs : α → List Nat,
      (∀ i ∈ xs, (rs i).Nodup ∧
        (rs i).length = (if exceptional i then J else 0) ∧
        ∀ p ∈ rs i, p ∈ pool ∧ IsPrime p ∧ T < p ∧ p ≤ X ∧ ¬ p ∣ a i) ∧
      (∀ i, i ∉ xs ∨ exceptional i = false → rs i = []) ∧
      (∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ rs i, p ∉ rs j) ∧
      (xs.flatMap rs).Nodup ∧ (xs.flatMap rs).length = (xs.filter exceptional).length * J := by
  let S := xs.filter exceptional
  obtain ⟨rs, hlocal, hempty, hdis⟩ :=
    greedy_repair_allocate S pool forbidden J F (List.filter_sublist.nodup hX)
      hp (fun i hi => hF i (List.mem_filter.mp hi).1 (List.mem_filter.mp hi).2) hSize
  have hOff : ∀ i, i ∉ xs ∨ exceptional i = false → rs i = [] := by
    intro i hi
    apply hempty i
    intro hS
    obtain ⟨hxi, hbi⟩ := List.mem_filter.mp hS
    rcases hi with ha | hb
    · exact ha hxi
    · simp [hb] at hbi
  have hRow : ∀ i ∈ xs, (rs i).Nodup ∧
        (rs i).length = (if exceptional i then J else 0) ∧
        ∀ p ∈ rs i, p ∈ pool ∧ IsPrime p ∧ T < p ∧ p ≤ X ∧ ¬ p ∣ a i := by
    intro i hi
    cases hb : exceptional i with
    | false => simp [hOff i (Or.inr hb)]
    | true =>
      have hSi : i ∈ S := List.mem_filter.mpr ⟨hi, hb⟩
      obtain ⟨hn, hl, hok⟩ := hlocal i hSi
      refine ⟨hn, by simpa [hb] using hl, ?_⟩
      intro p hrs
      obtain ⟨hpool, hnot⟩ := hok p hrs
      obtain ⟨hPr, hLt, hLe⟩ := hPrime p hpool
      exact ⟨hpool, hPr, hLt, hLe, fun hdiv => hnot (hForbidden i hi hb p hpool hdiv)⟩
  have hSep : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ rs i, p ∉ rs j := by
    intro i hi j hj hij p hp' hq'
    cases hbi : exceptional i
    · simp [hOff i (Or.inr hbi)] at hp'
    · cases hbj : exceptional j
      · simp [hOff j (Or.inr hbj)] at hq'
      · exact hdis i (List.mem_filter.mpr ⟨hi, hbi⟩)
          j (List.mem_filter.mpr ⟨hj, hbj⟩) hij p hp' hq'
  exact ⟨rs, hRow, hOff, hSep,
    repair_flatten_labels_nodup xs rs hX (fun i hi => (hRow i hi).1) hSep,
    repair_demand_length xs exceptional rs J (fun i hi => (hRow i hi).2.1)⟩

#print axioms repair_filter_complement_length
#print axioms repair_remove_forbidden_size
#print axioms greedy_repair_allocate
#print axioms repair_demand_length
#print axioms repair_flatten_labels_nodup
#print axioms repair_labels_from_pool

end GreavesFinite

#print axioms GreavesFinite.repair_filter_complement_length
