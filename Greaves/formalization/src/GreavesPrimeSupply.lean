import GreavesFinite

namespace GreavesFinite

/-- One candidate is available whenever the pool consists of more distinct
    entries than the forbidden list contains, even if that list repeats. -/
theorem exists_candidate_not_forbidden {candidates forbidden : List β}
    (hnd : candidates.Nodup) (hlen : forbidden.length < candidates.length) :
    ∃ q ∈ candidates, q ∉ forbidden := by
  classical
  by_cases h : ∃ q ∈ candidates, q ∉ forbidden
  · exact h
  · exfalso
    have hsub : candidates ⊆ forbidden := by
      intro q hq
      by_cases hqf : q ∈ forbidden
      · exact hqf
      · exact False.elim (h ⟨q, hq, hqf⟩)
    have hle := hnd.length_le_of_subset hsub
    omega

/-- Greedy assignment of one distinct label per request.  Candidate lists may
    differ arbitrarily; the supply lower bound pays for all previous choices. -/
theorem assign_last_labels [Inhabited β] (xs : List α) (forbidden : List β)
    (candidates : α → List β) (hn : xs.Nodup)
    (hs : ∀ i ∈ xs, (candidates i).Nodup ∧
      forbidden.length + xs.length ≤ (candidates i).length) :
    ∃ q : α → β, (∀ i ∈ xs, q i ∈ candidates i ∧ q i ∉ forbidden) ∧
      (∀ i ∈ xs, ∀ j ∈ xs, q i = q j → i = j) := by
  classical
  induction xs generalizing forbidden with
  | nil => exact ⟨fun _ => default, by simp, by simp⟩
  | cons i xs ih =>
    have hhead := hs i (by simp)
    have hlen : forbidden.length < (candidates i).length := by
      simp only [List.length_cons] at hhead
      omega
    obtain ⟨q, hq, hqBad⟩ := exists_candidate_not_forbidden hhead.1 hlen
    have hsTail : ∀ j ∈ xs, (candidates j).Nodup ∧
        (q :: forbidden).length + xs.length ≤ (candidates j).length := by
      intro j hj
      have hh := hs j (by simp [hj])
      simp only [List.length_cons] at hh ⊢
      exact ⟨hh.1, by omega⟩
    obtain ⟨tail, ht, hinj⟩ := ih (q :: forbidden) (List.nodup_cons.mp hn).2 hsTail
    let f : α → β := fun j => if j = i then q else tail j
    have hi : f i = q := by simp [f]
    have hTail : ∀ j ∈ xs, f j = tail j := by
      intro j hj
      have hji : j ≠ i := fun h => (List.nodup_cons.mp hn).1 (h ▸ hj)
      simp [f, hji]
    refine ⟨f, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · simpa [hi] using And.intro hq hqBad
      · rw [hTail j hj]
        refine ⟨(ht j hj).1, ?_⟩
        exact fun hh => (ht j hj).2 (by simp [hh])
    · intro j hj k hk hEq
      rcases List.mem_cons.mp hj with hj | hj
      · rcases List.mem_cons.mp hk with hk | hk
        · exact hj.trans hk.symm
        · rw [hj, hi, hTail k hk] at hEq
          exact False.elim ((ht k hk).2 (by simp [hEq]))
      · rcases List.mem_cons.mp hk with hk | hk
        · rw [hk, hi, hTail j hj] at hEq
          exact False.elim ((ht j hj).2 (by simp [hEq]))
        · exact hinj j hj k hk (by simpa only [hTail j hj, hTail k hk] using hEq)

/-- Total number of common-pool labels requested by the rows. -/
def labelDemand (need : α → Nat) : List α → Nat
  | [] => 0
  | i :: xs => need i + labelDemand need xs

/-- Allocate disjoint chunks of any duplicate-free pool. -/
theorem allocate_label_prefixes (xs : List α) (pool : List β) (need : α → Nat)
    (hn : xs.Nodup) (hp : pool.Nodup) (hlen : labelDemand need xs ≤ pool.length) :
    ∃ pf : α → List β,
      (∀ i ∈ xs, (pf i).Nodup ∧ (pf i).length = need i ∧ pf i ⊆ pool) ∧
      (∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ pf i, p ∉ pf j) := by
  classical
  induction xs generalizing pool with
  | nil => exact ⟨fun _ => [], by simp, by simp⟩
  | cons i xs ih =>
    let head := pool.take (need i)
    let rest := pool.drop (need i)
    have hh := List.take_sublist (need i) pool
    have hr := List.drop_sublist (need i) pool
    have hne : need i ≤ pool.length := by
      simp only [labelDemand] at hlen
      omega
    have hhLen : head.length = need i := by
      simp [head, Nat.min_eq_left hne]
    have hrLen : labelDemand need xs ≤ rest.length := by
      simp only [labelDemand] at hlen
      simp only [rest, List.length_drop]
      omega
    have hSplit : head ++ rest = pool := List.take_append_drop .. 
    have hDis : ∀ p ∈ head, p ∉ rest := by
      have hh : (head ++ rest).Nodup := hSplit ▸ hp
      have hne := (List.nodup_append.mp hh).2.2
      intro p hph hpr
      exact hne p hph p hpr rfl
    obtain ⟨tail, ht, htdis⟩ := ih rest (List.nodup_cons.mp hn).2
      (List.Nodup.sublist hr hp) hrLen
    let f : α → List β := fun j => if j = i then head else tail j
    have hi : f i = head := by simp [f]
    have hTail : ∀ j ∈ xs, f j = tail j := by
      intro j hj
      have hji : j ≠ i := fun h => (List.nodup_cons.mp hn).1 (h ▸ hj)
      simp [f, hji]
    refine ⟨f, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [hi]
        exact ⟨List.Nodup.sublist hh hp, hhLen, hh.subset⟩
      · rw [hTail j hj]
        refine ⟨(ht j hj).1, (ht j hj).2.1, ?_⟩
        intro q hq
        exact hr.subset ((ht j hj).2.2 hq)
    · intro j hj k hk hjk p hpj hpk
      rcases List.mem_cons.mp hj with hj | hj
      · rcases List.mem_cons.mp hk with hk | hk
        · exact hjk (hj.trans hk.symm)
        · rw [hj, hi] at hpj
          exact hDis p hpj ((ht k hk).2.2 (hTail k hk ▸ hpk))
      · rcases List.mem_cons.mp hk with hk | hk
        · rw [hk, hi] at hpk
          exact hDis p hpk ((ht j hj).2.2 (hTail j hj ▸ hpj))
        · exact htdis j hj k hk hjk p (hTail j hj ▸ hpj) (hTail k hk ▸ hpk)

/-- Number of common-pool primes allocated before the final row-specific prime. -/
def paddingPrefixLength (R w : Nat) : Nat := max 2 (R + 1 - w) - 1

/-- Construct all three R03 label hypotheses from finite supply data alone.
    The row-specific interval lists are allowed to depend on the chosen prefix;
    the inequality is the exact integer version of membership in (U/(2mZ), U/(mZ)]. -/
theorem padding_labels_from_supply (xs : List α) (a : α → Nat)
    (old : α → List Nat) (X R U : Nat)
    (pool : List Nat) (cand : α → List Nat → List Nat) (hn : xs.Nodup)
    (hp : pool.Nodup)
    (hpc : ∀ p ∈ pool, IsPrime p ∧ X < p)
    (hDemand : labelDemand (fun i => paddingPrefixLength R (old i).length) xs ≤ pool.length)
    (hCand : ∀ i ∈ xs, ∀ pre : List Nat,
      pre.Nodup → pre.length = paddingPrefixLength R (old i).length → pre ⊆ pool →
      (cand i pre).Nodup ∧
        pool.length + xs.length ≤ (cand i pre).length ∧
        ∀ p ∈ cand i pre, IsPrime p ∧ X < p ∧
          U < 2 * ((a i * natProduct pre) * p) ∧ ((a i * natProduct pre) * p) ≤ U) :
    ∃ fresh : α → List Nat,
      (∀ i ∈ xs, (fresh i).Nodup ∧
        (fresh i).length = max 2 (R + 1 - (old i).length) ∧
        ∀ p ∈ fresh i, IsPrime p ∧ X < p) ∧
      (∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ fresh i, p ∉ fresh j) ∧
      (∀ i ∈ xs, U < 2 * (a i * natProduct (fresh i)) ∧
        a i * natProduct (fresh i) ≤ U) := by
  obtain ⟨pf, hpf, hsep⟩ := allocate_label_prefixes xs pool
    (fun i => paddingPrefixLength R (old i).length) hn hp hDemand
  have hc : ∀ i ∈ xs, (cand i (pf i)).Nodup ∧
      pool.length + xs.length ≤ (cand i (pf i)).length ∧
      ∀ p ∈ cand i (pf i), IsPrime p ∧ X < p ∧
        U < 2 * ((a i * natProduct (pf i)) * p) ∧ ((a i * natProduct (pf i)) * p) ≤ U := by
    intro i hi
    exact hCand i hi (pf i) (hpf i hi).1 (hpf i hi).2.1 (hpf i hi).2.2
  obtain ⟨q, hq, hqInj⟩ := assign_last_labels xs pool (fun i => cand i (pf i)) hn
    (fun i hi => ⟨(hc i hi).1, (hc i hi).2.1⟩)
  refine ⟨fun i => q i :: pf i, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨List.nodup_cons.mpr ⟨?_, (hpf i hi).1⟩, ?_, ?_⟩
    · exact fun hh => (hq i hi).2 ((hpf i hi).2.2 hh)
    · rw [List.length_cons, (hpf i hi).2.1]
      unfold paddingPrefixLength
      have h2 := Nat.le_max_left 2 (R + 1 - (old i).length)
      omega
    · intro p hm
      rcases List.mem_cons.mp hm with he | hp'
      · rw [he]
        exact ⟨((hc i hi).2.2 (q i) (hq i hi).1).1,
          ((hc i hi).2.2 (q i) (hq i hi).1).2.1⟩
      · exact hpc p ((hpf i hi).2.2 hp')
  · intro i hi j hj hij p hip hjp
    rcases List.mem_cons.mp hip with he | hp'
    · rcases List.mem_cons.mp hjp with he' | hp''
      · exact hij (hqInj i hi j hj (he.symm.trans he'))
      · exact (hq i hi).2 ((hpf j hj).2.2 (he ▸ hp''))
    · rcases List.mem_cons.mp hjp with he | hp''
      · exact (hq j hj).2 ((hpf i hi).2.2 (he ▸ hp'))
      · exact hsep i hi j hj hij p hp' hp''
  · intro i hi
    have ht := ((hc i hi).2.2 (q i) (hq i hi).1).2.2
    have hm : a i * natProduct (q i :: pf i) = (a i * natProduct (pf i)) * q i := by
      simp [natProduct, Nat.mul_comm, Nat.mul_left_comm]
    rw [hm]
    exact ht

/-- The common pool needs only linearly many primes at fixed R. -/
theorem paddingLabelDemand_le (xs : List α) (old : α → List Nat) (R : Nat) :
    labelDemand (fun i => paddingPrefixLength R (old i).length) xs ≤
      xs.length * max 1 R := by
  induction xs with
  | nil => simp [labelDemand]
  | cons i xs ih =>
    have hlocal : paddingPrefixLength R (old i).length ≤ max 1 R := by
      unfold paddingPrefixLength
      omega
    simp only [labelDemand, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

#print axioms paddingLabelDemand_le
#print axioms exists_candidate_not_forbidden
#print axioms assign_last_labels
#print axioms allocate_label_prefixes
#print axioms padding_labels_from_supply

end GreavesFinite
