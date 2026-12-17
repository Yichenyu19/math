import GreavesFinite

/-!
The exceptional-row repair in R37, end.tex. A repair prime can already
occur on other old rows. Only assignment of new labels is disjoint.
No inference about the number of newly hit rows uses the cross-row
coprimality required for the different, final padding operation.
-/
namespace GreavesFinite

def repairAdds (a : α → Nat) (rs : α → List Nat) (d : Nat) (i : α) : Bool :=
  decide (d ∣ a i * natProduct (rs i)) && !decide (d ∣ a i)

theorem repairAdds_iff {a : α → Nat} {rs : α → List Nat} {d : Nat} {i : α} :
    repairAdds a rs d i = true ↔ d ∣ a i * natProduct (rs i) ∧ ¬ d ∣ a i := by
  simp [repairAdds]

theorem repair_count_split (xs : List α) (a : α → Nat) (rs : α → List Nat) (d : Nat) :
    divisorCount xs (fun i => a i * natProduct (rs i)) d =
      divisorCount xs a d + tally (repairAdds a rs d) xs := by
  unfold divisorCount repairAdds
  apply tally_split
  intro i _ hi
  exact decide_eq_true (Nat.dvd_trans (of_decide_eq_true hi) (Nat.dvd_mul_right _ _))

/-- If a division holds after appending the repair primes but did not hold
before, at least one of the attached primes divides the modulus. -/
theorem repair_hit_has_label {a d : Nat} {rs : List Nat}
    (hp : ∀ p ∈ rs, IsPrime p)
    (ha : d ∣ a * natProduct rs) (ho : ¬ d ∣ a) :
    ∃ p ∈ rs, p ∣ d := by
  classical
  by_cases h : ∃ p ∈ rs, p ∣ d
  · exact h
  suffices hc : Nat.Coprime d (natProduct rs) from
    False.elim (ho (Nat.Coprime.dvd_of_dvd_mul_right hc ha))
  have hc : Nat.Coprime d (natProduct rs) := by
    apply coprime_product
    intro p hm
    apply coprime_symm
    apply prime_coprime_of_not_dvd (hp p hm)
    intro hd
    exact h ⟨p, hm, hd⟩
  exact hc

/-- Explicit injection from new hits into repair primes dividing d.
The map is arbitrary on indices which are not newly hit. -/
theorem repair_hit_injective (xs : List α) (a : α → Nat) (rs : α → List Nat)
    (T d : Nat) (hp : ∀ i ∈ xs, ∀ p ∈ rs i, IsPrime p ∧ T < p)
    (hdis : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ rs i, p ∉ rs j) :
    ∃ f : α → Nat,
      (∀ i ∈ xs, repairAdds a rs d i = true →
        f i ∈ rs i ∧ IsPrime (f i) ∧ T < f i ∧ f i ∣ d) ∧
      (∀ i ∈ xs, ∀ j ∈ xs, repairAdds a rs d i = true →
        repairAdds a rs d j = true → f i = f j → i = j) := by
  classical
  have hHas : ∀ i, i ∈ xs ∧ repairAdds a rs d i = true → ∃ p ∈ rs i, p ∣ d := by
    intro i hi
    obtain ⟨hb, ho⟩ := repairAdds_iff.mp hi.2
    exact repair_hit_has_label (fun p hm => (hp i hi.1 p hm).1) hb ho
  let f : α → Nat := fun i =>
    if hi : i ∈ xs ∧ repairAdds a rs d i = true then Classical.choose (hHas i hi) else 0
  have hf : ∀ i ∈ xs, repairAdds a rs d i = true → f i ∈ rs i ∧ f i ∣ d := by
    intro i hi hnew
    dsimp [f]
    rw [dite_eq_left ⟨hi, hnew⟩]
    exact Classical.choose_spec (hHas i ⟨hi, hnew⟩)
  refine ⟨f, ?_, ?_⟩
  · intro i hi hnew
    obtain ⟨hmem, hdiv⟩ := hf i hi hnew
    exact ⟨hmem, (hp i hi (f i) hmem).1, (hp i hi (f i) hmem).2, hdiv⟩
  · intro i hi j hj hin hjn he
    by_cases hij : i = j
    · exact hij
    · have hmem := (hf j hj hjn).1
      rw [← he] at hmem
      exact False.elim (hdis i hi j hj hij (f i) (hf i hi hin).1 hmem)

/-- From the disjointness of newly assigned primes, pick one different
prime factor of d for each new hit. The length is exact. -/
theorem repair_hit_labels (xs : List α) (a : α → Nat) (rs : α → List Nat)
    (T d : Nat) (hn : xs.Nodup)
    (hp : ∀ i ∈ xs, ∀ p ∈ rs i, IsPrime p ∧ T < p)
    (hdis : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ rs i, p ∉ rs j) :
    ∃ ps : List Nat, ps.Nodup ∧ ps.length = tally (repairAdds a rs d) xs ∧
      ∀ p ∈ ps, IsPrime p ∧ T < p ∧ p ∣ d ∧ ∃ i ∈ xs, p ∈ rs i := by
  induction xs with
  | nil => exact ⟨[], by simp, rfl, by simp⟩
  | cons i xs ih =>
    obtain ⟨hhead, htail⟩ := List.nodup_cons.mp hn
    obtain ⟨ps, hps, hlen, hm⟩ := ih htail
      (fun j hj p hpj => hp j (List.mem_cons_of_mem _ hj) p hpj)
      (fun j hj k hk hjk p hpj =>
        hdis j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk) hjk p hpj)
    have hi : i ∈ i :: xs := by simp
    cases hh : repairAdds a rs d i with
    | false =>
      refine ⟨ps, hps, ?_, ?_⟩
      · simpa [tally, hh] using hlen
      · intro p hpm
        obtain ⟨hpp, hpt, hpd, j, hj, hpr⟩ := hm p hpm
        exact ⟨hpp, hpt, hpd, j, List.mem_cons_of_mem _ hj, hpr⟩
    | true =>
      obtain ⟨hb, ho⟩ := repairAdds_iff.mp hh
      obtain ⟨p, hpr, hpd⟩ :=
        repair_hit_has_label (fun p hp' => (hp i hi p hp').1) hb ho
      refine ⟨p :: ps, List.nodup_cons.mpr ⟨?_, hps⟩, ?_, ?_⟩
      · intro hpm
        obtain ⟨_, _, _, j, hj, hpj⟩ := hm p hpm
        exact hdis i hi j (List.mem_cons_of_mem _ hj)
          (fun hij => hhead (hij.symm ▸ hj)) p hpr hpj
      · simp [tally, hh, hlen, Nat.add_comm]
      · intro q hqm
        rcases List.mem_cons.mp hqm with heq | hqt
        · subst q
          exact ⟨(hp i hi p hpr).1, (hp i hi p hpr).2, hpd, i, hi, hpr⟩
        · obtain ⟨hqp, hqt', hqd, j, hj, hqr⟩ := hm q hqt
          exact ⟨hqp, hqt', hqd, j, List.mem_cons_of_mem _ hj, hqr⟩

/-- Distinct prime divisors can be multiplied, not merely counted separately. -/
theorem repair_distinct_product_dvd {d : Nat} {ps : List Nat}
    (hn : ps.Nodup) (hp : ∀ p ∈ ps, IsPrime p ∧ p ∣ d) :
    natProduct ps ∣ d := by
  induction ps with
  | nil => exact Nat.one_dvd d
  | cons p ps ih =>
    obtain ⟨hnp, hnt⟩ := List.nodup_cons.mp hn
    have hhead := hp p (by simp)
    have htail : ∀ q ∈ ps, IsPrime q ∧ q ∣ d := by
      intro q hq
      exact hp q (List.mem_cons_of_mem _ hq)
    have hpco : Nat.Coprime p (natProduct ps) :=
      prime_coprime_of_not_dvd hhead.1 fun h =>
        hnp ((prime_dvd_product_iff hhead.1 (fun q hq => (htail q hq).1)).mp h)
    obtain ⟨k, hk⟩ := hhead.2
    have hmul : natProduct ps ∣ p * k := hk ▸ ih hnt htail
    obtain ⟨ell, hell⟩ := Nat.Coprime.dvd_of_dvd_mul_left (coprime_symm hpco) hmul
    exact ⟨ell, by rw [hk, hell, natProduct, Nat.mul_assoc]⟩

theorem repair_product_pow_lower {ps : List Nat} {T : Nat}
    (hp : ∀ p ∈ ps, T < p) : (T + 1) ^ ps.length ≤ natProduct ps := by
  induction ps with
  | nil => exact Nat.le_refl 1
  | cons p ps ih =>
    have hhead : T + 1 ≤ p := hp p (by simp)
    have htail := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    simpa [natProduct, Nat.pow_succ, Nat.mul_comm] using Nat.mul_le_mul hhead htail

/-- For every fixed positive d, with k the number of newly hit rows,
    there are k different repair primes whose product divides d. -/
theorem repair_added_pow_le_modulus (xs : List α) (a : α → Nat) (rs : α → List Nat)
    (T d : Nat) (hd : 0 < d) (hn : xs.Nodup)
    (hp : ∀ i ∈ xs, ∀ p ∈ rs i, IsPrime p ∧ T < p)
    (hdis : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ rs i, p ∉ rs j) :
    (T+1) ^ tally (repairAdds a rs d) xs ≤ d := by
  obtain ⟨ps, hps, hlen, hm⟩ := repair_hit_labels xs a rs T d hn hp hdis
  rw [← hlen]
  exact Nat.le_trans
    (repair_product_pow_lower (fun p hpm => (hm p hpm).2.1))
    (Nat.le_of_dvd hd (repair_distinct_product_dvd hps
      (fun p hpm => ⟨(hm p hpm).1, (hm p hpm).2.2.1⟩)))

/-- This exact equality uses only the size of each repair prime. -/
theorem repair_count_through_threshold (xs : List α) (a : α → Nat) (rs : α → List Nat)
    (T d : Nat) (hd : 0 < d) (hdT : d ≤ T)
    (hp : ∀ i ∈ xs, ∀ p ∈ rs i, IsPrime p ∧ T < p) :
    divisorCount xs (fun i => a i * natProduct (rs i)) d = divisorCount xs a d :=
  fresh_padding_short_counts xs a (fun i => natProduct (rs i)) T d hd hdT
    (fun i hi => product_large_divisors T (rs i) (hp i hi))

theorem repair_short_gain_le_one (xs : List α) (a : α → Nat) (rs : α → List Nat)
    (T X d : Nat) (hd : 0 < d) (hdX : d ≤ X) (hXT : X ≤ T^2) (hn : xs.Nodup)
    (hp : ∀ i ∈ xs, ∀ p ∈ rs i, IsPrime p ∧ T < p)
    (hdis : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ rs i, p ∉ rs j) :
    tally (repairAdds a rs d) xs ≤ 1 := by
  by_cases h : tally (repairAdds a rs d) xs ≤ 1
  · exact h
  have hk : 2 ≤ tally (repairAdds a rs d) xs := by omega
  have hd' := repair_added_pow_le_modulus xs a rs T d hd hn hp hdis
  have hb : (T + 1)^2 ≤ (T + 1) ^ tally (repairAdds a rs d) xs :=
    Nat.pow_le_pow_right (by omega : 0 < T + 1) hk
  have hh : T^2 < (T + 1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  omega

/-- A uniform bound for every positive modulus. As soon as there is a
new hit, d divides a positive repaired row; then d ≤ T^K. -/
theorem repair_gain_le_exponent (xs : List α) (a : α → Nat) (rs : α → List Nat)
    (T K d : Nat) (hT : 0 < T) (hd : 0 < d) (hn : xs.Nodup)
    (hp : ∀ i ∈ xs, ∀ p ∈ rs i, IsPrime p ∧ T < p)
    (hdis : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ rs i, p ∉ rs j)
    (hsize : ∀ i ∈ xs, repairAdds a rs d i = true →
          0 < a i * natProduct (rs i) ∧ a i * natProduct (rs i) ≤ T^K) :
    tally (repairAdds a rs d) xs ≤ K := by
  classical
  by_cases hex : ∃ i ∈ xs, repairAdds a rs d i = true
  · obtain ⟨i, hi, hii⟩ := hex
    obtain ⟨hi0, hiK⟩ := hsize i hi hii
    have hdK : d ≤ T^K :=
      Nat.le_trans (Nat.le_of_dvd hi0 (repairAdds_iff.mp hii).1) hiK
    have hg := repair_added_pow_le_modulus xs a rs T d hd hn hp hdis
    by_cases h : tally (repairAdds a rs d) xs ≤ K
    · exact h
    have he : K + 1 ≤ tally (repairAdds a rs d) xs := by omega
    have hle : (T + 1) ^ (K + 1) ≤ (T + 1) ^ tally (repairAdds a rs d) xs :=
      Nat.pow_le_pow_right (by omega : 0 < T + 1) he
    have hh : T^K < (T+1)^(K+1) :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) K)
        (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self K))
    omega
  · have hzero : tally (repairAdds a rs d) xs = 0 := by
      apply tally_zero
      intro i hi
      cases h : repairAdds a rs d i with
      | false => rfl
      | true => exact False.elim (hex ⟨i, hi, h⟩)
    omega

/-- The pre-padding short-count premise is now derived from exact original
counts, and bounded old long counts pass to the repaired rows. -/
theorem repair_pre_padding_counts (xs : List α) (a : α → Nat) (rs : α → List Nat)
    (Y X T C K : Nat) (hT : 0 < T) (hXT : X ≤ T^2) (hn : xs.Nodup)
    (hp : ∀ i ∈ xs, ∀ p ∈ rs i, IsPrime p ∧ T < p)
    (hdis : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ rs i, p ∉ rs j)
    (hsize : ∀ i ∈ xs, rs i ≠ [] →
      0 < a i * natProduct (rs i) ∧ a i * natProduct (rs i) ≤ T^K)
    (hshort : ∀ d : Nat, 0 < d → d ≤ X →
      divisorCount xs a d = (Y + X) / d - Y / d)
    (hlong : ∀ d : Nat, X < d → divisorCount xs a d ≤ C) :
    (∀ d : Nat, 0 < d → d ≤ X →
      ∃ e : Nat, e ≤ 1 ∧ (d ≤ T → e = 0) ∧
        divisorCount xs (fun i => a i * natProduct (rs i)) d = (Y+X)/d - Y/d + e) ∧
    (∀ d : Nat, X < d →
      divisorCount xs (fun i => a i * natProduct (rs i)) d ≤ C + K) := by
  have hGainSize : ∀ d : Nat, ∀ i ∈ xs, repairAdds a rs d i = true →
    0 < a i * natProduct (rs i) ∧ a i * natProduct (rs i) ≤ T^K := by
    intro d i hi hHit
    apply hsize i hi
    intro hnil
    have he := repairAdds_iff.mp hHit
    rw [hnil, natProduct, Nat.mul_one] at he
    exact he.2 he.1
  constructor
  · intro d hd hdX
    let e := tally (repairAdds a rs d) xs
    have hsum := repair_count_split xs a rs d
    have he : e ≤ 1 := repair_short_gain_le_one xs a rs T X d hd hdX hXT hn hp hdis
    refine ⟨e, he, ?_, ?_⟩
    · intro hdT
      have hsame := repair_count_through_threshold xs a rs T d hd hdT hp
      change tally (repairAdds a rs d) xs = 0
      omega
    · change divisorCount xs (fun i => a i * natProduct (rs i)) d =
        (Y+X)/d - Y/d + tally (repairAdds a rs d) xs
      rw [hsum, hshort d hd hdX]
  · intro d hdX
    have hgain := repair_gain_le_exponent xs a rs T K d hT (by omega) hn hp hdis (hGainSize d)
    have hcount := hlong d hdX
    have hsum := repair_count_split xs a rs d
    omega

/-- Finite support cover. No bound on the number of divisors of a row
is postulated here: that separate estimate supplies the input
`hdivisors` only in the R37 instance. -/
theorem repair_support_cover (xs : List α) (a : α → Nat) (rs : α → List Nat)
    (S : List α) (D : Nat) (divs : α → List Nat)
    (hrows : ∀ i ∈ xs, rs i ≠ [] → i ∈ S)
    (hcover : ∀ i ∈ S, ∀ d : Nat, 0 < d →
      d ∣ a i * natProduct (rs i) → d ∈ divs i)
    (hdivisors : ∀ i ∈ S, (divs i).length ≤ D) :
    ∃ ms : List Nat, ms.length ≤ S.length * D ∧
      ∀ d : Nat, 0 < d →
        divisorCount xs a d < divisorCount xs (fun i => a i * natProduct (rs i)) d →
          d ∈ ms := by
  have hlen : (S.flatMap divs).length ≤ S.length * D := by
    clear hrows hcover
    induction S with
    | nil => simp
    | cons i S ih =>
      have hh := hdivisors i (by simp)
      have ht := ih (fun j hj => hdivisors j (List.mem_cons_of_mem _ hj))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
        Nat.one_mul]
      omega
  refine ⟨S.flatMap divs, hlen, ?_⟩
  intro d hd hlt
  have hsum := repair_count_split xs a rs d
  classical
  by_cases h : ∃ i ∈ xs, repairAdds a rs d i = true
  · obtain ⟨i, hi, hh⟩ := h
    have hb := repairAdds_iff.mp hh
    have hr : rs i ≠ [] := by
      intro hr
      rw [hr, natProduct, Nat.mul_one] at hb
      exact hb.2 hb.1
    have hmem := hrows i hi hr
    exact List.mem_flatMap.mpr ⟨i, hmem, hcover i hmem d hd hb.1⟩
  · have hzero : tally (repairAdds a rs d) xs = 0 := by
      apply tally_zero
      intro i hi
      cases he : repairAdds a rs d i with
      | false => rfl
      | true => exact False.elim (h ⟨i, hi, he⟩)
    omega

/-- A newly hit short modulus is a multiple of one of the repair labels.
The cofactor is uniformly bounded by the quotient of X by T+1. -/
theorem repair_short_changed_multiple (xs : List α) (a : α → Nat) (rs : α → List Nat)
    (T X d : Nat) (hd : 0 < d) (hdX : d ≤ X)
    (hp : ∀ i ∈ xs, ∀ p ∈ rs i, IsPrime p ∧ T < p)
    (hchange : divisorCount xs a d < divisorCount xs (fun i => a i * natProduct (rs i)) d) :
    ∃ p ∈ xs.flatMap rs, ∃ r : Nat, 0 < r ∧ r ≤ X / (T+1) ∧ d = p*r := by
  classical
  have hsplit := repair_count_split xs a rs d
  by_cases h : ∃ i ∈ xs, repairAdds a rs d i = true
  · obtain ⟨i, hi, hnew⟩ := h
    obtain ⟨hb, ho⟩ := repairAdds_iff.mp hnew
    obtain ⟨p, hpm, r, hr⟩ := repair_hit_has_label (fun p hm => (hp i hi p hm).1) hb ho
    have hr0 : 0 < r := by
      by_cases hrz : r = 0
      · simp [hrz] at hr
        omega
      · omega
    have hT1 : T+1 ≤ p := (hp i hi p hpm).2
    have hrX : r ≤ X / (T+1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < T+1)).mpr
      have hm := Nat.mul_le_mul_left r hT1
      rw [Nat.mul_comm r p, ← hr] at hm
      exact Nat.le_trans hm hdX
    exact ⟨p, List.mem_flatMap.mpr ⟨i, hi, hpm⟩, r, hr0, hrX, hr⟩
  · have hzero : tally (repairAdds a rs d) xs = 0 := by
      apply tally_zero
      intro i hi
      cases he : repairAdds a rs d i with
      | false => rfl
      | true => exact False.elim (h ⟨i, hi, he⟩)
    omega

/-- An explicit, duplicate-free list of exactly the changed short moduli.
No divisor-function estimate or disjointness of labels is needed for the
support-size upper bound itself. -/
theorem repair_short_support_bound (xs : List α) (a : α → Nat) (rs : α → List Nat)
    (T X : Nat)
    (hp : ∀ i ∈ xs, ∀ p ∈ rs i, IsPrime p ∧ T < p) :
    ∃ ms : List Nat, ms.Nodup ∧ ms.length ≤ (xs.flatMap rs).length * (X / (T+1)) ∧
      ∀ d : Nat, d ∈ ms ↔ 0 < d ∧ d ≤ X ∧
        divisorCount xs a d < divisorCount xs (fun i => a i * natProduct (rs i)) d := by
  let hit : Nat → Bool := fun d =>
    decide (0 < d ∧ divisorCount xs a d <
      divisorCount xs (fun i => a i * natProduct (rs i)) d)
  let ms := (List.range (X+1)).filter hit
  have hn : ms.Nodup := List.filter_sublist.nodup List.nodup_range
  have hm : ∀ d : Nat, d ∈ ms ↔ 0 < d ∧ d ≤ X ∧
      divisorCount xs a d < divisorCount xs (fun i => a i * natProduct (rs i)) d := by
    intro d
    simp only [ms, List.mem_filter, List.mem_range, hit, decide_eq_true_eq]
    omega
  let multiples : Nat → List Nat := fun p =>
    (List.range (X / (T+1))).map fun r => p * (r+1)
  let labels := xs.flatMap rs
  let cover := labels.flatMap multiples
  have hlen : cover.length = labels.length * (X / (T+1)) := by
    change (labels.flatMap multiples).length = _
    induction labels with
    | nil => simp
    | cons p ps ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp [multiples, Nat.add_mul, Nat.add_comm]
  have hsub : ms ⊆ cover := by
    intro d hd
    obtain ⟨hd0, hdX, hdchange⟩ := (hm d).mp hd
    obtain ⟨p, hpm, r, hr, hrX, heq⟩ :=
      repair_short_changed_multiple xs a rs T X d hd0 hdX hp hdchange
    apply List.mem_flatMap.mpr
    refine ⟨p, hpm, List.mem_map.mpr ⟨r-1, List.mem_range.mpr (by omega), ?_⟩⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r), ← heq]
  refine ⟨ms, hn, ?_, hm⟩
  rw [← hlen]
  exact hn.length_le_of_subset hsub

/-- Concrete regression: a long modulus can be newly hit on two rows.
The freshly assigned primes 5 and 7 are disjoint across the two rows,
are absent from their respective old rows, and exceed T = 3. For X = 7
we have X ≤ T², but the affected modulus 35 exceeds X. -/
theorem repair_not_global_add_one :
    let xs := [false, true]
    let a : Bool → Nat := fun i => if i then 5 else 7
    let rs : Bool → List Nat := fun i => if i then [7] else [5]
    divisorCount xs (fun i => a i * natProduct (rs i)) 35 = 2 ∧
      divisorCount xs a 35 = 0 := by
  decide

/-- The concrete cross-old-row example satisfies the local repair
conditions, including freshness in the recipient row. -/
theorem repair_cross_example_conditions :
    let xs := [false, true]
    let a : Bool → Nat := fun i => if i then 5 else 7
    let rs : Bool → List Nat := fun i => if i then [7] else [5]
    xs.Nodup ∧ (7 : Nat) ≤ 3^2 ∧
    (∀ i ∈ xs, ∀ p ∈ rs i, IsPrime p ∧ 3 < p ∧ p ≤ 7 ∧ ¬ p ∣ a i) ∧
    (∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ rs i, p ∉ rs j) := by
  have h5 : IsPrime 5 := by
    refine ⟨by decide, ?_⟩
    intro d hd
    have hl := Nat.le_of_dvd (by decide : 0 < 5) hd
    have he : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
    rcases he with e | e | e | e | e | e <;> subst d <;> revert hd <;> decide
  have h7 : IsPrime 7 := by
    refine ⟨by decide, ?_⟩
    intro d hd
    have hl := Nat.le_of_dvd (by decide : 0 < 7) hd
    have he : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 := by omega
    rcases he with e | e | e | e | e | e | e | e <;> subst d <;> revert hd <;> decide
  dsimp
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i _ p hpm
    cases i
    · have he : p = 5 := by simpa using hpm
      subst p
      exact ⟨h5, by decide, by decide, by decide⟩
    · have he : p = 7 := by simpa using hpm
      subst p
      exact ⟨h7, by decide, by decide, by decide⟩
  · intro i _ j _ hij p hpm
    cases i <;> cases j <;> simp_all

#print axioms repair_hit_has_label
#print axioms repair_hit_injective
#print axioms repair_hit_labels
#print axioms repair_distinct_product_dvd
#print axioms repair_added_pow_le_modulus
#print axioms repair_count_through_threshold
#print axioms repair_short_gain_le_one
#print axioms repair_gain_le_exponent
#print axioms repair_pre_padding_counts
#print axioms repair_support_cover
#print axioms repair_short_changed_multiple
#print axioms repair_short_support_bound
#print axioms repair_not_global_add_one
#print axioms repair_cross_example_conditions

end GreavesFinite
