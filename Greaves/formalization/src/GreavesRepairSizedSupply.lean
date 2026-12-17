import GreavesRepair
import GreavesRepairSupply

/-! Remove the arbitrary forbidden-list data in the greedy repair
and derive the repaired size bound used by the long-modulus count. -/
namespace GreavesFinite

/-- Only B distinct primes strictly larger than T can divide a positive
old row bounded by T^B. Filter the actual candidate pool by divisibility. -/
theorem repair_pool_old_factors_bound (row T B : Nat) (pool : List Nat)
    (hT : 0 < T) (hRow : 0 < row) (hBound : row ≤ T^B)
    (hPool : pool.Nodup) (hPrime : ∀ p ∈ pool, IsPrime p ∧ T < p) :
    (pool.filter (fun p => decide (p ∣ row))).length ≤ B := by
  let bad := pool.filter (fun p => decide (p ∣ row))
  change bad.length ≤ B
  have hFacts : ∀ p ∈ bad, IsPrime p ∧ T < p ∧ p ∣ row := by
    intro p hp
    obtain ⟨hmem, hdiv⟩ := List.mem_filter.mp hp
    obtain ⟨hprime, hgt⟩ := hPrime p hmem
    exact ⟨hprime, hgt, of_decide_eq_true hdiv⟩
  have hd := repair_distinct_product_dvd (List.filter_sublist.nodup hPool)
    (fun p hp => ⟨(hFacts p hp).1, (hFacts p hp).2.2⟩)
  have hprod := Nat.le_of_dvd hRow hd
  have hlower := repair_product_pow_lower (fun p hp => (hFacts p hp).2.1)
  have hpow : (T+1)^bad.length ≤ T^B := Nat.le_trans hlower (Nat.le_trans hprod hBound)
  by_cases h : bad.length ≤ B
  · exact h
  · have hExp : B < bad.length := by omega
    have hu : T^B ≤ (T+1)^B := Nat.pow_le_pow_left (by omega) B
    have hv := Nat.pow_lt_pow_right (by omega : 1 < T+1) hExp
    omega

theorem repair_product_pow_upper {ps : List Nat} {N : Nat}
    (hp : ∀ p ∈ ps, p ≤ N) : natProduct ps ≤ N ^ ps.length := by
  induction ps with
  | nil => exact Nat.le_refl 1
  | cons p ps ih =>
    have hmul := Nat.mul_le_mul (hp p (by simp))
      (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
    simpa [natProduct, Nat.pow_succ, Nat.mul_comm] using hmul

/-- Sole inputs beyond a duplicate-free candidate pool are its arithmetic
properties and the old-row bound. The updated row stays positive and
bounded by T^(B+L*J) on every row that receives labels. -/
theorem repair_labels_from_sized_pool (xs : List α) (a : α → Nat) (exceptional : α → Bool)
    (pool : List Nat) (T X J B L : Nat)
    (hT : 0 < T) (hX : xs.Nodup) (hp : pool.Nodup)
    (hPrime : ∀ p ∈ pool, IsPrime p ∧ T < p ∧ p ≤ X ∧ p ≤ T^L)
    (hOld : ∀ i ∈ xs, exceptional i = true → 0 < a i ∧ a i ≤ T^B)
    (hSize : (xs.filter exceptional).length * J + B ≤ pool.length) :
    ∃ rs : α → List Nat,
      (∀ i ∈ xs, (rs i).Nodup ∧
        (rs i).length = (if exceptional i then J else 0) ∧
        ∀ p ∈ rs i, p ∈ pool ∧ IsPrime p ∧ T < p ∧ p ≤ X ∧ ¬ p ∣ a i) ∧
      (∀ i, i ∉ xs ∨ exceptional i = false → rs i = []) ∧
      (∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ rs i, p ∉ rs j) ∧
      (xs.flatMap rs).Nodup ∧ (xs.flatMap rs).length = (xs.filter exceptional).length * J ∧
      (∀ i ∈ xs, rs i ≠ [] → 0 < a i * natProduct (rs i) ∧
        a i * natProduct (rs i) ≤ T^(B+L*J)) := by
  let forbidden := fun i => pool.filter (fun p => decide (p ∣ a i))
  have hF : ∀ i ∈ xs, exceptional i = true → (forbidden i).length ≤ B := by
    intro i hi he
    obtain ⟨hpos, hlim⟩ := hOld i hi he
    exact repair_pool_old_factors_bound (a i) T B pool hT hpos hlim hp
      (fun p hm => ⟨(hPrime p hm).1, (hPrime p hm).2.1⟩)
  obtain ⟨rs, hRow, hOff, hSep, hn, hLen⟩ :=
    repair_labels_from_pool xs a exceptional pool forbidden T X J B hX hp
      (fun p hm => ⟨(hPrime p hm).1, (hPrime p hm).2.1, (hPrime p hm).2.2.1⟩) hF
      (fun i _ _ p hm hd => List.mem_filter.mpr ⟨hm, decide_eq_true hd⟩) hSize
  refine ⟨rs, hRow, hOff, hSep, hn, hLen, ?_⟩
  intro i hi hne
  have he : exceptional i = true := by
    cases h : exceptional i with
    | false => exact False.elim (hne (hOff i (Or.inr h)))
    | true => rfl
  obtain ⟨ha, hlim⟩ := hOld i hi he
  have hLabel : ∀ p ∈ rs i, IsPrime p ∧ p ≤ T^L := by
    intro p hm
    have hf := (hRow i hi).2.2 p hm
    exact ⟨hf.2.1, (hPrime p hf.1).2.2.2⟩
  have hp1 := product_gt_one hne (fun p hm => (hLabel p hm).1.1)
  have hnexp : (rs i).length = J := by simpa [he] using (hRow i hi).2.1
  have hmax := repair_product_pow_upper (fun p hm => (hLabel p hm).2)
  rw [hnexp, ← Nat.pow_mul] at hmax
  have hmul := Nat.mul_le_mul hlim hmax
  rw [← Nat.pow_add] at hmul
  exact ⟨Nat.mul_pos ha (by omega), hmul⟩

/-- The R37 integer threshold form. A polynomial old-row bound X^A
gives at most 2*A exclusions under X ≤ T^2. -/
theorem repair_labels_from_polynomial_pool (xs : List α) (a : α → Nat)
    (exceptional : α → Bool) (pool : List Nat) (T X J A : Nat)
    (hXp : 0 < X) (hXT : X ≤ T^2) (hX : xs.Nodup) (hp : pool.Nodup)
    (hPrime : ∀ p ∈ pool, IsPrime p ∧ T < p ∧ p ≤ X)
    (hOld : ∀ i ∈ xs, exceptional i = true → 0 < a i ∧ a i ≤ X^A)
    (hSize : (xs.filter exceptional).length * J + 2*A ≤ pool.length) :
    ∃ rs : α → List Nat,
      (∀ i ∈ xs, (rs i).Nodup ∧
        (rs i).length = (if exceptional i then J else 0) ∧
        ∀ p ∈ rs i, p ∈ pool ∧ IsPrime p ∧ T < p ∧ p ≤ X ∧ ¬ p ∣ a i) ∧
      (∀ i, i ∉ xs ∨ exceptional i = false → rs i = []) ∧
      (∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ rs i, p ∉ rs j) ∧
      (xs.flatMap rs).Nodup ∧ (xs.flatMap rs).length = (xs.filter exceptional).length * J ∧
      (∀ i ∈ xs, rs i ≠ [] → 0 < a i * natProduct (rs i) ∧
        a i * natProduct (rs i) ≤ T^(2*(A+J))) := by
  have hT : 0 < T := by
    by_cases hz : T = 0
    · subst T
      have hzero : X ≤ 0 := by simpa using hXT
      omega
    · omega
  have hP : ∀ p ∈ pool, IsPrime p ∧ T < p ∧ p ≤ X ∧ p ≤ T^2 := by
    intro p hm
    obtain ⟨hprime, hlt, hle⟩ := hPrime p hm
    exact ⟨hprime, hlt, hle, Nat.le_trans hle hXT⟩
  have hA : ∀ i ∈ xs, exceptional i = true → 0 < a i ∧ a i ≤ T^(2*A) := by
    intro i hi he
    obtain ⟨hpos, hlim⟩ := hOld i hi he
    refine ⟨hpos, ?_⟩
    rw [Nat.pow_mul]
    exact Nat.le_trans hlim (Nat.pow_le_pow_left hXT A)
  simpa only [Nat.mul_add] using
    repair_labels_from_sized_pool xs a exceptional pool T X J (2*A) 2 hT hX hp hP hA hSize

#print axioms repair_pool_old_factors_bound
#print axioms repair_product_pow_upper
#print axioms repair_labels_from_sized_pool
#print axioms repair_labels_from_polynomial_pool

end GreavesFinite
