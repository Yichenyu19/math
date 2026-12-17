import GreavesAssembly
import GreavesRepairReservoir
import GreavesReservoirBridge

namespace GreavesFinite

private theorem natProduct_le_rpow
    {X e : ℝ} (hX : 0 < X) (ps : List ℕ) (h : ∀ p ∈ ps, (p : ℝ) ≤ X ^ e) :
    (natProduct ps : ℝ) ≤ X ^ ((ps.length : ℝ) * e) := by
  have hp : (natProduct ps : ℝ) ≤ (X ^ e) ^ ps.length := by
    induction ps with
    | nil => simp [natProduct]
    | cons p ps ih =>
      simp only [List.length_cons, natProduct, Nat.cast_mul, pow_succ']
      exact mul_le_mul (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))
        (by positivity) (by positivity)
  rw [mul_comm (ps.length : ℝ) e, Real.rpow_mul hX.le, Real.rpow_natCast]
  exact hp

/-- The full deterministic tail, including existence and quantitative size
    control of the repair and terminal prime labels. The remaining hypotheses
    are precisely about the raw reconstructed table and the good/bad split. -/
theorem finiteR37_from_raw (R A J : ℕ) (κ δ K : ℝ)
    (hκ : 0 < κ) (hκsmall : κ < 1 / 10) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hK : 0 ≤ K)
    (hLargeR : A + J + 4 ≤ R)
    (hRepairMargin : (J : ℝ) * κ / 2 ≥ (A : ℝ) + 1 + 2 * δ) :
    ∃ X₀ : ℝ, ∀ X : ℕ, X₀ ≤ (X : ℝ) →
      ∀ (xs : List α) (a : α → ℕ) (bad : α → Bool) (s : α → ℝ) (Y C : ℕ),
      RawTable xs a Y X A C →
      (∀ i ∈ xs, bad i = false → 0 ≤ s i ∧ s i ≤ (A : ℝ) ∧
        (capRow X (a i) : ℝ) ≤ (X : ℝ) ^ s i ∧
        s i + 1 + 2 * δ ≤ distinctPrimeCount (capRow X (a i))) →
      ((xs.filter bad).length : ℝ) ≤ K * (X : ℝ) ^ (1 - 5 * κ) →
      ∃ ys : List ℕ, FiniteR37Data ys Y X ⌊(X : ℝ) ^ (1 - κ)⌋₊
        ⌊(X : ℝ) ^ ((R : ℝ) - δ)⌋₊ R (max 2 (C + 2 * (A + J) + 1))
        ((xs.filter bad).length * J) := by
  have hR : 2 ≤ R := by omega
  obtain ⟨T₁, hT₁⟩ := repair_pool_of_exceptional_bound κ K hκ (by linarith) hK J A
  obtain ⟨T₂, hT₂⟩ := terminalSupply_of_polynomial_height (α := α) R hR δ hδ hδ1
  refine ⟨max T₁ (max T₂ 1), ?_⟩
  intro X hXr xs a bad s Y C hRaw hGood hBad
  have hX₁ := (le_max_left T₁ _).trans hXr
  have htail := (le_max_right T₁ _).trans hXr
  have hX₂ := (le_max_left T₂ _).trans htail
  have hXR : (1 : ℝ) ≤ X := (le_max_right T₂ _).trans htail
  have hXP : (0 : ℝ) < X := by linarith
  have hX : 0 < X := by exact_mod_cast hXP
  let T := ⌊(X : ℝ) ^ (1 - κ)⌋₊
  let U := ⌊(X : ℝ) ^ ((R : ℝ) - δ)⌋₊
  obtain ⟨hXT, pool, hnd, hpoolLen, hpool⟩ := hT₁ X hX₁ (xs.filter bad).length hBad
  have hp : ∀ p ∈ pool, IsPrime p ∧ T < p ∧ p ≤ X := by
    intro p hp
    have h := hpool p hp
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  apply finiteR37_from_pools xs a bad pool Y X T U R A J C hX hXT hRaw hnd hp hpoolLen.le
  intro rs hRepair hLen hInPool
  let m (i : α) := repairedRow X (a i) (rs i)
  let S (i : α) : ℝ :=
    if bad i then (A : ℝ) + (J : ℝ) * (1 - κ / 2) else s i
  have hRow : ∀ i ∈ xs, 0 < m i ∧ (m i : ℝ) ≤ (X : ℝ) ^ S i ∧
      S i + 4 ≤ R ∧ S i + 1 + 2 * δ ≤ distinctPrimeCount (m i) := by
    intro i hi
    have ⟨hND, _, hLabels⟩ := hRepair.local_tags i hi
    have hPr : ∀ p ∈ rs i, IsPrime p ∧ ¬ p ∣ capRow X (a i) :=
      fun p hp => ⟨(hLabels p hp).1, (hLabels p hp).2.2.2⟩
    have hcapPos := capRow_pos (hRaw.positive i hi) (X := X)
    have hpos : 0 < m i :=
      Nat.mul_pos hcapPos (natProduct_pos_of_primes (fun p hp => (hPr p hp).1))
    have hsizeR : (A : ℝ) + (J : ℝ) + 4 ≤ R := by exact_mod_cast hLargeR
    refine ⟨hpos, ?_⟩
    cases hflag : bad i with
    | false =>
      have hlen0 : (rs i).length = 0 := by simpa [hflag] using hLen i hi
      have hnils := List.length_eq_zero_iff.mp hlen0
      have hmeq : m i = capRow X (a i) := by simp [m, repairedRow, hnils, natProduct]
      obtain ⟨_, hsle, hSize, hM⟩ := hGood i hi hflag
      simp only [S, hflag, Bool.false_eq_true, ite_false, hmeq]
      exact ⟨hSize, by linarith [show 0 ≤ (J : ℝ) by positivity], hM⟩
    | true =>
      have hlenJ : (rs i).length = J := by simpa [hflag] using hLen i hi
      have hcapSize : (capRow X (a i) : ℝ) ≤ (X : ℝ) ^ (A : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast (Nat.le_of_dvd (hRaw.positive i hi) (capRow_dvd X (a i))).trans
          (hRaw.size i hi)
      have hpSize : ∀ p ∈ rs i, (p : ℝ) ≤ (X : ℝ) ^ (1 - κ / 2) :=
        fun p hp => (hpool p (hInPool i hi hp)).2.2.2.2.2
      have hzSize := natProduct_le_rpow hXP (rs i) hpSize
      rw [hlenJ] at hzSize
      have hw : distinctPrimeCount (m i) = distinctPrimeCount (capRow X (a i)) + J := by
        change distinctPrimeCount (capRow X (a i) * natProduct (rs i)) = _
        rw [distinctPrimeCount_append hcapPos hND hPr, hlenJ]
      have hsNat : J ≤ distinctPrimeCount (m i) := by rw [hw]; omega
      have hsReal : (J : ℝ) ≤ distinctPrimeCount (m i) := by exact_mod_cast hsNat
      have hjPos : 0 ≤ (J : ℝ) := by positivity
      have hjκ : 0 ≤ (J : ℝ) * κ := mul_nonneg hjPos hκ.le
      simp only [S, hflag, ite_true]
      refine ⟨?_, ?_, ?_⟩
      · change (↑(capRow X (a i) * natProduct (rs i)) : ℝ) ≤ _
        rw [Nat.cast_mul, Real.rpow_add hXP]
        exact mul_le_mul hcapSize hzSize (by positivity) (by positivity)
      · linarith only [hsizeR, hjκ]
      · linarith only [hRepairMargin, hsReal]
  exact hT₂ X hX₂ xs m S hRaw.card hRow

#print axioms finiteR37_from_raw

/-- The integer-cutoff interval has exactly the intended real endpoints on
    integer rows; replacing the upper endpoint by its floor loses no rows. -/
theorem integer_floor_interval_iff {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (⌊u⌋₊ < 2 * n ∧ n ≤ ⌊u⌋₊) ↔
      (u / 2 < (n : ℝ) ∧ (n : ℝ) ≤ u) := by
  have h₁ : (↑⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
  have h₂ : u < (↑⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  constructor
  · rintro ⟨ha, hb⟩
    have ha' : (↑⌊u⌋₊ : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast ha
    have hb' : (n : ℝ) ≤ (↑⌊u⌋₊ : ℝ) := by exact_mod_cast hb
    exact ⟨by linarith, hb'.trans h₁⟩
  · rintro ⟨ha, hb⟩
    refine ⟨?_, Nat.le_floor hb⟩
    have ha' : (↑⌊u⌋₊ : ℝ) < 2 * (n : ℝ) := by linarith
    exact_mod_cast ha'

/-- A direct bound on the number of changed short moduli, using only the
    already-proved finite support bound and no divisor-function estimate. -/
theorem short_support_polynomial_card_bound {X E J N : ℕ} {κ K : ℝ}
    (hX : 0 < X) (hE : (E : ℝ) ≤ K * (X : ℝ) ^ (1 - 5 * κ))
    (hN : N ≤ E * J * (X / (⌊(X : ℝ) ^ (1 - κ)⌋₊ + 1))) :
    (N : ℝ) ≤ (K * J) * (X : ℝ) ^ (1 - 4 * κ) := by
  let T := ⌊(X : ℝ) ^ (1 - κ)⌋₊
  let q := X / (T + 1)
  have hXP : 0 < (X : ℝ) := by exact_mod_cast hX
  have hXSplit : (X : ℝ) ^ κ * (X : ℝ) ^ (1 - κ) = X := by
    rw [← Real.rpow_add hXP]
    have he : κ + (1 - κ) = 1 := by ring
    rw [he, Real.rpow_one]
  have hDiv : q * (T+1) ≤ X := Nat.div_mul_le_self ..
  have hDivR : (q : ℝ) * ((T : ℝ) + 1) ≤ X := by exact_mod_cast hDiv
  have hLT : (X : ℝ) ^ (1 - κ) ≤ (T : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hq : (q : ℝ) ≤ (X : ℝ) ^ κ := by
    have hmul : (q : ℝ) * (X : ℝ) ^ (1 - κ) ≤ (X : ℝ) ^ κ * (X : ℝ) ^ (1 - κ) := by
      rw [hXSplit]
      exact (mul_le_mul_of_nonneg_left hLT (by positivity)).trans hDivR
    exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hXP _)
  have hEJ : (E : ℝ) * J ≤ K * (X : ℝ) ^ (1 - 5 * κ) * J :=
    mul_le_mul_of_nonneg_right hE (by positivity)
  have hN' : (N : ℝ) ≤ (E : ℝ) * J * q := by exact_mod_cast hN
  calc
    _ ≤ ((E : ℝ) * J) * q := hN'
    _ ≤ (K * (X : ℝ) ^ (1 - 5 * κ) * J) * (X : ℝ) ^ κ := by
      apply mul_le_mul hEJ hq (by positivity)
      exact (show 0 ≤ (E : ℝ) * J by positivity).trans hEJ
    _ = _ := by
      calc
        _ = (K * J) * ((X : ℝ) ^ (1 - 5 * κ) * (X : ℝ) ^ κ) := by ring
        _ = _ := by rw [← Real.rpow_add hXP]; congr 2; ring

#print axioms integer_floor_interval_iff
#print axioms short_support_polynomial_card_bound

end GreavesFinite

#print axioms GreavesFinite.natProduct_le_rpow
