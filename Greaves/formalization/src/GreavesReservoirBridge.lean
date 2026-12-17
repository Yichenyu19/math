import GreavesSupplyData
import DyadicPrime

namespace GreavesFinite

open GreavesDyadic Filter

private theorem natProduct_eq_list_prod (ps : List ℕ) : natProduct ps = ps.prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [natProduct, ih]

private theorem natProduct_pos_of_primes (ps : List ℕ)
    (hs : ∀ p ∈ ps, Nat.Prime p) : 0 < natProduct ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    change 0 < p * natProduct ps
    exact Nat.mul_pos (hs p (by simp)).pos (ih (fun q hq => hs q (by simp [hq])))

private theorem custom_prime_of_nat_prime {p : ℕ} (hp : Nat.Prime p) : IsPrime p :=
  ⟨hp.one_lt, hp.eq_one_or_self_of_dvd⟩

/-- R37's terminal prime reservoirs are supplied uniformly for each fixed
    `R` and positive defect `δ`.  The first pool uses `(X^(1+η),2X^(1+η)]`
    instead of `(X log² X, 2 X log² X]`, with `η = δ / (8(R+1))`.
    No input assumes specific available primes or the terminal size inequalities. -/
theorem terminalSupply_of_polynomial_height
    (R : ℕ) (hR : 2 ≤ R) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ T : ℝ, ∀ X : ℕ, T ≤ (X : ℝ) →
      ∀ (xs : List α) (m : α → ℕ) (s : α → ℝ),
      xs.length = X →
      (∀ i ∈ xs, 0 < m i ∧ (m i : ℝ) ≤ (X : ℝ) ^ s i ∧
        s i + 4 ≤ R ∧ s i + 1 + 2 * δ ≤ distinctPrimeCount (m i)) →
      TerminalSupply xs m X ⌊(X : ℝ) ^ ((R : ℝ) - δ)⌋₊ R := by
  classical
  let η := GreavesDyadic.stageEta δ R
  have hη : 0 < η := by dsimp [η, GreavesDyadic.stageEta]; positivity
  let K : ℝ := (max 1 R : ℕ)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨Tpool, hPool⟩ := polynomial_scale_prime_list
    (a := 1) (b := 1 + η) (C := K) (by norm_num) (by linarith) hK
  obtain ⟨Tlast, hLast⟩ := polynomial_scale_prime_list
    (a := 1) (b := 1 + δ / 2) (C := K + 1) (by norm_num) (by linarith) (by positivity)
  obtain ⟨Tη, hTη⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hη).eventually (eventually_ge_atTop (2 : ℝ)))
  obtain ⟨Tδ, hTδ⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < δ / 4 by positivity)).eventually
      (eventually_ge_atTop (4 : ℝ)))
  refine ⟨max Tpool (max Tlast (max Tη (max Tδ 2))), ?_⟩
  intro X hX xs m s hLen hRows
  have hxPool := (le_max_left Tpool _).trans hX
  have htail := (le_max_right Tpool _).trans hX
  have hxLast := (le_max_left Tlast _).trans htail
  have htail' := (le_max_right Tlast _).trans htail
  have hxη := (le_max_left Tη _).trans htail'
  have htail'' := (le_max_right Tη _).trans htail'
  have hxδ := (le_max_left Tδ _).trans htail''
  have hx2 : (2 : ℝ) ≤ X := (le_max_right Tδ _).trans htail''
  have hx1 : (1 : ℝ) ≤ X := by linarith
  have hTwo : 2 ≤ (X : ℝ) ^ η := hTη _ hxη
  have hFour : 4 ≤ (X : ℝ) ^ (δ / 4) := hTδ _ hxδ
  have hxK : (↑(xs.length * max 1 R) : ℝ) ≤ K * (X : ℝ) ^ (1 : ℝ) := by
    simp [K, hLen, mul_comm]
  let u := (X : ℝ) ^ ((R : ℝ) - δ)
  let U := ⌊u⌋₊
  have hFloor : u / 2 ≤ (U : ℝ) := by
    have hrδ : (1 : ℝ) ≤ (R : ℝ) - δ := by
      have hr' : (2 : ℝ) ≤ R := by exact_mod_cast hR
      linarith
    have hU2 : 2 ≤ u := hx2.trans (by
      simpa [u] using Real.rpow_le_rpow_of_exponent_le hx1 hrδ)
    have hh := Nat.lt_floor_add_one u
    change u < (U : ℝ) + 1 at hh
    linarith
  obtain ⟨pool0, hnd0, hle0, hp0⟩ :=
    hPool X hxPool ((X : ℝ) ^ (1 + η)) le_rfl (xs.length * max 1 R) hxK
  let pool := pool0.take (xs.length * max 1 R)
  have hsub0 := List.take_sublist (xs.length * max 1 R) pool0
  have hPoolLen : pool.length = xs.length * max 1 R :=
    List.length_take.trans (min_eq_left hle0)
  have hPoolMem : ∀ p ∈ pool, p.Prime ∧ (X : ℝ) ^ (1 + η) < (p : ℝ) ∧
      (p : ℝ) ≤ 2 * ((X : ℝ) ^ (1 + η)) :=
    fun p hp => hp0 p (hsub0.subset hp)
  have hxPow : (X : ℝ) ≤ (X : ℝ) ^ (1 + η) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (1 : ℝ) ≤ 1 + η by linarith)
  have hxPowLast : (X : ℝ) ≤ (X : ℝ) ^ (1 + δ / 2) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (1 : ℝ) ≤ 1 + δ / 2 by linarith)
  have hkmul : (↑(pool.length + xs.length) : ℝ) ≤ (K + 1) * (X : ℝ) ^ (1 : ℝ) := by
    rw [hPoolLen, hLen]
    simp only [Nat.cast_add, Nat.cast_mul, Real.rpow_one]
    dsimp [K]
    apply le_of_eq
    ring
  let Good (i : α) (ps : List ℕ) (cand : List ℕ) : Prop :=
    cand.Nodup ∧ pool.length + xs.length ≤ cand.length ∧
      ∀ p ∈ cand, IsPrime p ∧ X < p ∧ U < 2 * ((m i * natProduct ps) * p) ∧
        ((m i * natProduct ps) * p) ≤ U
  let cand (i : α) (pre : List ℕ) : List ℕ :=
    if h : ∃ cs, Good i pre cs then Classical.choose h else []
  refine ⟨pool, cand, List.Nodup.sublist hsub0 hnd0, ?_, hPoolLen.ge, ?_⟩
  · intro p hp
    have ⟨hprime, hgt, _⟩ := hPoolMem p hp
    exact ⟨custom_prime_of_nat_prime hprime, by exact_mod_cast hxPow.trans_lt hgt⟩
  · intro i hi pre _ hLenPre hsub
    have ⟨hmPos, hmBound, hs, hH⟩ := hRows i hi
    have hprePrime : ∀ p ∈ pre, Nat.Prime p := fun p hp => (hPoolMem p (hsub hp)).1
    have hpreBound : ∀ p ∈ pre, (p : ℝ) ≤ 2 * (X : ℝ) ^ (1 + η) :=
      fun p hp => (hPoolMem p (hsub hp)).2.2
    have hJ : pre.length = max 1 (R - distinctPrimeCount (m i)) := by
      rw [hLenPre]
      unfold paddingPrefixLength
      omega
    have hZPos : 0 < natProduct pre := natProduct_pos_of_primes pre hprePrime
    have hZBound := polynomial_prefix_product_bound hx1 hTwo pre hpreBound
    rw [← natProduct_eq_list_prod pre, hJ] at hZBound
    have hmR : 0 < (m i : ℝ) := by exact_mod_cast hmPos
    have hZR : 0 < (natProduct pre : ℝ) := by exact_mod_cast hZPos
    let M : ℝ := (m i : ℝ) * (natProduct pre : ℝ)
    have hMPos : 0 < M := mul_pos hmR hZR
    let y : ℝ := (U : ℝ) / (2 * M)
    have hy : (X : ℝ) ^ (1 + δ / 2) ≤ y :=
      final_endpoint_ge_of_polynomial_prefix hδ.le hδ1 hx1 hFour (by omega)
        hmR hZR hmBound hs hH hZBound hFloor
    obtain ⟨qs, hqn, hqLen, hqs⟩ :=
      hLast X hxLast y hy (pool.length + xs.length) hkmul
    have hgood : Good i pre qs := by
      refine ⟨hqn, hqLen, ?_⟩
      intro p hp
      have ⟨hqPrime, hqLower, hqUpper⟩ := hqs p hp
      have hqX : X < p := by exact_mod_cast hxPowLast.trans_lt (hy.trans_lt hqLower)
      have hqLow' : (U : ℝ) < (p : ℝ) * (2 * M) := (div_lt_iff₀ (by positivity)).1 hqLower
      have hqUpper' : (p : ℝ) * M ≤ (U : ℝ) := by
        have hh : 2 * y = (U : ℝ) / M := by dsimp [y]; field_simp
        exact (le_div_iff₀ hMPos).1 (hh ▸ hqUpper)
      have hqLowNat : U < 2 * ((m i * natProduct pre) * p) := by
        have hpEq : (p : ℝ) * (2 * M) = 2 * (((m i : ℝ) * natProduct pre) * p) := by
          dsimp [M]
          ring
        rw [hpEq] at hqLow'
        exact_mod_cast hqLow'
      have hqHighNat : ((m i * natProduct pre) * p) ≤ U := by
        have hpEq : (p : ℝ) * M = ((m i : ℝ) * natProduct pre) * p := by
          dsimp [M]
          ring
        rw [hpEq] at hqUpper'
        exact_mod_cast hqUpper'
      exact ⟨custom_prime_of_nat_prime hqPrime, hqX, hqLowNat, hqHighNat⟩
    have hExists : ∃ us, Good i pre us := ⟨qs, hgood⟩
    simpa only [cand, dite_eq_left hExists] using Classical.choose_spec hExists

#print axioms terminalSupply_of_polynomial_height

end GreavesFinite

#print axioms GreavesFinite.natProduct_eq_list_prod
#print axioms GreavesFinite.natProduct_pos_of_primes
#print axioms GreavesFinite.custom_prime_of_nat_prime
