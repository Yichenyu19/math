import GreavesBracketSupport
import GreavesPrimeBandConvergence
import GreavesMertensProduct

/-! The moving dyadic bands used by R37 e:bracket. -/
noncomputable section
namespace GreavesBracket
open Finset GreavesFinite Real
open scoped BigOperators Nat.Prime

def dExponent (t : ℝ) (j : ℕ) : ℝ := t/(2 : ℝ)^j

def dEndpoint (X t : ℝ) (j : ℕ) : ℝ := X^(dExponent t j)

def dBands (X t : ℝ) (n : ℕ) (i : Fin n) : Finset ℕ :=
  GreavesMertens.primeBand (dEndpoint X t (i.val+1)) (dEndpoint X t i.val)

theorem dExponent_anti {t : ℝ} (ht : 0 ≤ t) : Antitone (dExponent t) := by
  intro i j hij
  unfold dExponent
  exact div_le_div_of_nonneg_left ht (by positivity) (pow_le_pow_right₀ (by norm_num) hij)

theorem dEndpoint_anti {X t : ℝ} (hx : 1 ≤ X) (ht : 0 ≤ t) : Antitone (dEndpoint X t) :=
  fun _ _ hij => Real.rpow_le_rpow_of_exponent_le hx (dExponent_anti ht hij)

theorem dEndpoint_succ_sq {X t : ℝ} (hx : 0 < X) (i : ℕ) :
    (dEndpoint X t (i+1))^2 = dEndpoint X t i := by
  unfold dEndpoint dExponent
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  congr 1
  rw [pow_succ]
  field_simp
  norm_num

theorem dBands_mem {X t : ℝ} (hx : 0 ≤ X) {n : ℕ} {i : Fin n} {p : ℕ} :
    p ∈ dBands X t n i ↔ dEndpoint X t (i.val+1) < p ∧ (p : ℝ) ≤ dEndpoint X t i.val ∧ p.Prime :=
  GreavesMertens.mem_primeBand (Real.rpow_nonneg hx _) (Real.rpow_nonneg hx _)

theorem dBands_disjoint {X t : ℝ} (hX : 1 ≤ X) (ht : 0 ≤ t) (n : ℕ) :
    Pairwise (fun i j : Fin n => Disjoint (dBands X t n i) (dBands X t n j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hi hj
  obtain ⟨hl,hu,_⟩ := (dBands_mem (zero_le_one.trans hX)).mp hi
  obtain ⟨hl',hu',_⟩ := (dBands_mem (zero_le_one.trans hX)).mp hj
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h | h
  · exact (not_lt_of_ge (hu'.trans (dEndpoint_anti hX ht h))) hl
  · exact (not_lt_of_ge (hu.trans (dEndpoint_anti hX ht h))) hl'

theorem dBands_union {X t : ℝ} (hX : 1 ≤ X) (ht : 0 ≤ t) {n : ℕ}
    (hEnd : dEndpoint X t n < 2) : packUnion (dBands X t n) = Nat.primesLE ⌊X^t⌋₊ := by
  classical
  ext p
  have hpX : 0 ≤ X^t := Real.rpow_nonneg (zero_le_one.trans hX) _
  rw [packUnion_mem,Nat.mem_primesLE,Nat.le_floor_iff hpX]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨_,hu,hp⟩ := (dBands_mem (zero_le_one.trans hX)).mp hi
    have h := hu.trans (dEndpoint_anti hX ht (Nat.zero_le i.val))
    exact ⟨by simpa [dEndpoint,dExponent] using h,hp⟩
  · rintro ⟨hp,hprime⟩
    have hlow : dEndpoint X t n < (p : ℝ) := hEnd.trans_le (by exact_mod_cast hprime.two_le)
    let Ex : ∃ i : ℕ, dEndpoint X t i < (p : ℝ) := ⟨n,hlow⟩
    have hmin := Nat.find_min' Ex hlow
    have hmin0 : 0 < Nat.find Ex := by
      by_contra! h
      have h0 : Nat.find Ex = 0 := by omega
      have h := Nat.find_spec Ex
      rw [h0] at h
      exact (not_lt_of_ge hp) (by simpa [dEndpoint,dExponent] using h)
    let j := Nat.find Ex-1
    have hj : j+1 = Nat.find Ex := by dsimp [j]; omega
    have hjn : j < n := by omega
    refine ⟨⟨j,hjn⟩,(dBands_mem (zero_le_one.trans hX)).mpr ⟨?_,?_,hprime⟩⟩
    · rw [hj]
      exact Nat.find_spec Ex
    · exact le_of_not_gt (Nat.find_min Ex (by omega : j < Nat.find Ex))

def dyadicC : ℝ := 5 + 2*GreavesMertens.mertensConstant / Real.log 2

theorem dyadicC_pos : 0 < dyadicC := by
  have h : 0 ≤ 2*GreavesMertens.mertensConstant / Real.log 2 := by
    unfold GreavesMertens.mertensConstant
    positivity
  unfold dyadicC
  linarith

theorem dBands_reciprocal_bound {X t : ℝ} (hX : 1 < X) (_ht : 0 ≤ t) (n : ℕ) (i : Fin n) :
    ∑ p ∈ dBands X t n i, (1 : ℝ)/(p : ℝ) ≤ dyadicC := by
  let a := dEndpoint X t (i.val+1)
  have ha : 0 < a := Real.rpow_pos_of_pos (zero_lt_one.trans hX) _
  have hEnd : a^2 = dEndpoint X t i.val := dEndpoint_succ_sq (zero_lt_one.trans hX) _
  by_cases hab : 2 ≤ a
  · change GreavesMertens.bandMass a (dEndpoint X t i.val) ≤ _
    rw [← hEnd]
    have h := (GreavesMertens.reciprocal_band_bounds (y := a ^ (2 : ℕ)) hab (by nlinarith only [hab])).2
    rw [Real.log_pow] at h
    have hlog := Real.log_pos (one_lt_two.trans_le hab)
    have hn : 0 ≤ 2*GreavesMertens.mertensConstant := by unfold GreavesMertens.mertensConstant; positivity
    have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have h1 : (↑(2 : ℕ)*Real.log a-Real.log a+2*GreavesMertens.mertensConstant)/Real.log a =
        1 + 2*GreavesMertens.mertensConstant/Real.log a := by
      rw [show ↑(2 : ℕ)*Real.log a-Real.log a = Real.log a by push_cast; ring,
        add_div,div_self hlog.ne']
    rw [h1] at h
    have h2 := div_le_div_of_nonneg_left hn hlog2 (Real.log_le_log (by norm_num) hab)
    unfold dyadicC
    linarith
  · have hSub : dBands X t n i ⊆ Icc 1 4 := by
      intro p hp
      obtain ⟨_,hle,hp'⟩ := (dBands_mem (zero_le_one.trans hX.le)).mp hp
      rw [← hEnd] at hle
      exact mem_Icc.mpr ⟨hp'.pos,by exact_mod_cast (show (p : ℝ) ≤ 4 by nlinarith only [hle,mul_pos (sub_pos.mpr (lt_of_not_ge hab)) (show 0 < 2+a by linarith)])⟩
    calc
      _ ≤ ∑ p ∈ Icc (1 : ℕ) 4, (1 : ℝ)/(p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ ≤ ∑ _ ∈ Icc (1 : ℕ) 4, (1 : ℝ) := by
        apply sum_le_sum
        intro p hp
        exact div_le_one_of_le₀ (by exact_mod_cast (mem_Icc.mp hp).1) (by positivity)
      _ ≤ dyadicC := by
        norm_num
        unfold dyadicC
        have : 0 ≤ 2*GreavesMertens.mertensConstant / Real.log 2 := by unfold GreavesMertens.mertensConstant; positivity
        linarith

/-- Enough bands to cover all primes; using O(log X) bands rather
than the minimal O(log log X) still gives subpolynomial coefficients. -/
def dNum (X t : ℝ) : ℕ := ⌈t * Real.log X / Real.log 2⌉₊ + 1

theorem dNum_covers {X t : ℝ} (hX : 1 < X) (_ht : 0 ≤ t) :
    dEndpoint X t (dNum X t) < 2 := by
  have hx := zero_lt_one.trans hX
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : t*Real.log X / Real.log 2 < (dNum X t : ℝ) := by
    unfold dNum
    push_cast
    have h := Nat.le_ceil (t*Real.log X / Real.log 2)
    linarith
  have hh : (dNum X t : ℝ) < (2 : ℝ)^(dNum X t) := by exact_mod_cast Nat.lt_two_pow_self
  have h1 : t*Real.log X < (2 : ℝ)^(dNum X t)*Real.log 2 :=
    (div_lt_iff₀ hl2).mp (hn.trans hh)
  have h2 : t*Real.log X/(2 : ℝ)^(dNum X t) < Real.log 2 :=
    (div_lt_iff₀ (by positivity)).mpr (by simpa [mul_comm] using h1)
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hx _) (by norm_num)).mp
  rw [Real.log_rpow hx,dExponent,div_mul_eq_mul_div]
  exact h2

end GreavesBracket
#print axioms GreavesBracket.dBands_union
#print axioms GreavesBracket.dBands_reciprocal_bound
#print axioms GreavesBracket.dNum_covers
