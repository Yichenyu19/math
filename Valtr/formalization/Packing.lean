import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace FX014.Packing
variable {I : Type*} [DecidableEq I]

/-- One-width dyadic-free column bound, by an explicit grid packing.
All coordinates relative to the earlier site. Distinct sites at distance at
least one, in the half-width column k, have distinct translated height bins. -/
theorem column_card (s : Finset I) (a b : I → ℝ) (k : ℕ)
    (hc : ∀ i ∈ s, (k : ℝ) ≤ 2*a i ∧ 2*a i < (k : ℝ)+1)
    (hv : ∀ i ∈ s, |b i| ≤ a i + 1/4)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ (a i-a j)^2+(b i-b j)^2) :
    s.card ≤ 2*k+6 := by
  let v (i : I) : ℝ := 2*b i + k + 3
  let row (i : I) : ℕ := ⌊v i⌋₊
  have hvb (i : I) (hi : i ∈ s) : 0 ≤ v i ∧ v i < 2*(k:ℝ)+6 := by
    unfold v
    have c := (hc i hi).2
    have h := abs_le.mp (hv i hi)
    constructor <;> linarith [h.1,h.2]
  have hcard : s.card ≤ (range (2*k+6)).card :=
    card_le_card_of_injOn row (by
      intro i hi
      have h := Nat.floor_le (hvb i hi).1
      have hh : (row i : ℝ) < ((2*k+6:ℕ):ℝ) := by
        push_cast
        exact lt_of_le_of_lt h (hvb i hi).2
      exact mem_range.mpr (by exact_mod_cast hh)) (by
      intro i hi j hj hij
      by_contra hne
      have ci := hc i hi
      have cj := hc j hj
      have ub := Nat.lt_floor_add_one (v i)
      have vb := Nat.lt_floor_add_one (v j)
      have lb := Nat.floor_le (hvb i hi).1
      have mb := Nat.floor_le (hvb j hj).1
      change row i = row j at hij
      change v i < (row i : ℝ)+1 at ub
      change v j < (row j : ℝ)+1 at vb
      change (row i : ℝ) ≤ v i at lb
      change (row j : ℝ) ≤ v j at mb
      rw [hij] at ub lb
      dsimp only [v] at ub vb lb mb
      have ha : (a i-a j)^2 < (1/2:ℝ)^2 := sq_lt_sq' (by linarith [ci.1,cj.2]) (by linarith [ci.2,cj.1])
      have hb : (b i-b j)^2 < (1/2:ℝ)^2 := sq_lt_sq' (by linarith) (by linarith)
      nlinarith [hs i hi j hj hne])
  simpa using hcard

/-- Uniform reciprocal horizontal-gap bound. The unit-separation hypothesis
includes the origin through hzero, and pairwise separation via hpair. -/
theorem compatible_sum (s : Finset I) (a b : I → ℝ) (h : ℝ)
    (hh : 1 ≤ h) (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i < h)
    (hv : ∀ i ∈ s, |b i| ≤ a i+1/4)
    (hzero : ∀ i ∈ s, 1 ≤ (a i)^2+(b i)^2)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ (a i-a j)^2+(b i-b j)^2) :
    ∑ i ∈ s, (1 / a i) ≤ 108*h := by
  classical
  let col (i : I) : ℕ := ⌊2*a i⌋₊
  let R : ℕ := ⌊2*h⌋₊ + 1
  have bounds (i : I) (hi : i ∈ s) :
      (col i : ℝ) ≤ 2*a i ∧ 2*a i < (col i : ℝ)+1 :=
    ⟨Nat.floor_le (by linarith [(ha i hi).1]),Nat.lt_floor_add_one _⟩
  have lower (i : I) (hi : i ∈ s) : 1/4 ≤ a i := by
    by_contra! H
    have A := (ha i hi).1
    have B := abs_le.mp (hv i hi)
    have u : (a i)^2 < (1/2:ℝ)^2 := sq_lt_sq' (by linarith) (by linarith)
    have v : (b i)^2 < (1/2:ℝ)^2 := sq_lt_sq' (by linarith [B.1]) (by linarith [B.2])
    nlinarith [hzero i hi]
  have incl (i : I) (hi : i ∈ s) : col i ∈ range R := by
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(ha i hi).2] : 2*a i ≤ 2*h))
  have bycol (k : ℕ) : ∑ i ∈ s.filter (fun i => col i = k), 1/a i ≤ 36 := by
    let T := s.filter (fun i => col i = k)
    have belong {i : I} (hi : i ∈ T) : i ∈ s := (mem_filter.mp hi).1
    have eqcol {i : I} (hi : i ∈ T) : col i = k := (mem_filter.mp hi).2
    have ck := column_card T a b k (by
      intro i hi
      rw [← eqcol hi]
      exact bounds i (belong hi))
      (by intro i hi; exact hv i (belong hi))
      (by intro i hi j hj; exact hpair i (belong hi) j (belong hj))
    have cb : (T.card : ℝ) ≤ 2*(k:ℝ)+6 := by exact_mod_cast ck
    calc
      _ ≤ ∑ _i ∈ T, 6/((k:ℝ)+1) := by
        apply sum_le_sum
        intro i hi
        apply (div_le_div_iff₀ (by linarith [lower i (belong hi)] : 0 < a i) (by positivity : 0 < (k:ℝ)+1)).mpr
        have B := (bounds i (belong hi)).1
        rw [eqcol hi] at B
        linarith [lower i (belong hi)]
      _ = T.card * (6/((k:ℝ)+1)) := by simp
      _ ≤ 36 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)]
        nlinarith [show (0:ℝ) ≤ (k:ℝ) by positivity]
  have ids : ∑ i ∈ s, 1/a i =
      ∑ k ∈ range R, ∑ i ∈ s.filter (fun i => col i = k), 1/a i := by
    exact (sum_fiberwise_of_maps_to incl (fun i => 1/a i)).symm
  rw [ids]
  calc
    _ ≤ ∑ _k ∈ range R, (36:ℝ) := sum_le_sum (fun k _ => bycol k)
    _ = (R:ℝ)*36 := by simp
    _ ≤ 108*h := by
      have m := Nat.floor_le (show 0 ≤ 2*h by linarith)
      dsimp only [R]
      push_cast
      linarith

/-- ENNReal form for taking an upper bound on the finite sum of pair areas.
The e-parameter is arbitrary here because the geometric compatibility bound
is already imposed in hv. -/
theorem compatible_area_sum (s : Finset I) (a b : I → ℝ) (h e : ℝ)
    (hh : 1 ≤ h) (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i < h)
    (hv : ∀ i ∈ s, |b i| ≤ a i+1/4)
    (hzero : ∀ i ∈ s, 1 ≤ (a i)^2+(b i)^2)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ (a i-a j)^2+(b i-b j)^2) :
    ∑ i ∈ s, ENNReal.ofReal (4*e^2/a i) ≤ ENNReal.ofReal (432*e^2*h) := by
  classical
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => div_nonneg (by positivity) (ha i hi).1)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (4*e^2) * ∑ i ∈ s, 1/a i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (4*e^2)*(108*h) := mul_le_mul_of_nonneg_left (compatible_sum s a b h hh ha hv hzero hpair) (by positivity)
    _ = _ := by ring

#print axioms column_card
#print axioms compatible_area_sum
#print axioms compatible_sum
end FX014.Packing
