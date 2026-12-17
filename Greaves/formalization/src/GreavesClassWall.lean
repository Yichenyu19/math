import GreavesClassTests

/-! Restricting top records to d-multiples, retaining full multiplicity. -/
noncomputable section
namespace GreavesFinite
open Finset
open scoped BigOperators

def topMultiples (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  A.filter (fun r => d ∣ r)

def topCofactors (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (topMultiples A d).image (fun r => r/d)

theorem top_quotient_injOn (A : Finset ℕ) (d : ℕ) :
    Set.InjOn (fun r : ℕ => r/d) ↑(topMultiples A d) := by
  intro r hr s hs he
  have hr' := Nat.mul_div_cancel' (mem_filter.mp hr).2
  have hs' := Nat.mul_div_cancel' (mem_filter.mp hs).2
  exact hr'.symm.trans <| (congrArg (fun j => d*j) he).trans hs'

theorem mem_topCofactors {A : Finset ℕ} {d j : ℕ} (hd : 0 < d) :
    j ∈ topCofactors A d ↔ d*j ∈ A := by
  constructor
  · intro hj
    obtain ⟨r,hr,hrj⟩ := mem_image.mp hj
    rw [← hrj,Nat.mul_div_cancel' (mem_filter.mp hr).2]
    exact (mem_filter.mp hr).1
  · intro hj
    exact mem_image.mpr ⟨d*j,mem_filter.mpr ⟨hj,Nat.dvd_mul_right d j⟩,
      Nat.mul_div_cancel_left j hd⟩

def wallMultiplicity (A : Finset ℕ) (d v : ℕ) : ℝ :=
  ∑ j ∈ topCofactors A d, oneIf (j ∣ v)

def wallTest (A : Finset ℕ) (d : ℕ) (hi : ℕ → ℝ) (v : ℕ) : ℝ :=
  hi v * wallMultiplicity A d v

def actualWall (A : Finset ℕ) (beta tau U X Y : ℕ) (t : Bool) (u d : ℕ) : ℕ :=
  ∑ r ∈ topMultiples A d, actualClassM beta tau U X Y t u r

theorem actualWall_eq_cofactor_sum (A : Finset ℕ) {beta tau U X Y u d : ℕ} {t : Bool}
    (hbt : beta ≤ tau) (hu : u ∈ r05Classes beta U t) (hu0 : 0 < u) (hd : 0 < d) :
    (actualWall A beta tau U X Y t u d : ℝ) =
      ∑ v ∈ quotientInterval Y X (u*d),
        oneIf (IntervalRoughPrimes (r05Cut beta tau t) (d*v) ∧
          R05NoSquares (r05Cut beta tau t) X (d*v)) * wallMultiplicity A d v := by
  classical
  unfold actualWall
  push_cast
  calc
    _ = ∑ j ∈ topCofactors A d, ((wallCofactors (r05Cut beta tau t) X Y u d j).card : ℝ) := by
      rw [topCofactors, sum_image (top_quotient_injOn A d)]
      apply sum_congr rfl
      intro r hr
      have he := actualClassM_mul_eq_card (j := r/d) (Y := Y) (X := X) hbt hu hu0 hd
      rw [Nat.mul_div_cancel' (mem_filter.mp hr).2] at he
      exact_mod_cast he
    _ = ∑ j ∈ topCofactors A d, ∑ v ∈ quotientInterval Y X (u*d),
        oneIf (IntervalRoughPrimes (r05Cut beta tau t) (d*v) ∧
          R05NoSquares (r05Cut beta tau t) X (d*v)) * oneIf (j ∣ v) := by
      apply sum_congr rfl
      intro j hj
      rw [wallCofactors, natCast_card_filter_eq_sum_oneIf, classCofactors, sum_filter]
      apply sum_congr rfl
      intro v hv
      split_ifs with h
      · simp [h]
      · simp [h]
    _ = _ := by
      rw [sum_comm]
      simp [wallMultiplicity,mul_sum]

theorem actualWall_le_test (A : Finset ℕ) {beta tau U X Y u d : ℕ} {t : Bool}
    (hbt : beta ≤ tau) (hu : u ∈ r05Classes beta U t)
    (hu0 : 0 < u) (hd : 0 < d) (hdr : IntervalRoughPrimes (r05Cut beta tau t) d)
    (hi : ℕ → ℝ) (hhi : ∀ v, oneIf (IntervalRoughPrimes (r05Cut beta tau t) v) ≤ hi v) :
    (actualWall A beta tau U X Y t u d : ℝ) ≤
      ∑ v ∈ quotientInterval Y X (u*d), wallTest A d hi v := by
  rw [actualWall_eq_cofactor_sum A hbt hu hu0 hd]
  apply sum_le_sum
  intro v hv
  unfold wallTest
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => oneIf_nonneg _)
  simp only [roughPrimes_mul_iff hdr]
  classical
  by_cases h : IntervalRoughPrimes (r05Cut beta tau t) v
  · exact (oneIf_le_one _).trans (by simpa [h] using hhi v)
  · simpa [h] using hhi v

end GreavesFinite
#print axioms GreavesFinite.actualWall_eq_cofactor_sum
#print axioms GreavesFinite.actualWall_le_test
