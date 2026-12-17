import GreavesResidueCount
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fintype.Pi

namespace GreavesFinite

open Finset
open scoped BigOperators

/-- Actual signed numerator vectors in dyadic boxes, with all fractions
    reduced and their sum integral. Endpoint overcount at the top of a
    dyadic bin is harmless in the upper bound. -/
noncomputable def dyadicDiagonal {n : ℕ} (v U : Fin n → ℕ) : Finset (Fin n → ℤ) := by
  classical
  exact (Fintype.piFinset (fun i => Finset.Icc (-(2 * (U i : ℤ))) (2 * (U i : ℤ)))).filter
    (fun a => (∀ i, U i ≤ (a i).natAbs ∧ (a i).natAbs.Coprime (v i)) ∧
      ∃ z : ℤ, (∑ i : Fin n, (a i : ℚ) / (v i : ℚ)) = (z : ℚ))

theorem mem_dyadicDiagonal {n : ℕ} {v U : Fin n → ℕ} {a : Fin n → ℤ} :
    a ∈ dyadicDiagonal v U ↔
      (∀ i, -(2 * (U i : ℤ)) ≤ a i ∧ a i ≤ 2 * (U i : ℤ)) ∧
      (∀ i, U i ≤ (a i).natAbs ∧ (a i).natAbs.Coprime (v i)) ∧
      ∃ z : ℤ, (∑ i : Fin n, (a i : ℚ) / (v i : ℚ)) = (z : ℚ) := by
  classical
  simp [dyadicDiagonal, Fintype.mem_piFinset]

/-- Denominators strictly after a given position. -/
def laterPositions (n k : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => k < i.val)

def laterLCM {n : ℕ} (v : Fin n → ℕ) (k : ℕ) : ℕ := (laterPositions n k).lcm v

def laterGrowth {n : ℕ} (v : Fin n → ℕ) (k : ℕ) : ℕ :=
  if hk : k < n then denominatorGrowth (laterLCM v k) (v ⟨k, hk⟩) else 1

def earlierPositions (n k : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val < k)

def earlierLCM {n : ℕ} (v : Fin n → ℕ) (k : ℕ) : ℕ := (earlierPositions n k).lcm v

def earlierGrowth {n : ℕ} (v : Fin n → ℕ) (k : ℕ) : ℕ :=
  if hk : k < n then denominatorGrowth (earlierLCM v k) (v ⟨k, hk⟩) else 1

theorem laterLCM_pos {n : ℕ} (v : Fin n → ℕ) (hv : ∀ j, 0 < v j) (k : ℕ) :
    0 < laterLCM v k :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun j _ => (hv j).ne'))

theorem laterGrowth_pos {n : ℕ} (v : Fin n → ℕ) (hv : ∀ j, 0 < v j) (k : ℕ) :
    0 < laterGrowth v k := by
  unfold laterGrowth
  split
  · unfold denominatorGrowth
    have hD := laterLCM_pos v hv k
    exact Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos hD (hv _)) (Nat.dvd_lcm_left ..)) hD
  · decide

/-- Truncate a numerator vector at k, using a fixed zero marker outside
    the prefix. The ambient type of the finite tree does not depend on k. -/
def numeratorPrefix {n : ℕ} (k : ℕ) (a : Fin n → ℤ) : Fin n → ℤ :=
  fun j => if j.val < k then a j else 0

def numeratorAt {n : ℕ} (k : ℕ) (a : Fin n → ℤ) : ℤ :=
  if hk : k < n then a ⟨k, hk⟩ else 0

noncomputable def diagonalPrefixLevel {n : ℕ} (v U : Fin n → ℕ) (k : ℕ) :
    Finset (Fin n → ℤ) := by
  classical
  exact (dyadicDiagonal v U).image (numeratorPrefix k)

theorem mem_diagonalPrefixLevel {n : ℕ} {v U : Fin n → ℕ} {k : ℕ} {a : Fin n → ℤ} :
    a ∈ diagonalPrefixLevel v U k ↔
      ∃ b ∈ dyadicDiagonal v U, numeratorPrefix k b = a := by
  classical
  simp [diagonalPrefixLevel]

theorem numeratorPrefix_zero {n : ℕ} (a : Fin n → ℤ) :
    numeratorPrefix 0 a = fun _ => 0 := by
  funext j
  simp [numeratorPrefix]

theorem numeratorPrefix_full {n : ℕ} (a : Fin n → ℤ) : numeratorPrefix n a = a := by
  funext j
  simp [numeratorPrefix, j.isLt]

theorem numeratorPrefix_step {n : ℕ} (k : ℕ) (a : Fin n → ℤ) :
    numeratorPrefix k (numeratorPrefix (k + 1) a) = numeratorPrefix k a := by
  funext j
  by_cases hj : j.val < k
  · simp [numeratorPrefix, hj, Nat.lt_succ_of_lt hj]
  · simp [numeratorPrefix, hj]

theorem next_numerator_prefix_injective {n : ℕ} {v U : Fin n → ℕ}
    {a b : Fin n → ℤ} {k : ℕ}
    (ha : a ∈ diagonalPrefixLevel v U (k+1))
    (hb : b ∈ diagonalPrefixLevel v U (k+1))
    (hClip : numeratorPrefix k a = numeratorPrefix k b)
    (hNext : numeratorAt k a = numeratorAt k b) : a = b := by
  obtain ⟨a', _, rfl⟩ := mem_diagonalPrefixLevel.mp ha
  obtain ⟨b', _, rfl⟩ := mem_diagonalPrefixLevel.mp hb
  funext j
  rcases lt_trichotomy j.val k with hj | hj | hj
  · have h := congrFun hClip j
    simp [numeratorPrefix, hj, Nat.lt_succ_of_lt hj] at h ⊢
    exact h
  · have hk : k < n := hj ▸ j.isLt
    have hEq : (⟨k, hk⟩ : Fin n) = j := Fin.ext hj.symm
    simpa [numeratorAt, hk, hEq] using hNext
  · have h := Nat.not_lt_of_ge hj
    simp [numeratorPrefix, h]

/-- Fixed earlier coordinates force the next two numerators to agree
    modulo the growth factor, even when the remaining coordinates differ. -/
theorem dyadic_diagonal_next_residue {n : ℕ} {v U : Fin n → ℕ}
    (hv : ∀ i, 0 < v i) {k : ℕ} (hk : k < n) {a b : Fin n → ℤ}
    (ha : a ∈ dyadicDiagonal v U) (hb : b ∈ dyadicDiagonal v U)
    (hSame : numeratorPrefix k a = numeratorPrefix k b) :
    (a ⟨k, hk⟩) % (laterGrowth v k : ℤ) =
      (b ⟨k, hk⟩) % (laterGrowth v k : ℤ) := by
  classical
  obtain ⟨za, hza⟩ := (mem_dyadicDiagonal.mp ha).2.2
  obtain ⟨zb, hzb⟩ := (mem_dyadicDiagonal.mp hb).2.2
  let i : Fin n := ⟨k, hk⟩
  let f (j : Fin n) : ℚ := ((a j : ℚ) - (b j : ℚ)) / (v j : ℚ)
  have hall : ∑ j : Fin n, f j = ((za - zb : ℤ) : ℚ) := by
    simp only [f, sub_div, Finset.sum_sub_distrib, hza, hzb, Int.cast_sub]
  have hLater : ∑ j ∈ laterPositions n k, f j = ∑ j ∈ Finset.univ.erase i, f j := by
    apply Finset.sum_subset
    · intro j hj
      have hlate := (Finset.mem_filter.mp hj).2
      have hn : j ≠ i := by
        intro hh
        change k < j.val at hlate
        rw [hh] at hlate
        exact (Nat.lt_irrefl k) hlate
      exact Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩
    · intro j hj hj'
      have hne := (Finset.mem_erase.mp hj).1
      have hnot : ¬ k < j.val := fun h => hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hne' : j.val ≠ k := fun h => hne (Fin.ext h)
      have hjk : j.val < k := by omega
      have hEqual := congrFun hSame j
      simp only [numeratorPrefix, ite_eq_left hjk] at hEqual
      simp [f, hEqual]
  have hSol : ((a i : ℚ) - b i) / (v i : ℚ) +
      ∑ j ∈ laterPositions n k, (↑(a j - b j : ℤ) : ℚ) / (v j : ℚ) = ((za - zb : ℤ) : ℚ) := by
    simp only [Int.cast_sub]
    change f i + ∑ j ∈ laterPositions n k, f j = _
    rw [hLater, add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simpa only [Int.cast_sub] using hall
  have hd : ∀ j ∈ laterPositions n k, v j ∣ laterLCM v k := fun _ hj => Finset.dvd_lcm hj
  have h := rational_completion_same_residue (laterLCM_pos v hv k) (hv i)
    v (a i) (b i) (fun j => a j - b j) (za - zb) hd hSol
  simpa only [laterGrowth, dite_eq_left hk, Int.cast_ofNat_Int] using h

/-- Pointwise lower and upper bounds of the k-th numerator box. Values
    beyond the end of the vector are the single default value 0. -/
def boxLo {n : ℕ} (U : Fin n → ℕ) (k : ℕ) : ℤ :=
  if hk : k < n then -(2 * (U ⟨k, hk⟩ : ℤ)) else 0

def boxHi {n : ℕ} (U : Fin n → ℕ) (k : ℕ) : ℤ :=
  if hk : k < n then 2 * (U ⟨k, hk⟩ : ℤ) else 0

theorem dyadicDiagonal_card_forward {n : ℕ} (v U : Fin n → ℕ) (hv : ∀ i, 0 < v i) :
    (dyadicDiagonal v U).card ≤
      ∏ k ∈ Finset.range n, ((boxHi U k - boxLo U k) / (laterGrowth v k : ℤ) + 1).toNat := by
  classical
  let L := diagonalPrefixLevel v U
  have hFull : L n = dyadicDiagonal v U := by
    ext a
    simp only [L, mem_diagonalPrefixLevel, numeratorPrefix_full]
    exact ⟨fun ⟨b, hb, he⟩ => he ▸ hb, fun h => ⟨a, h, rfl⟩⟩
  rw [← hFull]
  apply prefix_tree_signed_residue_card_bound L numeratorPrefix numeratorAt
    (boxLo U) (boxHi U) (fun k => (laterGrowth v k : ℤ)) _ _ _ _ _ _ n
  · intro k
    exact_mod_cast laterGrowth_pos v hv k
  · apply le_trans (Finset.card_le_card (t := {fun _ => (0 : ℤ)}) ?_) (by simp)
    intro y hy
    obtain ⟨a, _, rfl⟩ := mem_diagonalPrefixLevel.mp hy
    simp [numeratorPrefix_zero]
  · intro k y hy
    obtain ⟨a, ha, rfl⟩ := mem_diagonalPrefixLevel.mp hy
    rw [numeratorPrefix_step]
    exact mem_diagonalPrefixLevel.mpr ⟨a, ha, rfl⟩
  · intro k y hy
    obtain ⟨a, ha, rfl⟩ := mem_diagonalPrefixLevel.mp hy
    by_cases hk : k < n
    · simpa [numeratorAt, boxLo, boxHi, hk, numeratorPrefix] using (mem_dyadicDiagonal.mp ha).1 ⟨k,hk⟩
    · simp [numeratorAt, boxLo, boxHi, hk]
  · intro k y hy z hz
    exact next_numerator_prefix_injective hy hz
  · intro k y hy z hz hSame
    obtain ⟨a, ha, rfl⟩ := mem_diagonalPrefixLevel.mp hy
    obtain ⟨b, hb, rfl⟩ := mem_diagonalPrefixLevel.mp hz
    rw [numeratorPrefix_step, numeratorPrefix_step] at hSame
    by_cases hk : k < n
    · simpa [numeratorAt, hk, numeratorPrefix] using
        dyadic_diagonal_next_residue hv hk ha hb hSame
    · simp [numeratorAt, hk]

#print axioms dyadic_diagonal_next_residue
#print axioms dyadicDiagonal_card_forward

end GreavesFinite
