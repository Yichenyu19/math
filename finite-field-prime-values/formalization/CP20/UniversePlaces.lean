import CP20.ColoredSlots

/-!
# Opening short coefficients over a fixed prime universe

A local factor may supply at most one chosen column. At a valid input
this follows from the actual resultant support and admissibility.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Euler
open Classes Divisor Fixed
variable {K ι : Type} [Field K] [Fintype K] [Fintype ι]

def select (U : Finset K[X]) (j : ℕ) := U.powerset.filter fun A => weight A = j

theorem B_places {S Y : K[X]} {j D : ℕ} (hy : Y ≠ 0) (hs : IsCoprime S Y)
    (hj : j ≤ D) :
    B (normalize Y) j = ∑ A ∈ select (places S D) j,
      if ∀ P ∈ A, P ∣ Y then (-1:ℤ)^A.card else 0 := by
  rw [B_eq (monic_normalize hy),← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext A
  simp only [select,Finset.mem_filter,Finset.mem_powerset]
  have hh := (monic_normalize hy).ne_zero
  constructor
  · rintro ⟨hp,he⟩
    have hf {P : K[X]} (hP : P ∈ A) := (mem_primes hh).mp (hp hP)
    have hg (P : K[X]) (hP : P ∈ A) : P ∣ Y :=
      (normalize_associated _).dvd_iff_dvd_right.mp (hf hP).2.2
    refine ⟨⟨?_,he⟩,hg⟩
    intro P hP
    obtain ⟨hi,hm,_⟩ := hf hP
    have hl : P.natDegree ≤ weight A := Finset.single_le_sum (f:=natDegree)
      (fun _ _ => Nat.zero_le _) hP
    exact mem_places.mpr ⟨hm,hi,hi.coprime_iff_not_dvd.mp
      ((hs.of_isCoprime_of_dvd_right (hg P hP)).symm),hl.trans (he.le.trans hj)⟩
  · rintro ⟨⟨hp,he⟩,hd⟩
    refine ⟨fun P hP => ?_,he⟩
    obtain ⟨hm,hi,_⟩ := mem_places.mp (hp hP)
    exact (mem_primes hh).mpr ⟨hi,hm,(normalize_associated _).dvd_iff_dvd_right.mpr (hd P hP)⟩

def selections (U : Finset K[X]) (t : ι → ℕ) :=
  Fintype.piFinset fun i => select U (t i)

def sign (A : ι → Finset K[X]) := ∏ i, (-1:ℤ)^(A i).card

def yvals (Q : ι → K[X][X]) (Y : K[X]) (i : ι) := normalize ((Q i).eval Y)

omit [Fintype K] in
theorem mem_selections {U : Finset K[X]} {t : ι → ℕ} {A : ι → Finset K[X]} :
    A ∈ selections U t ↔ ∀ i, A i ⊆ U ∧ weight (A i) = t i := by
  simp only [selections,Fintype.mem_piFinset,select,Finset.mem_filter,Finset.mem_powerset]

theorem profile_places {S Y : K[X]} {t : ι → ℕ} {D : ℕ} {Q : ι → K[X][X]}
    (hy : ∀ i, (Q i).eval Y ≠ 0) (ha : ∀ i, IsCoprime S ((Q i).eval Y))
    (ht : ∀ i, t i ≤ D) :
    profileB (yvals Q Y) t =
      ∑ A ∈ selections (places S D) t, if accepts Q A Y then sign A else 0 := by
  unfold profileB yvals selections
  simp_rw [fun i => B_places (hy i) (ha i) (ht i)]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : accepts Q A Y
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl fun i _ => ite_eq_left (h i)
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

def configs (U : Finset K[X]) (t : ι → ℕ) := (selections U t).filter separate

theorem profile_configs {S Y : K[X]} {t : ι → ℕ} {D : ℕ} {Q : ι → K[X][X]}
    (hy : ∀ i, (Q i).eval Y ≠ 0) (ha : ∀ i, IsCoprime S ((Q i).eval Y))
    (hp : Pairwise (fun i j => IsCoprime ((Q i).eval Y) ((Q j).eval Y)))
    (ht : ∀ i, t i ≤ D) :
    profileB (yvals Q Y) t =
      ∑ A ∈ configs (places S D) t, if accepts Q A Y then sign A else 0 := by
  rw [profile_places hy ha ht]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro A hA h
  apply ite_eq_right
  intro hh
  exact h (Finset.mem_filter.mpr ⟨hA,
    separate_of_accepts hp (fun i => (mem_selections.mp hA i).1) hh⟩)

end CP20.Euler
