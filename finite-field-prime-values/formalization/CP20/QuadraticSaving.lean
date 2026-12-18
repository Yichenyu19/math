import CP20.Stratum

/-!
# Nonrelation cancellation for the whole family of Corollary 2.3

On a polynomial progression of degree n, the modulus and top coefficients
may consume up to n/100 dimensions. A loss q^(-⌊n/64⌋) holds in every
finite field of characteristic two, with numerical constant 2. The
conclusion is an integer inequality; no real-exponent rounding convention
is implicit. There is no coprimality hypothesis.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Difference
open Roots Classes Quadratic
variable {K ι : Type} [Field K] [Fintype K] [CharP K 2] [Fintype ι]

def Good (n : ℕ) (Y : K[X]) := 7*n ≤ 8*Y.derivative.natDegree

def goodSet (F S : K[X]) (D : ℕ) : Finset K[X] :=
  (progression F S D).filter (Good F.natDegree)

def badSet (F S : K[X]) (D : ℕ) : Finset K[X] :=
  (progression F S D).filter (fun Y => ¬Good F.natDegree Y)

variable {F S : K[X]} {D : ℕ}

omit [Fintype K] in
theorem tag_separates (w : Window F S D)
    {Y Z P Q : K[X]} (hy : ¬Good F.natDegree Y) (hz : ¬Good F.natDegree Z)
    (he : Y + tag S F.natDegree P = Z + tag S F.natDegree Q) : P = Q := by
  by_contra hp
  have hh : tag S F.natDegree (P+Q) = Y+Z := by
    rw [tag_add]
    calc
      _ = (Y+Y)+(tag S F.natDegree P + tag S F.natDegree Q) := by
        rw [CharTwo.add_self_eq_zero,zero_add]
      _ = _ := by
        rw [add_assoc Y Y, ← add_assoc Y (tag S F.natDegree P),he,add_assoc Z,
          CharTwo.add_self_eq_zero,add_zero]
  have h := (tag_degree w.monic.ne_zero F.natDegree (mt CharTwo.add_eq_zero.mp hp)).2
  rw [hh,derivative_add] at h
  unfold Good at hy hz
  have := natDegree_add_le Y.derivative Z.derivative
  omega

theorem bad_count (w : Window F S D) :
    Fintype.card K ^ (F.natDegree/64) * (badSet F S D).card ≤ (progression F S D).card := by
  rw [← card_short,← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun p : K[X] × K[X] => p.2 + tag S F.natDegree p.1) ?_ ?_
  · intro p hp
    obtain ⟨hP,hy⟩ := Finset.mem_product.mp hp
    exact progression_shift w.monic.ne_zero (Finset.mem_filter.mp hy).1 (tag_dvd _ _ _)
      (tag_bound w.monic.ne_zero w.large w.wide w.small hP)
  · rintro ⟨P,Y⟩ h ⟨Q,Z⟩ h' he
    have hy := (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2
    have hz := (Finset.mem_filter.mp (Finset.mem_product.mp h').2).2
    have hpq : P = Q := tag_separates w hy hz he
    subst Q
    exact Prod.ext rfl (add_right_cancel he)

omit [CharP K 2] in
theorem good_fiber (F S R : K[X]) (D : ℕ) (hr : 7*F.natDegree ≤ 8*R.natDegree) :
    (goodSet F S D).filter (fun Y => Y.derivative = R) = stratum F S D R := by
  ext Y
  rw [goodSet,stratum, Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by unfold Good;rw [h.2];exact hr⟩,h.2⟩⟩

theorem good_sum (w : Window F S D) {c : ι → K} (hc : ∀ i, c i ≠ 0)
    (hd : ∑ i, (c i)⁻¹ ≠ 0) :
    ((Fintype.card K ^ (F.natDegree/64) : ℕ):ℤ) *
      |∑ Y ∈ goodSet F S D, tupleSign c Y| ≤ (goodSet F S D).card := by
  refine fiber_bound _ _ (fun Y => Y.derivative) _ ?_
  intro R hR
  obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨hY,hr⟩ := Finset.mem_filter.mp hy
  rw [good_fiber F S _ D hr]
  exact stratum_bound w hc hd hr ⟨Y,Finset.mem_filter.mpr ⟨hY,rfl⟩⟩

omit [Fintype K] in
theorem trivial_bound (C : Finset K[X]) {c : ι → K} (hc : ∀ i, c i ≠ 0) :
    |∑ Y ∈ C, tupleSign c Y| ≤ (C.card:ℤ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = ∑ _Y ∈ C, (1:ℤ) := by
      refine Finset.sum_congr rfl fun Y _ => ?_
      rcases sq_eq_one_iff.mp (tupleSign_sq c hc Y) with h|h <;> simp [h]
    _ ≤ (C.card:ℤ) := by simp

theorem nonrelation_bound (w : Window F S D) {c : ι → K} (hc : ∀ i, c i ≠ 0)
    (hd : ∑ i, (c i)⁻¹ ≠ 0) :
    (Fintype.card K : ℤ) ^ (F.natDegree/64) *
      |∑ Y ∈ progression F S D, tupleSign c Y| ≤ 2 * (Fintype.card K:ℤ)^D := by
  let N := Fintype.card K ^ (F.natDegree/64)
  have h1 : (N:ℤ)*|∑ Y ∈ goodSet F S D, tupleSign c Y| ≤ (progression F S D).card :=
    (good_sum w hc hd).trans (Int.ofNat_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
  have h2 : (N:ℤ)*|∑ Y ∈ badSet F S D, tupleSign c Y| ≤ (progression F S D).card :=
    (mul_le_mul_of_nonneg_left (trivial_bound _ hc) (Int.natCast_nonneg N)).trans
      (by rw [← Nat.cast_mul]; exact Int.ofNat_le.mpr (bad_count w))
  have he : ∑ Y ∈ progression F S D, tupleSign c Y =
      ∑ Y ∈ goodSet F S D, tupleSign c Y + ∑ Y ∈ badSet F S D, tupleSign c Y :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [he,← Nat.cast_pow,← Nat.cast_pow,← card_progression F w.monic.ne_zero D]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Int.natCast_nonneg N)).trans
    (by rw [mul_add,two_mul];exact add_le_add h1 h2)

end CP20.Difference
