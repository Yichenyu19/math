import CP20.Restricted

/-!
# Prop. 3.1: a range of middle profiles in the quadratic family

Keep one distinguished coordinate unopened while expanding the others.
On each new residue class the open coordinate has a uniform estimate
from the restricted Möbius coefficient, as long as the remaining
number of free coefficients is at least its degree.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Divisor
variable {K ι α : Type} [Field K] [Fintype K] [Fintype ι]

theorem sieve_bound_weight (C : Finset α) (Y : α → ι → K[X])
    (hY : ∀ x ∈ C, ∀ i, (Y x i).Monic) (t : ι → ℕ) (f : α → ℤ) {N : ℕ}
    (hn : ∀ x ∈ C, (∑ i, (Y x i).natDegree) ≤ N) {R L : ℤ} (hr : 0 ≤ R) (hl : 0 ≤ L)
    (h : ∀ M ∈ choices K t, R * |∑ x ∈ C with dividesAll (Y x) M, f x| ≤
      L*((C.filter fun x => dividesAll (Y x) M).card:ℤ)) :
    R * |∑ x ∈ C, f x * profileB (Y x) t| ≤ L*(C.card:ℤ)*2^N := by
  rw [open_sieve C Y hY t f]
  calc
    _ ≤ R * ∑ M ∈ choices K t, |(∑ x ∈ C with dividesAll (Y x) M, f x) *
          ∏ i, mobius (M i)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hr
    _ ≤ ∑ M ∈ choices K t, L*((C.filter fun x => dividesAll (Y x) M).card:ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun M hM => ?_
      rw [abs_mul,← mul_assoc]
      exact (mul_le_of_le_one_right (mul_nonneg hr (abs_nonneg _)) (mubound M)).trans (h M hM)
    _ ≤ _ := by
      rw [← Finset.mul_sum,← Nat.cast_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast count_incidence C Y hY t hn) hl

end CP20.Divisor

namespace CP20.Quadratic
open Classes Divisor
variable {K ι : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
theorem pair_coprime {Y : K[X]} {c d : K} (hne : d ≠ c)
    (hx : IsCoprime X (value Y c)) :
    IsCoprime (value Y d) (value Y c) := by
  have hh : d^2-c^2 ≠ 0 := by
    rw [CharTwo.sub_eq_add,← CharTwo.add_sq,← CharTwo.sub_eq_add]
    exact pow_ne_zero _ (sub_ne_zero.mpr hne)
  have he : IsCoprime (value Y d - value Y c) (value Y c) := by
    rw [value,value,add_sub_add_left_eq_sub,← sub_mul,← map_sub,
      isCoprime_mul_unit_left_left (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hh))]
    exact hx
  exact (coprime_congr (show value Y c ∣ value Y d - (value Y d - value Y c)
    by simp) he.symm).symm

theorem restricted_class_bound {F T : K[X]} {D j : ℕ} (ht : T.Monic)
    {c : K} (hc : c ≠ 0) (ha : IsCoprime T (value F c)) (hj : j ≤ D) :
    (Fintype.card K:ℤ)^j * |∑ Y ∈ progression F T D, B (normalize (value Y c)) j| ≤
      (Fintype.card K:ℤ)*2^(j+T.natDegree)*((progression F T D).card:ℤ) := by
  rw [B_class ht hc ha hj, abs_mul, abs_of_nonneg (pow_nonneg (Int.natCast_nonneg _) _),
    ← mul_assoc, ← pow_add, Nat.add_sub_of_le hj, card_progression _ ht.ne_zero,
    Nat.cast_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (restricted_bound ht j) (pow_nonneg (Int.natCast_nonneg _) _)

theorem refined_B_bound {F S T : K[X]} {D j : ℕ} (hs : S.Monic)
    (ht : T.Monic) (hst : S ∣ T) (hw : T.natDegree + j ≤ S.natDegree+D)
    (P : K[X] → Prop) (hstable : ∀ Y Z, P Y → T ∣ Z-Y → P Z)
    {c : K} (hc : c ≠ 0)
    (ha : ∀ Y ∈ progression F S D, P Y → IsCoprime T (value Y c)) :
    (Fintype.card K:ℤ)^j *
      |∑ Y ∈ (progression F S D).filter P, B (normalize (value Y c)) j| ≤
      (Fintype.card K:ℤ)*2^(j+T.natDegree) * (((progression F S D).filter P).card:ℤ) := by
  let A := (progression F S D).filter P
  let π := fun Y => Y %ₘ T
  let D' := S.natDegree + D - T.natDegree
  let f := fun Y => B (normalize (value Y c)) j
  let q := (Fintype.card K:ℤ)^j
  let L := (Fintype.card K:ℤ)*2^(j+T.natDegree)
  have hq : 0 ≤ q := pow_nonneg (Int.natCast_nonneg _) _
  have hD : T.natDegree + D' = S.natDegree + D := by unfold D';omega
  have he : ∀ u ∈ A.image π, q * |∑ Y ∈ A with π Y = u, f Y| ≤
      L * ((A.filter fun Y => π Y = u).card:ℤ) := by
    intro u hu
    obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hY,hP⟩ := Finset.mem_filter.mp hy
    have hf : A.filter (fun Z => π Z = π Y) = progression Y T D' :=
      refined_fiber hs.ne_zero ht hst hD hY P (fun Z => hstable Y Z hP)
    rw [hf]
    exact restricted_class_bound ht hc (ha Y hY hP) (by omega)
  have hm : ∀ Y ∈ A, π Y ∈ A.image π := fun Y hY => Finset.mem_image_of_mem π hY
  change q * |∑ Y ∈ A, f Y| ≤ L * (A.card:ℤ)
  rw [← Finset.sum_fiberwise_of_maps_to hm f]
  calc
    _ ≤ q*∑ u ∈ A.image π, |∑ Y ∈ A with π Y = u, f Y| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hq
    _ ≤ ∑ u ∈ A.image π, L * ((A.filter fun Y => π Y = u).card:ℤ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum he
    _ = _ := by
      rw [← Finset.mul_sum,← Nat.cast_sum]
      exact congrArg (fun n : ℕ => L*(n:ℤ))
        (Finset.card_eq_sum_card_fiberwise (f:=π) (s:=A) (t:=A.image π) (fun _ hx => hm _ hx)).symm

end CP20.Quadratic
