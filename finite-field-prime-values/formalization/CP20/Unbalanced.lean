import CP20.Refinement
import CP20.ProfileSieve

/-!
# An unconditional unbalanced-corner estimate for Qᵢ=X²+cᵢ²T

First reflect the high coordinates, and then expand all the short
divisors. Each joint divisibility condition is stable on residue
classes modulo the product. The class estimate from QuadraticSaving
therefore applies uniformly after refinement. No independence of the
divisor conditions or coprimality of the input class is assumed.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Divisor
variable {K ι α : Type} [Field K] [Fintype K] [Fintype ι]

theorem sieve_bound (C : Finset α) (Y : α → ι → K[X])
    (hY : ∀ x ∈ C, ∀ i, (Y x i).Monic) (t : ι → ℕ) (f : α → ℤ) {N : ℕ}
    (hn : ∀ x ∈ C, (∑ i, (Y x i).natDegree) ≤ N) {R : ℤ} (hr : 0 ≤ R)
    (h : ∀ M ∈ choices K t, R * |∑ x ∈ C with dividesAll (Y x) M, f x| ≤
      2*((C.filter fun x => dividesAll (Y x) M).card:ℤ)) :
    R * |∑ x ∈ C, f x * profileB (Y x) t| ≤ 2*(C.card:ℤ)*2^N := by
  rw [open_sieve C Y hY t f]
  calc
    _ ≤ R * ∑ M ∈ choices K t, |(∑ x ∈ C with dividesAll (Y x) M, f x) *
          ∏ i, mobius (M i)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hr
    _ ≤ ∑ M ∈ choices K t, 2*((C.filter fun x => dividesAll (Y x) M).card:ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun M hM => ?_
      rw [abs_mul,← mul_assoc]
      exact (mul_le_of_le_one_right (mul_nonneg hr (abs_nonneg _)) (mubound M)).trans (h M hM)
    _ ≤ _ := by
      rw [← Finset.mul_sum,← Nat.cast_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast count_incidence C Y hY t hn)
        (by decide : (0:ℤ) ≤ 2)

end CP20.Divisor

namespace CP20.Quadratic
open Classes Difference Divisor
variable {K ι : Type} [Field K] [Fintype K] [CharP K 2] [Fintype ι]

def normalized (c : ι → K) (F : K[X]) (i : ι) := normalize (value F (c i))

omit [Fintype K] [Fintype ι] in
theorem normalized_monic {c : ι → K} (hc : ∀ i, c i ≠ 0) (F : K[X]) (i : ι) :
    (normalized c F i).Monic :=
  monic_normalize (value_squarefree F (hc i)).ne_zero

omit [Fintype K] [Fintype ι] in
theorem normalized_squarefree {c : ι → K} (hc : ∀ i, c i ≠ 0) (F : K[X]) (i : ι) :
    Squarefree (normalized c F i) :=
  (normalize_associated _).squarefree_iff.mpr (value_squarefree F (hc i))

omit [Fintype K] [Fintype ι] [CharP K 2] in
theorem normalized_degree {c : ι → K} (hc : ∀ i, c i ≠ 0) {F : K[X]}
    (hn : 0 < F.natDegree) (i : ι) : (normalized c F i).natDegree = 2*F.natDegree := by
  rw [normalized, natDegree_normalize,value_degree F hn (hc i)]

omit [Fintype K] [CharP K 2] in
theorem stable_divisors {Y Z S : K[X]} {c : ι → K} {M : ι → K[X]}
    (hy : dividesAll (normalized c Y) M) (h : (S * ∏ i, M i) ∣ Z-Y) :
    dividesAll (normalized c Z) M := by
  intro i
  have hd : M i ∣ Z-Y :=
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem M (Finset.mem_univ i)) S).trans h
  have he : M i ∣ value Z (c i) - value Y (c i) := by
    rw [value,value,add_sub_add_right_eq_sub,sq_sub_sq]
    exact dvd_mul_of_dvd_right hd _
  exact (normalize_associated _).dvd_iff_dvd_right.mpr
    ((dvd_iff_dvd_of_dvd_sub he).mpr ((normalize_associated _).dvd_iff_dvd_right.mp (hy i)))

omit [Fintype K] in
theorem reflect_profile {F : K[X]} (hn : 0 < F.natDegree) {c : ι → K}
    (hc : ∀ i, c i ≠ 0) (H : Finset ι) {t : ι → ℕ} (ht : ∀ i ∈ H, t i ≤ 2*F.natDegree) :
    profileB (normalized c F) (high (fun _ => 2*F.natDegree) H t) =
      tupleSign (fun i : H => c i) F * profileB (normalized c F) t := by
  have he := profile_complement (normalized_monic hc F) (H:=H) (t:=t)
    (fun i _ => normalized_squarefree hc F i) (fun i hi => by
      rw [normalized_degree hc hn]; exact ht i hi)
  simp_rw [normalized_degree hc hn,normalized,fun x => mobius_associated (normalize_associated x)] at he
  rw [tupleSign,Finset.prod_coe_sort H (fun i => mobius (value F (c i)))]
  exact he

/-- Unbalanced corner (as in Proposition 3.1) in the quadratic family,
with explicit constants, for all finite fields of characteristic two. -/
theorem unbalanced_corner {F S : K[X]} {D : ℕ} (w : Window F S D)
    {c : ι → K} (hc : ∀ i, c i ≠ 0) {H : Finset ι} (hd : ∑ i ∈ H, (c i)⁻¹ ≠ 0)
    {t : ι → ℕ} (ht : 100*(S.natDegree + ∑ i, t i) ≤ F.natDegree) :
    (Fintype.card K : ℤ)^(F.natDegree/64) *
      |∑ Y ∈ progression F S D, profileB (normalized c Y)
          (high (fun _ => 2*F.natDegree) H t)| ≤
       2*(Fintype.card K:ℤ)^D * 2^(Fintype.card ι * (2*F.natDegree)) := by
  have hy : ∀ Y ∈ progression F S D, Y.natDegree = F.natDegree :=
    fun _ h => (degree_and_lead w.nonzero w.monic.ne_zero w.top h).1
  have hn : 0 < F.natDegree := by have := w.large; omega
  have he : ∀ Y ∈ progression F S D,
      profileB (normalized c Y) (high (fun _ => 2*F.natDegree) H t) =
      tupleSign (fun i : H => c i) Y * profileB (normalized c Y) t := by
    intro Y hY
    rw [← hy Y hY]
    apply reflect_profile (by rwa [hy Y hY]) hc
    intro i _
    have hi : t i ≤ ∑ j, t j := Finset.single_le_sum (f:=t) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    have := hy Y hY
    omega
  rw [Finset.sum_congr rfl he, ← Nat.cast_pow (Fintype.card K) D, ← card_progression F w.monic.ne_zero D]
  refine sieve_bound _ _ (fun Y _ => normalized_monic hc Y) _ _ ?_
    (pow_nonneg (Int.natCast_nonneg _) _) ?_
  · intro Y hY
    simp only [normalized_degree hc (show 0 < Y.natDegree by rwa [hy Y hY]),hy Y hY,
      Finset.sum_const,Finset.card_univ,smul_eq_mul,le_refl]
  · intro M hM
    obtain ⟨hm,hdeg⟩ := choice_props hM
    exact refined_bound w (w.monic.mul hm) (dvd_mul_right _ _)
      (by rwa [w.monic.natDegree_mul hm,hdeg])
      (fun Y => dividesAll (normalized c Y) M) (fun _ _ h => stable_divisors h)
      (fun i => hc i) (by rw [Finset.sum_coe_sort H (fun i => (c i)⁻¹)];exact hd)

end CP20.Quadratic
