import CP20.UniversePlaces

/-!
# Exact short-profile averages (§11)

No long-profile cancellation, asymptotics or analytic continuation is
assumed. At total degree J≤D all terms appearing in the product admit
an exact CRT evaluation.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Euler
open Classes Divisor Fixed
variable {K ι : Type} [Field K] [Fintype K] [Fintype ι]

def term (Q : ι → K[X][X]) (A : ι → Finset K[X]) : ℚ :=
  ∏ i, ∏ P ∈ A i, (-(nu (Q i) P : ℚ)) / (Fintype.card K:ℚ)^P.natDegree

def coefficient (Q : ι → K[X][X]) (U : Finset K[X]) (t : ι → ℕ) : ℚ :=
  ∑ A ∈ configs U t, term Q A

theorem term_factor {Q : ι → K[X][X]} {A : ι → Finset K[X]} {t : ι → ℕ}
    (ha : ∀ i, weight (A i) = t i) :
    term Q A =
      (sign A:ℚ) * (∏ i, ∏ P ∈ A i, (nu (Q i) P:ℚ)) / (Fintype.card K:ℚ)^(∑ i, t i) := by
  have hh (i : ι) : ∏ P ∈ A i, (-(nu (Q i) P:ℚ)) / (Fintype.card K:ℚ)^P.natDegree =
      (-1:ℚ)^(A i).card * (∏ P ∈ A i, (nu (Q i) P:ℚ)) / (Fintype.card K:ℚ)^(t i) := by
    rw [Finset.prod_div_distrib,Finset.prod_neg,Finset.prod_pow_eq_pow_sum,← ha i]
    rfl
  unfold term sign
  simp only [hh,Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem slot_term {F S : K[X]} {D : ℕ} (hs : S.Monic) (Q : ι → K[X][X])
    {t : ι → ℕ} (ht : (∑ i, t i) ≤ D) {A : ι → Finset K[X]}
    (ha : A ∈ configs (places S D) t) :
    (∑ Y ∈ progression F S D, if accepts Q A Y then (sign A:ℚ) else 0) =
      (Fintype.card K:ℚ)^D * term Q A := by
  obtain ⟨hu,hd⟩ := Finset.mem_filter.mp ha
  have hw := mem_selections.mp hu
  have he : (∑ i, weight (A i)) = ∑ i, t i :=
    Finset.sum_congr rfl fun i _ => (hw i).2
  have hn := slot_count (F:=F) hs Q hd (fun i => (hw i).1) (he.le.trans ht)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,hn,he,term_factor (fun i => (hw i).2)]
  simp only [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow]
  have hq : (Fintype.card K:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpow : (Fintype.card K:ℚ)^D = (Fintype.card K:ℚ)^(D-∑ i, t i) *
      (Fintype.card K:ℚ)^(∑ i, t i) := by rw [← pow_add,Nat.sub_add_cancel ht]
  rw [hpow]
  field_simp

theorem short_average {F S : K[X]} {D : ℕ} (hs : S.Monic) {Q : ι → K[X][X]}
    (hp : PairCover S Q) (hd : ∀ i, 0 < (Q i).natDegree)
    (ha : IsCoprime S ((∏ i, Q i).eval F))
    (hy : ∀ Y ∈ progression F S D, ∀ i, (Q i).eval Y ≠ 0)
    {t : ι → ℕ} (ht : (∑ i, t i) ≤ D) :
    (∑ Y ∈ progression F S D, (profileB (yvals Q Y) t:ℚ)) / (Fintype.card K:ℚ)^D =
      coefficient Q (places S D) t := by
  have hu (i : ι) : t i ≤ D :=
    (Finset.single_le_sum (f:=t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ht
  have he : ∀ Y ∈ progression F S D, (profileB (yvals Q Y) t:ℚ) =
      ∑ A ∈ configs (places S D) t, if accepts Q A Y then (sign A:ℚ) else 0 := by
    intro Y hY
    have hx := (eval_coprime_iff (∏ i, Q i) ((mem_class_iff hs.ne_zero).mp hY).1).mpr ha
    have hh := adm_each hx
    rw [profile_configs (hy Y hY) hh (pairwise_eval hd hp hh) hu]
    simp only [Int.cast_sum,Int.cast_ite,Int.cast_zero]
  have hq : (Fintype.card K:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_congr rfl he,Finset.sum_comm,div_eq_iff (pow_ne_zero _ hq),mul_comm,
    coefficient,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ h => slot_term hs Q ht h

theorem short_profile {F S : K[X]} {D : ℕ} (hs : S.Monic) {Q : ι → K[X][X]}
    (hp : PairCover S Q) (hd : ∀ i, 0 < (Q i).natDegree)
    (ha : IsCoprime S ((∏ i, Q i).eval F)) (hn : 0 < F.natDegree)
    (h : ∀ i, ∀ j < (Q i).natDegree, ((Q i).coeff j).natDegree < F.natDegree)
    (hw : S.natDegree+D ≤ F.natDegree) {t : ι → ℕ} (ht : (∑ i, t i) ≤ D) :
    (∑ Y ∈ progression F S D, (profileB (yvals Q Y) t:ℚ)) / (Fintype.card K:ℚ)^D =
      coefficient Q (places S D) t := by
  refine short_average hs hp hd ha ?_ ht
  intro Y hY i
  have hf : F ≠ 0 := fun he => by rw [he,natDegree_zero] at hn;omega
  have hy := (degree_and_lead hf hs.ne_zero hw hY).1
  have he := (degree_eval (hd i) (show 0 < Y.natDegree by omega) (by rw [hy];exact h i)).1
  have hh := Nat.mul_pos (hd i) (show 0 < Y.natDegree by omega)
  intro hz
  rw [hz,natDegree_zero] at he
  omega

end CP20.Euler
