import CP20.EulerPolynomial

/-!
# Balanced-corner identity before analytic extension (§11)

The only sign premise is constancy of the single product on the high
set. Squarefreeness, coprimality, and the short coefficients are proved
from the actual specializations and the fixed algebraic bad places.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Euler
open Classes Divisor Fixed
variable {K ι : Type} [Field K] [Fintype K] [Fintype ι]

def sizes (Q : ι → K[X][X]) (n : ℕ) (i : ι) :=
  (Q i).natDegree*n + (Q i).leadingCoeff.natDegree

omit [Fintype ι] in
theorem yvals_props {F S Y : K[X]} {D : ℕ} (hs : S.Monic) {Q : ι → K[X][X]}
    (hd : ∀ i, 0 < (Q i).natDegree) (hn : 0 < F.natDegree)
    (h : ∀ i, ∀ j < (Q i).natDegree, ((Q i).coeff j).natDegree < F.natDegree)
    (hw : S.natDegree+D ≤ F.natDegree) (hy : Y ∈ progression F S D) (i : ι) :
    (yvals Q Y i).Monic ∧ (yvals Q Y i).natDegree = sizes Q F.natDegree i ∧
      F.natDegree ≤ sizes Q F.natDegree i := by
  have hf : F ≠ 0 := fun he => by rw [he,natDegree_zero] at hn;omega
  have he := (degree_and_lead hf hs.ne_zero hw hy).1
  have hk := (degree_eval (hd i) (show 0 < Y.natDegree by omega) (by rw [he];exact h i)).1
  rw [he] at hk
  have ht : F.natDegree ≤ sizes Q F.natDegree i :=
    (Nat.le_mul_of_pos_left _ (hd i)).trans (Nat.le_add_right _ _)
  have hd' : ((Q i).eval Y).natDegree = sizes Q F.natDegree i := hk
  exact ⟨monic_normalize (fun e => by rw [e,natDegree_zero] at hd';omega),
    natDegree_normalize.trans hd',ht⟩

theorem balanced_euler {p : ℕ} [Fact p.Prime] [CharP K p] {F S : K[X]} {D L : ℕ}
    {Q : ι → K[X][X]} {r : ∀ i, Core p (Q i)} (hs : Good r S)
    (hd : ∀ i, 0 < (Q i).natDegree)
    (ha : IsCoprime S ((∏ i, Q i).eval F)) (hn : 0 < F.natDegree)
    (h : ∀ i, ∀ j < (Q i).natDegree, ((Q i).coeff j).natDegree < F.natDegree)
    (hw : S.natDegree+D ≤ F.natDegree) {t : ι → ℕ}
    (ht : (∑ i, t i) ≤ D) (hl : (∑ i, t i) ≤ L)
    {H : Finset ι} (hh : ∀ i ∈ H, p^(r i).height ≠ 1)
    {e : ℤ} (he : ∀ Y ∈ progression F S D, (∏ i ∈ H, signs Q Y i) = e) :
    (∑ Y ∈ progression F S D,
      (profileB (yvals Q Y) (high (sizes Q F.natDegree) H t):ℚ)) / (Fintype.card K:ℚ)^D =
      (e:ℚ) * (eulerPolynomial Q (places S L)).coeff (exponent t) := by
  have hf : ∀ Y ∈ progression F S D, (profileB (yvals Q Y)
      (high (sizes Q F.natDegree) H t):ℚ) = (e:ℚ) * (profileB (yvals Q Y) t:ℚ) := by
    intro Y hY
    have hp := yvals_props hs.1 hd hn h hw hY
    have haY := (eval_coprime_iff (∏ i, Q i) ((mem_class_iff hs.1.ne_zero).mp hY).1).mpr ha
    have hsq : ∀ i ∈ H, Squarefree (yvals Q Y i) := fun i hi =>
      (normalize_associated _).squarefree_iff.mpr (hs.simple haY (hh i hi))
    have hu : ∀ i ∈ H, t i ≤ (yvals Q Y i).natDegree := by
      intro i _
      have hi := (Finset.single_le_sum (f:=t) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans ht
      obtain ⟨_,h1,h2⟩ := hp i
      omega
    have hh' := profile_complement (fun i => (hp i).1) hsq hu
    simp_rw [fun i => (hp i).2.1] at hh'
    have hm : (∏ i ∈ H, mobius (yvals Q Y i)) = e :=
      (Finset.prod_congr rfl (fun i _ => mobius_associated
        (normalize_associated ((Q i).eval Y)))).trans (he Y hY)
    rw [hh',hm,Int.cast_mul]
  rw [Finset.sum_congr rfl hf,← Finset.mul_sum,mul_div_assoc,
    short_euler hs.1 hs.2.1 hd ha hn h hw ht hl]

end CP20.Euler
