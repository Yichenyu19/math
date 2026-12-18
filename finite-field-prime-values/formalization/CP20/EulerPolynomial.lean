import CP20.FiniteEuler
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Exact Euler coefficient identity (§11, before the analytic step)

The right side is a coefficient of an actual multivariate polynomial
over the rationals. The cutoff can be increased arbitrarily once it
reaches the total degree of the profile.
-/
noncomputable section
open scoped Classical
namespace CP20.Euler
open Classes Divisor Fixed MvPolynomial
variable {K ι : Type} [Field K] [Fintype K] [Fintype ι]

def eulerPolynomial (Q : ι → Polynomial (Polynomial K)) (U : Finset (Polynomial K)) :
    MvPolynomial ι ℚ :=
  ∏ P ∈ U, (1 - ∑ i, C ((nu (Q i) P:ℚ)/(Fintype.card K:ℚ)^P.natDegree) * X i ^ P.natDegree)

def exponent (t : ι → ℕ) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm t

theorem polynomial_expansion (Q : ι → Polynomial (Polynomial K)) (U : Finset (Polynomial K)) :
    eulerPolynomial Q U = ∑ A ∈ allConfigs U ι,
      monomial (exponent (fun i => weight (A i))) (term Q A) := by
  let w := fun i P => C ((-(nu (Q i) P:ℚ))/(Fintype.card K:ℚ)^P.natDegree) * X i ^ P.natDegree
  have he : eulerPolynomial Q U = ∏ P ∈ U, (1 + ∑ i, w i P) := by
    simp only [eulerPolynomial,w,neg_div,map_neg,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
  rw [he,finite_product]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [w,term,exponent,Finsupp.equivFunOnFinite_symm_apply_apply,weight,
    Finset.prod_mul_distrib,map_prod,Finset.prod_pow_eq_pow_sum]

omit [Fintype K] in
theorem configs_eq (U : Finset (Polynomial K)) (t : ι → ℕ) :
    configs U t = (allConfigs U ι).filter
      (fun A => exponent (fun i => weight (A i)) = exponent t) := by
  ext A
  rw [configs,Finset.mem_filter,mem_selections,Finset.mem_filter,mem_allConfigs,exponent,exponent,
    Equiv.apply_eq_iff_eq,funext_iff,forall_and]
  tauto

theorem polynomial_coeff (Q : ι → Polynomial (Polynomial K)) (U : Finset (Polynomial K))
    (t : ι → ℕ) :
    (eulerPolynomial Q U).coeff (exponent t) = coefficient Q U t := by
  rw [polynomial_expansion,coeff_sum,coefficient,configs_eq,Finset.sum_filter]
  exact Finset.sum_congr rfl fun A _ => coeff_monomial _ _ _

theorem configs_stable (S : Polynomial K) {t : ι → ℕ} {D L : ℕ}
    (hd : (∑ i, t i) ≤ D) (hl : (∑ i, t i) ≤ L) :
    configs (places S D) t = configs (places S L) t := by
  have hh {a b : ℕ} (hb : (∑ i, t i) ≤ b) :
      configs (places S a) t ⊆ configs (places S b) t := by
    intro A hA
    obtain ⟨hu,hs⟩ := Finset.mem_filter.mp hA
    refine Finset.mem_filter.mpr ⟨mem_selections.mpr fun i => ?_,hs⟩
    obtain ⟨hp,hw⟩ := mem_selections.mp hu i
    refine ⟨fun P hP => ?_,hw⟩
    obtain ⟨hm,hi,hn,_⟩ := mem_places.mp (hp hP)
    have h1 : P.natDegree ≤ weight (A i) :=
      Finset.single_le_sum (f:=Polynomial.natDegree) (fun _ _ => Nat.zero_le _) hP
    have h2 : t i ≤ ∑ j, t j :=
      Finset.single_le_sum (f:=t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact mem_places.mpr ⟨hm,hi,hn,by omega⟩
  exact Finset.Subset.antisymm (hh hl) (hh hd)

theorem short_euler {F S : Polynomial K} {D L : ℕ} (hs : S.Monic)
    {Q : ι → Polynomial (Polynomial K)} (hp : PairCover S Q)
    (hd : ∀ i, 0 < (Q i).natDegree)
    (ha : IsCoprime S ((∏ i, Q i).eval F)) (hn : 0 < F.natDegree)
    (h : ∀ i, ∀ j < (Q i).natDegree, ((Q i).coeff j).natDegree < F.natDegree)
    (hw : S.natDegree+D ≤ F.natDegree) {t : ι → ℕ}
    (ht : (∑ i, t i) ≤ D) (hl : (∑ i, t i) ≤ L) :
    (∑ Y ∈ progression F S D, (profileB (yvals Q Y) t:ℚ)) / (Fintype.card K:ℚ)^D =
      (eulerPolynomial Q (places S L)).coeff (exponent t) := by
  rw [short_profile hs hp hd ha hn h hw ht,polynomial_coeff,coefficient,coefficient,
    configs_stable S ht hl]

end CP20.Euler
