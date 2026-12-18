import CP20.QuadraticSigns

/-!
# Closing formula (7) and Corollary 2.3

All results below use the actual field cardinality and the original
quadratic polynomials. The common parameter may live over any extension.
No cancellation estimate or field-size inequality is used.
-/

noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Quadratic
open Parity
attribute [local instance] binaryScalars
variable {K ι : Type} [Field K] [CharP K 2]
variable {L : Type} [Field L] [CharP L 2] [Algebra K L]

/-- The extension may in particular contain the rational parameter t. -/
theorem inverse_space_over [Fintype ι] (c : ι → K) {t : L} (ht : t ≠ 0) :
    relations (fun _ => 2) (fun i => t / (algebraMap K L (c i))) =
      LinearMap.ker (columns (fun i => (c i)⁻¹)) := by
  ext x
  rw [relation_iff _ ht,mem_ker_iff]
  simp only [← map_inv₀, ← map_sum, map_eq_zero_iff _ (algebraMap K L).injective]

variable [Fintype K]

/-- Formula (7), in the multiplicative form used by the inherited file.
The identity itself does not require a lower bound on q. -/
theorem triple_identity {F : K[X]} (hn : 0 < F.natDegree) {f : ℕ} (hq : Fintype.card K = 2^f)
    {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hr : a⁻¹ + b⁻¹ + c⁻¹ = 0) :
    mobius (value F a) * mobius (value F b) * mobius (value F c) =
      predicted f F.natDegree := by
  let v : Fin 3 → K := ![a,b,c]
  have hv : ∀ i, v i ≠ 0 := by intro i; fin_cases i <;> simp [v,ha,hb,hc]
  have he : ∑ i, (v i)⁻¹ = 0 := by simpa [Fin.sum_univ_succ,v,add_assoc] using hr
  have ht := products hn hq hv Finset.univ he
  have hp : predicted f F.natDegree ^ 3 = predicted f F.natDegree := by
    unfold predicted; split <;> decide
  simpa [Fin.prod_univ_succ, v, mul_assoc,hp] using ht

theorem formula_seven {F : K[X]} (hn : 0 < F.natDegree) {f : ℕ} (hq : Fintype.card K = 2^f)
    {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hr : a⁻¹ + b⁻¹ + c⁻¹ = 0) :
    mobius (value F a) * mobius (value F b) * mobius (value F c) =
      (-1 : ℤ) ^ (f * (F.natDegree / 2)) :=
  (triple_identity hn hq ha hb hc hr).trans (predicted_pow _ _)

theorem no_triple {F : K[X]} (hn : 0 < F.natDegree) {f : ℕ} (hq : Fintype.card K = 2^f)
    {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hr : a⁻¹ + b⁻¹ + c⁻¹ = 0)
    (h : f % 2 = 0 ∨ F.natDegree % 4 = 0 ∨ F.natDegree % 4 = 1) :
    ¬(Irreducible (value F a) ∧ Irreducible (value F b) ∧ Irreducible (value F c)) := by
  rintro ⟨ia,ib,ic⟩
  exact tripleExcluded (triple_identity hn hq ha hb hc hr) h
    ⟨mobius_irreducible ia,mobius_irreducible ib,mobius_irreducible ic⟩

/-- Corollary 2.3, including the criterion by affine hyperplanes.
The input sign law in correction_given_products is now eliminated. -/
theorem corollary_two_three [Fintype ι] {F : K[X]} (hn : 0 < F.natDegree)
    {f : ℕ} (hq : Fintype.card K = 2^f) {c : ι → K} (hc : ∀ i, c i ≠ 0)
    {t : L} (ht : t ≠ 0) :
    correction (relations (fun _ => 2) (fun i => t / (algebraMap K L (c i))))
      (fun i => mobius (value F (c i))) =
      if Odd (f * (F.natDegree/2)) ∨ InAffineHyperplane (fun i => (c i)⁻¹) then
        (2 : ℤ) ^ (Fintype.card ι -
          Module.finrank B (Submodule.span B (Set.range (fun i => (c i)⁻¹))))
      else 0 := by
  rw [inverse_space_over c ht]
  exact correction_given_products F f hc (products hn hq hc)

theorem no_tuple [Fintype ι] {F : K[X]} (hn : 0 < F.natDegree)
    {f : ℕ} (hq : Fintype.card K = 2^f) {c : ι → K} (hc : ∀ i, c i ≠ 0)
    (he : ¬Odd (f * (F.natDegree / 2))) (hh : ¬InAffineHyperplane (fun i => (c i)⁻¹)) :
    ¬∀ i, Irreducible (value F (c i)) := by
  intro hp
  have h := correction_given_products F f hc (products hn hq hc)
  rw [ite_eq_right (not_or.mpr ⟨he,hh⟩), correction_of_prime _ (fun i => value F (c i)) hp] at h
  exact pow_ne_zero _ (show (2 : ℤ) ≠ 0 by decide) h

end CP20.Quadratic
