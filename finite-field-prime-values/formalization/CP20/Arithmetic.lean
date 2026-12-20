import CP20.Matroid
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Polynomial Möbius signs and admissible classes

Here the finite binary calculation is applied to actual polynomials.
The hypotheses about squarefreeness and constancy are explicit: they are
not input as a cancellation or counting result. For the specific quadratic
family squarefreeness is proved directly, without a size bound on the field.
-/

noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid
namespace CP20

variable {K : Type} [Field K]

/-- The value is zero also at zero and ignores constant-unit factors. -/
def mobius (P : K[X]) : ℤ :=
  if Squarefree P then (-1) ^ (normalizedFactors P).card else 0

theorem mobius_of_not_squarefree {P : K[X]} (h : ¬Squarefree P) : mobius P = 0 :=
  ite_eq_right h

@[simp] theorem mobius_zero : mobius (0 : K[X]) = 0 :=
  mobius_of_not_squarefree not_squarefree_zero

theorem mobius_associated {P Q : K[X]} (h : Associated P Q) : mobius P = mobius Q := by
  simp only [mobius, h.squarefree_iff, h.normalizedFactors_eq]

theorem mobius_unit {P : K[X]} (h : IsUnit P) : mobius P = 1 := by
  rw [mobius_associated (associated_one_iff_isUnit.mpr h)]
  simp [mobius]

theorem mobius_irreducible {P : K[X]} (h : Irreducible P) : mobius P = -1 := by
  simp [mobius,h.squarefree,normalizedFactors_irreducible h]

theorem mobius_sq {P : K[X]} (h : Squarefree P) : mobius P ^ 2 = 1 := by
  rw [mobius,ite_eq_left h,← pow_mul,mul_comm,pow_mul,neg_one_sq,one_pow]

theorem mobius_mul {P Q : K[X]} (h : Squarefree (P * Q)) :
    mobius (P * Q) = mobius P * mobius Q := by
  have hp : Squarefree P := h.squarefree_of_dvd (dvd_mul_right _ _)
  have hq : Squarefree Q := h.squarefree_of_dvd (dvd_mul_left _ _)
  simp [mobius,h,hp,hq,normalizedFactors_mul hp.ne_zero hq.ne_zero, pow_add]

/-- The actual polynomial Q_i(T,F), not its square-root transform. -/
def value (F : K[X]) (c : K) := F ^ 2 + C (c ^ 2) * X

theorem value_degree (F : K[X]) (hn : 0 < F.natDegree) {c : K} (hc : c ≠ 0) :
    (value F c).natDegree = 2 * F.natDegree := by
  rw [value, natDegree_add_eq_left_of_natDegree_lt, natDegree_pow]
  rw [natDegree_C_mul_X _ (pow_ne_zero 2 hc), natDegree_pow]
  omega

section CharTwo
variable [CharP K 2]

theorem value_derivative (F : K[X]) (c : K) :
    derivative (value F c) = C (c ^ 2) := by
  rw [value,derivative_add,derivative_C_mul_X,derivative_pow,CharP.cast_eq_zero K 2]
  simp

theorem value_separable (F : K[X]) {c : K} (hc : c ≠ 0) : (value F c).Separable := by
  rw [separable_def, value_derivative]
  refine ⟨0, C (c ^ 2)⁻¹, ?_⟩
  rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ (pow_ne_zero 2 hc), map_one]

theorem value_squarefree (F : K[X]) {c : K} (hc : c ≠ 0) : Squarefree (value F c) :=
  (value_separable F hc).squarefree

theorem value_sign (F : K[X]) {c : K} (hc : c ≠ 0) :
    mobius (value F c) = 1 ∨ mobius (value F c) = -1 :=
  sq_eq_one_iff.mp (mobius_sq (value_squarefree F hc))

end CharTwo

namespace Parity
variable {ι A U V : Type} [Fintype ι] [AddCommGroup V] [Module B V]

theorem valid_of_squarefree {R : Submodule B (ι → B)} {P : ι → K[X]}
    (h : ∀ x ∈ R, ∀ i ∈ supp x, Squarefree (P i)) :
    Valid R (fun i => mobius (P i)) :=
  fun x hx i hi => mobius_sq (h x hx i hi)

theorem valid_admissible {e : ι → ℕ} {v : ι → V} {P : ι → K[X]}
    (h : ∀ i, e i ≠ 1 → Squarefree (P i)) :
    Valid (relations e v) (fun i => mobius (P i)) :=
  valid_inseparable e v _ (fun i hi => mobius_sq (h i hi))

theorem correction_of_prime (R : Submodule B (ι → B)) (P : ι → K[X])
    (hp : ∀ i, Irreducible (P i)) :
    correction R (fun i => mobius (P i)) = (2 : ℤ) ^ Module.finrank B R := by
  rw [correction_eq (valid_of_squarefree (fun _ _ i _ => (hp i).squarefree)), ite_eq_left]
  intro x _
  simp [epsilon, fun i => mobius_irreducible (hp i)]

theorem correction_nonneg {R : Submodule B (ι → B)} {μ : ι → ℤ} (h : Valid R μ) :
    0 ≤ correction R μ := by
  rw [correction_eq h]
  split
  · exact pow_nonneg (by decide) _
  · exact le_rfl

/-- Constancy of relation products is enough. Individual values may vary. -/
theorem correction_congr {R : Submodule B (ι → B)} {μ ν : ι → ℤ}
    (h : ∀ x ∈ R, epsilon μ x = epsilon ν x) : correction R μ = correction R ν := by
  apply congrArg List.sum
  exact congrArg (fun f : R → ℤ => (vectors R).map f)
    (funext fun x => by simp only [weight, h _ x.property])

variable [Fintype A]

/-- Uniform mean over admissible classes, after computing the full correction
within each class. A representative suffices when the relation products agree. -/
def classMean (R : Submodule B (ι → B)) (μ : A → ι → ℤ) : ℚ :=
  ((∑ a, correction R (μ a) : ℤ) : ℚ) / (Fintype.card A : ℚ)

theorem classMean_zero_iff [Nonempty A] {R : Submodule B (ι → B)} {μ : A → ι → ℤ}
    (hv : ∀ a, Valid R (μ a)) :
    classMean R μ = 0 ↔ ∀ a, correction R (μ a) = 0 := by
  have hcard : (Fintype.card A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [classMean, div_eq_zero_iff, or_iff_left hcard, Int.cast_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun a _ => correction_nonneg (hv a))]
  simp

/-- Exact obstruction, not an inference from an asymptotic with zero leading term.
`cover` only needs a class for inputs where every specialization is irreducible. -/
theorem no_prime_of_zero_mean [Nonempty A] {R : Submodule B (ι → B)}
    {μ : A → ι → ℤ} {P : U → ι → K[X]} (hv : ∀ a, Valid R (μ a))
    (cover : ∀ u, (∀ i, Irreducible (P u i)) → ∃ a, ∀ x ∈ R,
      epsilon (μ a) x = epsilon (fun i => mobius (P u i)) x)
    (hz : classMean R μ = 0) : ¬∃ u, ∀ i, Irreducible (P u i) := by
  rintro ⟨u,hu⟩
  obtain ⟨a,ha⟩ := cover u hu
  have h := (classMean_zero_iff hv).mp hz a
  rw [correction_congr ha, correction_of_prime _ _ hu] at h
  exact (pow_ne_zero _ (show (2 : ℤ) ≠ 0 by decide)) h

/-- A uniform refinement does not change the parity factor. No coprimality or
CRT fact is hidden here: the equal fibre count is a separate arithmetic task. -/
theorem classMean_refinement {A' : Type} [Fintype A'] [Nonempty A]
    [DecidableEq A] {R : Submodule B (ι → B)}
    {μ : A → ι → ℤ} {ν : A' → ι → ℤ} (π : A' → A)
    {m : ℕ} (hm : 0 < m)
    (hπ : ∀ a, (Finset.univ.filter (fun b => π b = a)).card = m)
    (hc : ∀ b, ∀ x ∈ R, epsilon (ν b) x = epsilon (μ (π b)) x) :
    classMean R ν = classMean R μ := by
  have hsize : Fintype.card A' = Fintype.card A * m := by
    simpa [hπ] using (Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ) (t := Finset.univ) (f := π) (by intro b _; simp))
  have hsum : ∑ b, correction R (ν b) = (m : ℤ) * ∑ a, correction R (μ a) := by
    rw [← Finset.sum_fiberwise Finset.univ π (fun b => correction R (ν b)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc
      _ = ∑ _b ∈ Finset.univ.filter (fun b => π b = a), correction R (μ a) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [correction_congr (hc b), (Finset.mem_filter.mp hb).2]
      _ = _ := by rw [Finset.sum_const, hπ a, nsmul_eq_mul]
  have hne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [classMean, classMean, hsize, hsum, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    mul_comm (Fintype.card A : ℚ), mul_div_mul_left _ _ hne]

end Parity

namespace Quadratic
open Parity
variable [CharP K 2] {ι : Type} [Fintype ι]

local instance binaryScalars (L : Type) [Field L] [CharP L 2] : Algebra B L :=
  ZMod.algebra L 2

/-- In this family the trace column is the common parameter times the
inverse constant. Multiplying by the common nonzero parameter changes no
relation. This also works in the rational function field. -/
theorem relation_iff (c : ι → K) {t : K} (ht : t ≠ 0) (x : ι → B) :
    x ∈ relations (fun _ => 2) (fun i => t / c i) ↔
      ∑ i ∈ supp x, (c i)⁻¹ = 0 := by
  rw [all_quadratic, mem_ker_iff]
  simp only [div_eq_mul_inv, ← Finset.mul_sum, mul_eq_zero, or_iff_right ht]

theorem inverse_space (c : ι → K) {t : K} (ht : t ≠ 0) :
    relations (fun _ => 2) (fun i => t / c i) =
      LinearMap.ker (columns (fun i => (c i)⁻¹)) := by
  ext x
  rw [relation_iff c ht, mem_ker_iff]

theorem valid (F : K[X]) {c : ι → K} (hc : ∀ i, c i ≠ 0) (R : Submodule B (ι → B)) :
    Valid R (fun i => mobius (value F (c i))) :=
  valid_of_squarefree (fun _ _ i _ => value_squarefree F (hc i))

/-- No repeated or zero sign assumptions needed. The remaining premise is the
polynomial product law; it is *not* asserted here. -/
theorem correction_given_products (F : K[X]) (f : ℕ) {c : ι → K} (hc : ∀ i, c i ≠ 0)
    (law : ∀ H : Finset ι, ∑ i ∈ H, (c i)⁻¹ = 0 →
      (∏ i ∈ H, mobius (value F (c i))) = predicted f F.natDegree ^ H.card) :
    correction (LinearMap.ker (columns (fun i => (c i)⁻¹)))
      (fun i => mobius (value F (c i))) =
      if Odd (f * (F.natDegree / 2)) ∨ InAffineHyperplane (fun i => (c i)⁻¹) then
        (2 : ℤ) ^ (Fintype.card ι -
          Module.finrank B (Submodule.span B (Set.range (fun i => (c i)⁻¹))))
      else 0 := by
  rw [← even_iff_hyperplane]
  exact correction_of_law _ _ f _ (valid F hc _) fun x hx =>
    law _ ((mem_ker_iff _ x).mp hx)

end Quadratic
end CP20
