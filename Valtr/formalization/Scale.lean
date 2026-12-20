import Normalize
import Mathlib.Analysis.SpecialFunctions.Pow.Real
noncomputable section
open FX014.Normalize
namespace FX014.Scale

def shrink (δ : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun p := (p.1/δ,p.2/δ)
  map_add' p q := by apply Prod.ext <;> dsimp <;> ring
  map_smul' a p := by apply Prod.ext <;> dsimp <;> ring

theorem shrink_sq (δ : ℝ) (p q : Plane) :
    sqdist (shrink δ p) (shrink δ q) = sqdist p q / δ^2 := by
  change (p.1/δ-q.1/δ)^2 + (p.2/δ-q.2/δ)^2 = _
  rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div]
  rfl

theorem transfer {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → Plane)
    (δ M : ℝ) (hδ : 0 < δ) (hM : δ ≤ M)
    (sep : ∀ i k, i ≠ k → δ^2 ≤ sqdist (p i) (p k))
    (diam : ∀ i k, sqdist (p i) (p k) ≤ M^2)
    (normalized : ∀ (q : ι → Plane) (D : ℝ), 1 ≤ D →
      (∀ i k, i ≠ k → 1 ≤ sqdist (q i) (q k)) →
      (∀ i k, sqdist (q i) (q k) ≤ D^2) →
      ∃ S : Finset ι, ((Fintype.card ι : ℝ)/D)^((2:ℝ)/3)/(5*262144) ≤ (S.card:ℝ) ∧
        ConvexIndependent ℝ (fun i : S => q i)) :
    ∃ S : Finset ι, ((Fintype.card ι : ℝ)*δ/M)^((2:ℝ)/3)/1310720 ≤ (S.card:ℝ) ∧
      ConvexIndependent ℝ (fun i : S => p i) := by
  have hδ2 : 0 < δ^2 := by positivity
  have hdim : 1 ≤ M/δ := (one_le_div hδ).mpr hM
  obtain ⟨S,hcard,hconv⟩ := normalized (fun i => shrink δ (p i)) (M/δ) hdim
    (by intro i k hik; rw [shrink_sq]; exact (one_le_div hδ2).mpr (sep i k hik))
    (by intro i k; rw [shrink_sq,div_pow]; exact div_le_div_of_nonneg_right (diam i k) hδ2.le)
  have eqn : (Fintype.card ι : ℝ)/(M/δ) = (Fintype.card ι : ℝ)*δ/M := by
    rw [div_div_eq_mul_div]
  rw [eqn] at hcard
  refine ⟨S,?_,convex_pullback (shrink δ).toAffineMap (fun i : S => p i) hconv⟩
  norm_num at hcard ⊢
  exact hcard

def euclidean (p q : Plane) := Real.sqrt (sqdist p q)

theorem euclidean_sq (p q : Plane) : euclidean p q ^ 2 = sqdist p q :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

#print axioms transfer
end FX014.Scale
