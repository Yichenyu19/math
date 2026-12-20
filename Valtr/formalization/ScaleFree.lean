import Valtr
import Scale
noncomputable section
open FX014.Normalize FX014.Scale
namespace FX014.Valtr

/-- Spread bound in the original units: no rotation, normalization, or
distinct-projection hypothesis is required of the physical input. -/
theorem scale_free {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → Plane)
    (δ M : ℝ) (hδ : 0 < δ) (hM : δ ≤ M)
    (sep : ∀ i k, i ≠ k → δ^2 ≤ sqdist (p i) (p k))
    (diam : ∀ i k, sqdist (p i) (p k) ≤ M^2) :
    ∃ S : Finset ι, ((Fintype.card ι : ℝ)*δ/M)^((2:ℝ)/3)/1310720 ≤ (S.card:ℝ) ∧
      ConvexIndependent ℝ (fun i : S => p i) :=
  FX014.Scale.transfer p δ M hδ hM sep diam normalized

theorem in_euclidean_distances {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → Plane)
    (δ M : ℝ) (hδ : 0 < δ) (hM : δ ≤ M)
    (sep : ∀ i k, i ≠ k → δ ≤ euclidean (p i) (p k))
    (diam : ∀ i k, euclidean (p i) (p k) ≤ M) :
    ∃ S : Finset ι, ((Fintype.card ι : ℝ)*δ/M)^((2:ℝ)/3)/1310720 ≤ (S.card:ℝ) ∧
      ConvexIndependent ℝ (fun i : S => p i) := by
  apply scale_free p δ M hδ hM
  · intro i k hne
    rw [← euclidean_sq]
    exact pow_le_pow_left₀ hδ.le (sep i k hne) 2
  · intro i k
    rw [← euclidean_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (diam i k) 2

#print axioms scale_free
#print axioms in_euclidean_distances
end FX014.Valtr
