import GreavesPacketPartition

open MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace GreavesSupport

def dividedKernel (K : (n : ℕ) → (Fin n → ℝ) → ℝ) (n : ℕ)
    (S : Finset (Fin n)) (ω : Fin n → ℝ) : ℝ :=
  K S.card (packetPartition S ω).1

def packetDifference (K : (n : ℕ) → (Fin n → ℝ) → ℝ) (n : ℕ)
    (ω : Fin n → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin n)).powerset,
    (-1 : ℝ) ^ (n-S.card) * dividedKernel K n S ω

def splitTest (K : (n : ℕ) → (Fin n → ℝ) → ℝ) (φ : ℝ → ℝ) {n : ℕ}
    (S : Finset (Fin n)) (z : (Fin S.card → ℝ) × (Fin Sᶜ.card → ℝ)) : ℝ :=
  φ ((∑ i, z.1 i) + (∑ i, z.2 i)) * K S.card z.1

/-- At each degree, deconvolution tested against a function of the radial
size is exactly the integral of the alternating primitive. -/
theorem integral_packetDifference
    (ν : Measure ℝ) [SigmaFinite ν]
    (K : (n : ℕ) → (Fin n → ℝ) → ℝ) (φ : ℝ → ℝ) (n : ℕ)
    (hInt : ∀ S : Finset (Fin n), Integrable (splitTest K φ S)
      ((Measure.pi (fun _ => ν)).prod (Measure.pi (fun _ => ν)))) :
    (∑ S ∈ (univ : Finset (Fin n)).powerset,
      (-1 : ℝ) ^ (n-S.card) *
        (∫ x : Fin S.card → ℝ, ∫ y : Fin Sᶜ.card → ℝ, splitTest K φ S (x,y)
          ∂Measure.pi (fun _ => ν) ∂Measure.pi (fun _ => ν))) =
      ∫ ω : Fin n → ℝ, φ (∑ i, ω i) * packetDifference K n ω
        ∂Measure.pi (fun _ => ν) := by
  have hSplit (S : Finset (Fin n)) (ω : Fin n → ℝ) :
      splitTest K φ S (packetPartition S ω) =
        φ (∑ i, ω i) * dividedKernel K n S ω := by
    unfold dividedKernel splitTest
    rw [← packetPartition_add S ω]
  let f : Finset (Fin n) → (Fin n → ℝ) → ℝ :=
    fun S ω => (-1 : ℝ) ^ (n-S.card) * splitTest K φ S (packetPartition S ω)
  have hfi : ∀ S ∈ (univ : Finset (Fin n)).powerset,
      Integrable (f S) (Measure.pi (fun _ => ν)) := by
    intro S _
    exact ((packetPartition_preserves S ν).integrable_comp_of_integrable (hInt S)).const_mul _
  calc
    _ = ∑ S ∈ (univ : Finset (Fin n)).powerset,
        ∫ ω, f S ω ∂Measure.pi (fun _ => ν) := by
      apply sum_congr rfl
      intro S _
      simp only [f, integral_const_mul, integral_packetPartition S ν _ (hInt S)]
    _ = ∫ ω, (∑ S ∈ (univ : Finset (Fin n)).powerset, f S ω)
        ∂Measure.pi (fun _ => ν) := (integral_finsetSum _ hfi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ω
      simp only [f, packetDifference, hSplit, mul_sum]
      apply sum_congr rfl
      intro S _
      ring

/-- Above the primitive's radial level the degreewise reverse convolution
vanishes. No positivity or any regularity of the cutoff is needed, and the
level hypothesis can be almost-everywhere. -/
theorem damped_reverse_convolution_order_support
    (ν : Measure ℝ) [SigmaFinite ν]
    (K : (n : ℕ) → (Fin n → ℝ) → ℝ) (φ : ℝ → ℝ) (n : ℕ) (b : ℝ)
    (hInt : ∀ S : Finset (Fin n), Integrable (splitTest K φ S)
      ((Measure.pi (fun _ => ν)).prod (Measure.pi (fun _ => ν))))
    (hlevel : ∀ᵐ ω : Fin n → ℝ ∂Measure.pi (fun _ => ν),
      b < (∑ i, ω i) → packetDifference K n ω = 0)
    (htest : ∀ t ≤ b, φ t = 0) :
    (∑ S ∈ (univ : Finset (Fin n)).powerset,
      (-1 : ℝ) ^ (n-S.card) *
        (∫ x : Fin S.card → ℝ, ∫ y : Fin Sᶜ.card → ℝ, splitTest K φ S (x,y)
          ∂Measure.pi (fun _ => ν) ∂Measure.pi (fun _ => ν))) = 0 := by
  rw [integral_packetDifference ν K φ n hInt]
  calc
    _ = ∫ ω : Fin n → ℝ, (0 : ℝ) ∂Measure.pi (fun _ => ν) := by
      apply integral_congr_ae
      filter_upwards [hlevel] with ω hω
      by_cases h : b < ∑ i, ω i
      · rw [hω h, mul_zero]
      · rw [htest _ (le_of_not_gt h), zero_mul]
    _ = 0 := integral_zero _ _

#print axioms integral_packetDifference
#print axioms damped_reverse_convolution_order_support

end GreavesSupport
