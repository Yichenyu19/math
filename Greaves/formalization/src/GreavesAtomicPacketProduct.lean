import GreavesOrderedPacketMeasure
import GreavesLocalPacketLift

/-! Exact discrete factorization of a lifted packet atom with one
or more free coordinates. This comes before dropping collisions. -/

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Topology ENNReal NNReal

namespace GreavesMertens

theorem finiteAtoms_map {A X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (S : Finset A) (x : A → X) (w : A → ℝ≥0) (g : X → Y) (hg : Measurable g) :
    (finiteAtoms S x w).map g = finiteAtoms S (g ∘ x) w := by
  apply Subtype.ext
  apply Measure.ext
  intro U hU
  change ((finiteAtoms S x w).map g : Measure Y) U = (finiteAtoms S (g ∘ x) w : Measure Y) U
  rw [FiniteMeasure.map_apply' _ hg.aemeasurable hU,
    finiteAtoms_apply _ _ _ (hg hU),finiteAtoms_apply _ _ _ hU]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : g (x a) ∈ U
  · rw [Set.indicator_of_mem (show x a ∈ g ⁻¹' U from h),Set.indicator_of_mem (show (g ∘ x) a ∈ U from h)]
  · rw [Set.indicator_of_notMem (show x a ∉ g ⁻¹' U from h),Set.indicator_of_notMem (show (g ∘ x) a ∉ U from h)]

theorem finiteAtoms_binary_product {A B X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (S : Finset A) (T : Finset B) (x : A → X) (y : B → Y) (w : A → ℝ≥0) (v : B → ℝ≥0) :
    (finiteAtoms S x w).prod (finiteAtoms T y v) =
      finiteAtoms (S ×ˢ T) (fun a => (x a.1,y a.2)) (fun a => w a.1*v a.2) := by
  apply Subtype.ext
  change (finiteAtoms S x w : Measure X).prod (finiteAtoms T y v : Measure Y) =
    (finiteAtoms (S ×ˢ T) (fun a => (x a.1,y a.2)) (fun a => w a.1*v a.2) : Measure (X×Y))
  apply Measure.prod_eq
  intro U V hU hV
  rw [finiteAtoms_apply _ _ _ (hU.prod hV),finiteAtoms_apply _ _ _ hU,
    finiteAtoms_apply _ _ _ hV,Finset.sum_product,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hx : x a ∈ U <;> by_cases hy : y b ∈ V <;>
    simp [Set.indicator_apply,Set.mem_prod,hx,hy,ENNReal.coe_mul]

theorem finiteAtoms_lift_exact {A B X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (S : Finset A) (T : Finset B) (x : A → X) (y : B → Y)
    (w : A → ℝ≥0) (v : B → ℝ≥0) (e : X × Y ≃ᵐ Z) :
    packetLift e (finiteAtoms S x w) (finiteAtoms T y v) =
      finiteAtoms (S ×ˢ T) (fun a => e (x a.1,y a.2)) (fun a => w a.1*v a.2) := by
  unfold packetLift
  rw [finiteAtoms_binary_product,finiteAtoms_map _ _ _ _ e.measurable]
  rfl

#print axioms finiteAtoms_binary_product
#print axioms finiteAtoms_lift_exact
end GreavesMertens
