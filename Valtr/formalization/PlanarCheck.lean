import FixedExponent

/-! 原题接口核对。显式写出欧氏距离和“每点不在其他点凸包中”。 -/
noncomputable section
open Finset
namespace PlanarCheck

variable {I : Type*} [Fintype I] (p : I → ℝ × ℝ)

def spectrum : Finset ℝ := by
  classical
  exact ((univ : Finset (I × I)).filter (fun v ↦ v.1 ≠ v.2)).image fun v ↦
    Real.sqrt (((p v.1).1 - (p v.2).1)^2 + ((p v.1).2 - (p v.2).2)^2)

def ratio (hn : 1 < Fintype.card I) :=
  let h : (spectrum p).Nonempty := FX014.Valtr.distances_nonempty p hn
  (spectrum p).max' h / (spectrum p).min' h

theorem exposed_subset (hn : 1 < Fintype.card I) (hp : Function.Injective p) :
    ∃ S : Finset I,
      ((Fintype.card I : ℝ) / ratio p hn)^((2:ℝ)/3) / 1310720 ≤ (S.card : ℝ) ∧
      ∀ i : S, p i ∉ convexHull ℝ ((fun j : S ↦ p j) '' (Set.univ \ {i})) := by
  obtain ⟨S, hs, h⟩ := FX014.Valtr.intrinsic p hn hp
  exact ⟨S, hs, fun i ↦ convexIndependent_iff_notMem_convexHull_diff.mp h i Set.univ⟩

theorem exponent (hn : 1 < Fintype.card I) (hp : Function.Injective p)
    (A γ : ℝ) (hA : 0 < A) (hD : ratio p hn ≤ A * (Fintype.card I : ℝ)^γ) :
    ∃ S : Finset I,
      (Fintype.card I : ℝ)^(2*(1-γ)/3) / (1310720 * A^((2:ℝ)/3)) ≤ (S.card:ℝ) ∧
      ∀ i : S, p i ∉ convexHull ℝ ((fun j : S ↦ p j) '' (Set.univ \ {i})) := by
  obtain ⟨S, hs, h⟩ := FX014.Valtr.fixed_spread_exponent p hn hp A γ hA hD
  exact ⟨S, hs, fun i ↦ convexIndependent_iff_notMem_convexHull_diff.mp h i Set.univ⟩

#print spectrum
#print ratio
#check exposed_subset
#check exponent
#print axioms exposed_subset
#print axioms exponent
end PlanarCheck

