import GreavesCanonicalGeometry

/-! e:interval, e:wall and Tsum on the canonical true finite domains. -/
noncomputable section
namespace GreavesFinite
open Finset
open scoped BigOperators

def genuineClassLabels (β τ α : ℝ) (X : ℕ) (t : Bool) : Finset ℕ :=
  (r05Classes (concreteCut β τ X false) ⌊(X : ℝ)^α⌋₊ t).toFinset

def genuineClassM (β τ α : ℝ) (X Y : ℕ) (t : Bool) (u d : ℕ) : ℕ :=
  actualClassM (concreteCut β τ X false) (concreteCut β τ X true) ⌊(X : ℝ)^α⌋₊ X Y t u d

def genuineClassWall (β τ α : ℝ) (X Y : ℕ) (t : Bool) (ε : ℝ) (u d : ℕ) : ℕ :=
  actualWall (actualRoughTop X (thresholdExponent β τ t) ε)
    (concreteCut β τ X false) (concreteCut β τ X true) ⌊(X : ℝ)^α⌋₊ X Y t u d

def genuineClassT (β τ : ℝ) (X : ℕ) (t : Bool) (u : ℕ) : ℝ := classScale X u (concreteV β τ X t)

def genuineWallMass (β τ α : ℝ) (X Y : ℕ) (t : Bool) (ε : ℝ) (u d : ℕ) : ℕ :=
  GreavesRounding.multiples (actualRoughTop X (thresholdExponent β τ t) ε)
    (genuineClassM β τ α X Y t u) d

theorem genuineClassWall_eq_mass (β τ α : ℝ) (X Y : ℕ) (t : Bool) (ε : ℝ) (u d : ℕ) :
    genuineClassWall β τ α X Y t ε u d = genuineWallMass β τ α X Y t ε u d := rfl

theorem R37_canonical_true_classes (β τ : ℝ) (hβ : 0 < β) (hBT : β ≤ τ) (hτ : τ < 1) :
    ∃ Cwall : Bool → ℝ, (∀ t, 0 < Cwall t) ∧
      ∀ (α ζ : ℝ) (ε : Bool → ℝ), α ≤ 1 → 3*β/2 ≤ α → β ≤ 2/3 → 0 < ζ →
        (∀ t, 0 < ε t) → (∀ t, ε t ≤ 1/8) → (∀ t, ζ ≤ ε t-labelExponent α t) →
      ∃ (A : ℕ) (T : ℝ), ∀ X : ℕ, T ≤ (X : ℝ) →
        ∃ good : Finset ℕ, good ⊆ (translatedInterval (X^A) (X^A)).toFinset ∧
          X^A ≤ 2*good.card ∧ ∀ Y ∈ good,
          (∀ t u d, u ∈ genuineClassLabels β τ α X t →
            d ∈ actualRoughShort X (thresholdExponent β τ t) (ε t) →
            |(genuineClassM β τ α X Y t u d : ℝ) - genuineClassT β τ X t u/(d : ℝ)| ≤
              4*(ε t*genuineClassT β τ X t u)/(d : ℝ) ∧
            (genuineWallMass β τ α X Y t (ε t) u d : ℝ) ≤
              Cwall t*(ε t*genuineClassT β τ X t u)/(d : ℝ)) ∧
          (∀ t, ∑ u ∈ genuineClassLabels β τ α X t, genuineClassT β τ X t u ≤ 2*(X : ℝ)) ∧
          (∀ retained : List ℕ, retained.Nodup → retained ⊆ translatedInterval Y X →
            (↑(retained.filter (retainedExceptional X ⌊(X : ℝ)^β⌋₊
              ⌊(X : ℝ)^α⌋₊)).length : ℝ) ≤ 3*(X : ℝ)^(1-β/2)) := by
  obtain ⟨Cwall,hCwall,hUniform⟩ := R37_true_class_interval_uniform β τ hβ hBT hτ
  refine ⟨Cwall,hCwall,?_⟩
  intro α ζ ε hα hβα hβcap hζ hε hε8 hgap
  have hε1 (t : Bool) : ε t ≤ 1 := (hε8 t).trans (by norm_num)
  obtain ⟨A,T,hSel⟩ := hUniform α ζ ε hα hβα hβcap hζ hε hε1 hgap
  refine ⟨A,max T 2,?_⟩
  intro X hX
  let D := fun t => actualRoughShort X (thresholdExponent β τ t) (ε t)
  let H := fun t => actualRoughTop X (thresholdExponent β τ t) (ε t)
  obtain ⟨good,hgood,hCard,hEach⟩ := hSel X ((le_max_left T _).trans hX) D H
    (fun _ _ hd => actualRoughShort_props hd) (fun _ _ hr => actualRoughTop_props hr)
  refine ⟨good,hgood,hCard,?_⟩
  intro Y hY
  obtain ⟨hLocal,hExc⟩ := hEach Y hY
  have hStats (t : Bool) (u d : ℕ) (hu : u ∈ genuineClassLabels β τ α X t) (hd : d ∈ D t) := by
    have h := hLocal t u d (List.mem_toFinset.mp hu) hd
    exact h
  have hSum (t : Bool) :
      ∑ u ∈ genuineClassLabels β τ α X t, genuineClassT β τ X t u ≤ 2*(X : ℝ) := by
    have hX1 : 1 ≤ X := by exact_mod_cast ((show (1 : ℝ) ≤ 2 by norm_num).trans ((le_max_right T _).trans hX))
    have h1 : 1 ∈ D t := one_mem_actualRoughShort hX1 (hε1 t)
    have hV : 0 ≤ concreteV β τ X t := by
      unfold concreteV GreavesMertens.smallPrimeProduct GreavesMertens.primeProduct
      exact Finset.prod_nonneg fun p hp => sub_nonneg.mpr (div_le_one_of_le₀
        (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos) (by positivity))
    have hεhalf : 4*ε t ≤ 1/2 := by linarith [hε8 t]
    apply actual_classScale_sum_bound (concreteCut β τ X false) (concreteCut β τ X true) _ _ Y t _ 4 (ε t) hV hεhalf
    intro u hu
    have hh := (hStats t u 1 (List.mem_toFinset.mpr hu) h1).1
    simpa [mul_assoc,mul_left_comm,mul_comm] using hh
  refine ⟨?_,hSum,hExc⟩
  intro t u d hu hd
  rw [← genuineClassWall_eq_mass]
  exact hStats t u d hu hd

end GreavesFinite
#print axioms GreavesFinite.genuineClassWall_eq_mass
#print axioms GreavesFinite.R37_canonical_true_classes
