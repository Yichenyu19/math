import GreavesSecondOrder
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Nat.Choose.Cast

/-!
Integrate the labelled quadratic expansion against an actual iid
finite product law. No assertion on diagonals is introduced: only
almost-everywhere hypotheses under that product law are needed.
-/
namespace GreavesSecondOrder
open Finset MeasureTheory
open scoped BigOperators

noncomputable abbrev iidLaw {U : Type*} [MeasurableSpace U] (μ : Measure U) (n : Nat) :
    Measure (Fin n → U) :=
  Measure.pi (fun _ : Fin n => μ)

theorem iid_map_coordinate {U : Type*} [MeasurableSpace U] (μ : Measure U)
    [IsProbabilityMeasure μ] {n : Nat} (i : Fin n) :
    (iidLaw μ n).map (fun ω => ω i) = μ :=
  (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq

/-- The two-coordinate law for different labels under Measure.pi is μ⊗μ.
Realizations at the two coordinates may have the same value. -/
theorem iid_map_pair {U : Type*} [MeasurableSpace U] (μ : Measure U)
    [IsProbabilityMeasure μ] {n : Nat} {i j : Fin n} (hij : i ≠ j) :
    (iidLaw μ n).map (fun ω => (ω i,ω j)) = μ.prod μ := by
  have hi : Measurable (fun ω : Fin n → U => ω i) := measurable_pi_apply i
  have hj : Measurable (fun ω : Fin n → U => ω j) := measurable_pi_apply j
  classical
  symm
  apply Measure.prod_eq
  intro s t hs ht
  let R : Fin n → Set U := fun k => if k=i then s else if k=j then t else Set.univ
  have hpre : (fun ω : Fin n → U => (ω i,ω j)) ⁻¹' (s ×ˢ t) = Set.univ.pi R := by
    ext ω
    change (ω i,ω j) ∈ s ×ˢ t ↔ ω ∈ Set.univ.pi R
    rw [Set.mem_prod, Set.mem_univ_pi]
    constructor
    · intro h k
      by_cases hk : k = i
      · subst k
        simpa [R] using h.1
      · by_cases hk' : k = j
        · subst k
          simpa [R, hij.symm] using h.2
        · simp [R,hk,hk']
    · intro h
      exact ⟨by simpa [R] using h i, by simpa [R,hij.symm] using h j⟩
  rw [Measure.map_apply (hi.prodMk hj) (hs.prod ht), hpre, Measure.pi_pi]
  calc
    _ = ∏ k ∈ ({i,j} : Finset (Fin n)), μ (R k) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro k _ hk
      have hki : k ≠ i := fun e => hk (by simp [e])
      have hkj : k ≠ j := fun e => hk (by simp [e])
      simp [R,hki,hkj]
    _ = _ := by simp [R,hij,hij.symm]

private theorem integrable_and_integral_of_map_eq {Ω U : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] {P : Measure Ω} {μ : Measure U} {f : Ω → U}
    (hf : Measurable f) (hMap : P.map f = μ) {a : U → ℝ} (ha : Integrable a μ) :
    Integrable (fun ω => a (f ω)) P ∧
      (∫ ω, a (f ω) ∂P) = ∫ u, a u ∂μ := by
  have hI : Integrable a (P.map f) := hMap.symm ▸ ha
  have hM := hI.aestronglyMeasurable
  refine ⟨(integrable_map_measure hM hf.aemeasurable).mp hI, ?_⟩
  rw [← integral_map hf.aemeasurable hM, hMap]

/-- Exact expectation of the second-order expression. Only the first
and second pushforward laws are used. -/
theorem iid_quadratic_expectation {U : Type*} [MeasurableSpace U] (μ : Measure U)
    [IsProbabilityMeasure μ] (n : Nat) (a : U → ℝ) (b : U × U → ℝ)
    (ha : Integrable a μ) (hb : Integrable b (μ.prod μ)) :
    (∫ ω, (1 + (∑ i : Fin n, a (ω i)) +
      ∑ z ∈ orderedPairs (univ : Finset (Fin n)), b (ω z.1,ω z.2)) ∂iidLaw μ n) =
      1 + (n : ℝ) * (∫ u, a u ∂μ) +
      (n : ℝ)*((n : ℝ)-1)/2 * (∫ z, b z ∂(μ.prod μ)) := by
  classical
  let P := iidLaw μ n
  let s := orderedPairs (univ : Finset (Fin n))
  let f₁ : Fin n → (Fin n → U) → ℝ := fun i ω => a (ω i)
  let f₂ : (Fin n × Fin n) → (Fin n → U) → ℝ := fun z ω => b (ω z.1,ω z.2)
  have h1 : ∀ i : Fin n, Integrable (f₁ i) P ∧ (∫ ω, f₁ i ω ∂P) = (∫ u, a u ∂μ) :=
    fun i => integrable_and_integral_of_map_eq (measurable_pi_apply i)
      (iid_map_coordinate μ i) ha
  have h2 : ∀ z ∈ s, Integrable (f₂ z) P ∧
      (∫ ω, f₂ z ω ∂P) = (∫ u, b u ∂(μ.prod μ)) := by
    intro z hz
    have hne := (Finset.mem_filter.mp hz).2.ne
    exact integrable_and_integral_of_map_eq
      ((measurable_pi_apply z.1).prodMk (measurable_pi_apply z.2)) (iid_map_pair μ hne) hb
  have hI1 := integrable_finsetSum univ (fun i _ => (h1 i).1)
  have hI2 := integrable_finsetSum s (fun z hz => (h2 z hz).1)
  have hI0 : Integrable (fun _ : Fin n → U => (1:ℝ)) P := integrable_const _
  change (∫ ω, (1 + (∑ i : Fin n, f₁ i ω) + ∑ z ∈ s, f₂ z ω) ∂P) = _
  calc
    _ = (∫ ω, (1:ℝ) ∂P) + (∫ ω, ∑ i : Fin n, f₁ i ω ∂P) +
           ∫ ω, ∑ z ∈ s, f₂ z ω ∂P := by
      exact (integral_add (hI0.add hI1) hI2).trans
        (congrArg (fun z : ℝ => z + ∫ ω, ∑ i ∈ s, f₂ i ω ∂P) (integral_add hI0 hI1))
    _ = 1 + (∑ i : Fin n, ∫ ω, f₁ i ω ∂P) +
          ∑ z ∈ s, ∫ ω, f₂ z ω ∂P := by
      rw [integral_finsetSum univ (fun i _ => (h1 i).1),
        integral_finsetSum s (fun z hz => (h2 z hz).1)]
      simp [P]
    _ = _ := by
      rw [Finset.sum_congr rfl (fun i _ => (h1 i).2),
        Finset.sum_congr rfl (fun z hz => (h2 z hz).2)]
      simp [s, Finset.sum_const, nsmul_eq_mul, card_orderedPairs, Nat.cast_choose_two]

theorem iid_quadratic_nonnegative {U : Type*} [MeasurableSpace U] (μ : Measure U)
    [IsProbabilityMeasure μ] (n : Nat) (a : U → ℝ) (b : U × U → ℝ)
    (ha : Integrable a μ) (hb : Integrable b (μ.prod μ))
    (h : ∀ᵐ ω ∂iidLaw μ n, 0 ≤ 1 + (∑ i : Fin n, a (ω i)) +
      ∑ z ∈ orderedPairs (univ : Finset (Fin n)), b (ω z.1,ω z.2)) :
    0 ≤ 1 + (n : ℝ) * (∫ u, a u ∂μ) +
      (n : ℝ)*((n : ℝ)-1)/2 * (∫ z, b z ∂(μ.prod μ)) := by
  rw [← iid_quadratic_expectation μ n a b ha hb]
  exact integral_nonneg_of_ae h

/-- Integrability is only needed for the one-body term and the second
difference, not for an independently postulated many-body packet law. -/
theorem iid_packet_quadratic_nonnegative {U : Type*} [MeasurableSpace U] (μ : Measure U)
    [IsProbabilityMeasure μ] (n : Nat)
    (y : U → ℝ) (c : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (C lambda : (Fin n → U) → Finset (Fin n) → ℝ)
    (ha : Integrable (fun u => c (y u)-1) μ)
    (hb : Integrable (fun z => g (y z.1) (y z.2)-c (y z.1)-c (y z.2)+1) (μ.prod μ))
    (hY : ∀ᵐ u ∂μ, (1:ℝ)/3 < y u)
    (hGood : ∀ᵐ ω ∂iidLaw μ n, C ω ∅ = 1 ∧ 0 ≤ C ω univ ∧
      (∀ S : Finset (Fin n), C ω S = ∑ V ∈ S.powerset, lambda ω V) ∧
      (∀ S : Finset (Fin n), 1 < ∑ i ∈ S, y (ω i) → lambda ω S = 0) ∧
      (∀ i, C ω {i} = c (y (ω i))) ∧
      (∀ i j, i < j → C ω {i,j} = g (y (ω i)) (y (ω j)))) :
    0 ≤ 1 + (n : ℝ)*(∫ u, (c (y u)-1) ∂μ) +
      (n : ℝ)*((n : ℝ)-1)/2 *
        (∫ z, (g (y z.1) (y z.2)-c (y z.1)-c (y z.2)+1) ∂(μ.prod μ)) := by
  have hYpi : ∀ᵐ ω ∂iidLaw μ n, ∀ i : Fin n, (1:ℝ)/3 < y (ω i) := by
    rw [ae_all_iff]
    intro i
    exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := i) hY
  apply iid_quadratic_nonnegative μ n (fun u => c (y u)-1)
    (fun z => g (y z.1) (y z.2)-c (y z.1)-c (y z.2)+1) ha hb
  filter_upwards [hGood,hYpi] with ω h hw
  obtain ⟨h0, hn, he, hl, h1, h2⟩ := h
  rw [labelled_quadratic_expansion_values univ (fun i => y (ω i)) (C ω) (lambda ω) c g
    h0 (fun S _ => he S) (fun S _ => hl S) (fun i _ => hw i) (fun i _ => h1 i)
    (fun i j _ _ => h2 i j)] at hn
  exact hn

/-- A negative averaged pair difference is incompatible with packets
of arbitrarily many distinct labels drawn from the same law. -/
theorem pair_coefficient_nonnegative (A B : ℝ)
    (h : ∀ n : Nat, 0 ≤ 1+(n:ℝ)*A+(n:ℝ)*((n:ℝ)-1)/2*B) : 0 ≤ B := by
  by_contra! hB
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (2*(|A|+1)/(-B)+1))
  have h1 : (1:ℝ) < n := (le_max_left _ _).trans_lt hn
  have hs := (le_max_right 1 (2*(|A|+1)/(-B)+1)).trans_lt hn
  have hrate : 2*(|A|+1) < ((n:ℝ)-1)*(-B) :=
    (div_lt_iff₀ (by linarith : 0 < -B)).mp (by linarith)
  have hm := mul_lt_mul_of_pos_left hrate (by linarith : (0:ℝ) < n)
  have hA := mul_le_mul_of_nonneg_left (le_abs_self A) (by linarith : (0:ℝ) ≤ n)
  have hN := h n
  nlinarith

/-- Use y=1/2-u on any probability law supported in (0,b), with
b≤1/6, and transport all finite-cardinality hypotheses to that law. -/
theorem half_window_iid_polynomial (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (b : ℝ) (hb : b ≤ 1/6) (hSupport : ∀ᵐ u ∂μ, 0 < u ∧ u < b)
    (c : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (C lambda : (n : Nat) → (Fin n → ℝ) → Finset (Fin n) → ℝ)
    (hA : Integrable (fun u => c (1/2-u)-1) μ)
    (hB : Integrable (fun z => g (1/2-z.1) (1/2-z.2)-c (1/2-z.1)-c (1/2-z.2)+1)
      (μ.prod μ))
    (hGood : ∀ n, ∀ᵐ ω ∂iidLaw μ n, C n ω ∅ = 1 ∧ 0 ≤ C n ω univ ∧
      (∀ S : Finset (Fin n), C n ω S = ∑ V ∈ S.powerset, lambda n ω V) ∧
      (∀ S : Finset (Fin n), 1 < ∑ i ∈ S, (1/2-ω i) → lambda n ω S = 0) ∧
      (∀ i, C n ω {i} = c (1/2-ω i)) ∧
      (∀ i j, i < j → C n ω {i,j} = g (1/2-ω i) (1/2-ω j))) :
    (∀ n : Nat, 0 ≤ 1 + (n : ℝ)*(∫ u, (c (1/2-u)-1) ∂μ) +
      (n : ℝ)*((n : ℝ)-1)/2 *
        (∫ z, (g (1/2-z.1) (1/2-z.2)-c (1/2-z.1)-c (1/2-z.2)+1) ∂(μ.prod μ))) ∧
    0 ≤ ∫ z, (g (1/2-z.1) (1/2-z.2)-c (1/2-z.1)-c (1/2-z.2)+1) ∂(μ.prod μ) := by
  have hY : ∀ᵐ u ∂μ, (1:ℝ)/3 < 1/2-u := by
    filter_upwards [hSupport] with u hu
    linarith [hu.2]
  have hPoly := fun n => iid_packet_quadratic_nonnegative μ n (fun u => 1/2-u) c g
    (C n) (lambda n) hA hB hY (hGood n)
  exact ⟨hPoly, pair_coefficient_nonnegative _ _ hPoly⟩

#print axioms iid_map_coordinate
#print axioms iid_map_pair
#print axioms integrable_and_integral_of_map_eq
#print axioms iid_quadratic_expectation
#print axioms iid_quadratic_nonnegative
#print axioms iid_packet_quadratic_nonnegative
#print axioms pair_coefficient_nonnegative
#print axioms half_window_iid_polynomial
end GreavesSecondOrder

#print axioms GreavesSecondOrder.integrable_and_integral_of_map_eq
