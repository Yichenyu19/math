import GreavesSerializeActualThreshold
import GreavesIndependentCanonicalClasses

/-! R37 from the isolated smoothed-packet input: actual common interval,
two exact integer replacements, original quantifier order, and the
already verified terminal construction. -/
noncomputable section
namespace GreavesFinite
open Filter Finset GreavesBridge
open scoped BigOperators
set_option maxHeartbeats 2400000

/-- Exactly the fixed-parameter R37 smoothed packet law, with stronger
finite support and size information made explicit. Errors at the
truncation width are obtained for every sufficiently large X. -/
def R37AnalyticPacketLaws (τ δ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ τ →
    ∃ c Cp : ℝ, ∃ Cπ L Abulk : ℕ, 0 < c ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∃ C π,
        CertifiedPacketInput X t ε c Cp δ Cπ L ⌈10/t⌉₊ Abulk C π

theorem ActualThresholdReplacementInput.mono
    {beta tau U X Y A A' C C' : ℕ} {δ t : ℝ} {tag : Bool}
    (hX : 0 < X) (hA : A ≤ A') (hC : C ≤ C')
    (h : ActualThresholdReplacementInput beta tau U X Y A C δ t tag) :
    ActualThresholdReplacementInput beta tau U X Y A' C' δ t tag := by
  obtain ⟨G,Row,fRow,u,v,Kbulk,Klabel,hG,hV,hS,hB,hL,hSum⟩ := h
  letI _ := fRow
  have hPow : X^A ≤ X^A' := Nat.pow_le_pow_right hX hA
  refine ⟨G,Row,fRow,u,v,Kbulk,Klabel,?_,?_,hS,hB,hL,hSum.trans hC⟩
  · intro n hn
    obtain ⟨hR,h₀,hSize,hHeight⟩ := hG n hn
    exact ⟨hR,h₀,hSize.trans hPow,hHeight⟩
  · intro i
    obtain ⟨hR,h₀,hSize,hHeight⟩ := hV i
    exact ⟨hR,h₀,hSize.trans hPow,hHeight⟩

theorem R37_replacements_of_analytic_packet_laws (τ δ : ℝ)
    (hτ : 0 < τ) (hδ : 0 < δ) (hgap : τ+δ ≤ 1/2) (hLaw : R37AnalyticPacketLaws τ δ) :
    R37ReplacementClaim := by
  classical
  have hτcap : τ ≤ 2/3 := by linarith
  have hδcap : δ ≤ 2/3 := by linarith
  obtain ⟨cτ,Cpτ,Cπτ,Lτ,Aτ,hcτ,hπτ⟩ := hLaw τ hτ le_rfl
  obtain ⟨ετmax,hετmax,hReplτ⟩ :=
    R37_eventual_threshold_replacement_from_packet τ cτ Cpτ (classWallConstant τ) δ
      Cπτ Lτ Aτ hτ hτcap hcτ (classWallConstant_pos τ).le hδcap
  let ετ := min ετmax (min (τ/20) (1/16))
  have hετ : 0 < ετ := lt_min hετmax (lt_min (by positivity) (by norm_num))
  have hετmax' : ετ ≤ ετmax := min_le_left _ _
  have hετsmall : ετ ≤ τ/20 := (min_le_right _ _).trans (min_le_left _ _)
  have hετ8 : ετ ≤ 1/8 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  let α := ετ/20
  let β := α/20
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hαετ : α < ετ := by dsimp [α]; linarith
  have hβα : 3*β/2 ≤ α := by dsimp [β]; linarith
  have hατ : α ≤ τ := by dsimp [α]; linarith
  have hβτ : β ≤ τ := by dsimp [β]; linarith
  have hβcap : β ≤ 2/3 := hβτ.trans hτcap
  obtain ⟨cβ,Cpβ,Cπβ,Lβ,Aβ,hcβ,hπβ⟩ := hLaw β hβ hβτ
  obtain ⟨εβmax,hεβmax,hReplβ⟩ :=
    R37_eventual_threshold_replacement_from_packet β cβ Cpβ (classWallConstant β) δ
      Cπβ Lβ Aβ hβ hβcap hcβ (classWallConstant_pos β).le hδcap
  let εβ := min εβmax (min (β/20) (1/16))
  have hεβ : 0 < εβ := lt_min hεβmax (lt_min (by positivity) (by norm_num))
  have hεβ8 : εβ ≤ 1/8 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  let ε : Bool → ℝ := fun t => if t then ετ else εβ
  let ζ := min (εβ/2) ((ετ-α)/2)
  have hζ : 0 < ζ := lt_min (by positivity) (by linarith)
  have hζgap (t : Bool) : ζ ≤ ε t-labelExponent α t := by
    cases t
    · have h : ζ ≤ εβ/2 := min_le_left _ _
      change ζ ≤ εβ-0
      linarith
    · have h : ζ ≤ (ετ-α)/2 := min_le_right _ _
      change ζ ≤ ετ-α
      linarith
  let Kτ : ℕ := ⌈10/τ⌉₊
  let Kβ : ℕ := ⌈10/β⌉₊
  let sizeτ := max Aτ (Kτ+2)
  let sizeβ := max Aβ (Kβ+2)
  let Amin := max 2 (max sizeτ sizeβ)
  let C := max (2*Cπτ+Lτ+1) (2*Cπβ+Lβ+1)
  obtain ⟨A,T,hAmin,hClasses⟩ := R37_canonical_true_classes_independent β τ hβ hβτ (by linarith)
    Amin α ζ ε (by linarith) hβα hβcap hζ (by intro t; cases t <;> assumption)
      (by intro t; cases t <;> assumption) hζgap
  refine ⟨δ,α,β,τ,A,C,hδ,hβ,hβα,hατ,hgap,(le_max_left _ _).trans hAmin,?_⟩
  have hT : ∀ᶠ X : ℕ in atTop, T ≤ (X : ℝ) := by
    filter_upwards [eventually_ge_atTop ⌈T⌉₊] with X hX
    exact (Nat.le_ceil T).trans (by exact_mod_cast hX)
  filter_upwards [hT,eventually_gt_atTop (1:ℕ),hπτ ετ hετ,hπβ εβ hεβ,
    hReplτ ετ hετ hετmax' α hαετ,hReplβ εβ hεβ (min_le_left _ _) 0 hεβ]
    with X hXT hX hπτX hπβX hτX hβX
  obtain ⟨good,hGood,hNum,hAll⟩ := hClasses X hXT
  refine ⟨good,hGood,hNum,?_⟩
  intro Y hY
  obtain ⟨hLocal,hTsum,_⟩ := hAll Y hY
  let beta := concreteCut β τ X false
  let tau := concreteCut β τ X true
  let U : ℕ := ⌊(X : ℝ)^α⌋₊
  let θ := thresholdExponent β τ
  have hCut (tag : Bool) : r05Cut beta tau tag = ⌊(X : ℝ)^θ tag⌋₊ :=
    concreteCut_eq β τ X tag
  have hLegal (tag : Bool) :
      ∀ g : ↥((r05Classes beta U tag).toFinset),
        0 < g.val ∧ (g.val : ℝ) ≤ (X : ℝ)^labelExponent α tag :=
    fun g => ⟨classLabel_positive (List.mem_toFinset.mp g.property),
      label_value_bound β τ α X tag g.val (List.mem_toFinset.mp g.property)⟩
  have hSum (tag : Bool) : (∑ g : ↥((r05Classes beta U tag).toFinset),
      genuineClassT β τ X tag g.val) ≤ 2*(X : ℝ) :=
    (Finset.sum_coe_sort _ (genuineClassT β τ X tag)).trans_le (hTsum tag)
  have hBoth (tag : Bool) : ActualThresholdReplacementInput beta tau U X Y A C δ (θ tag) tag := by
    cases tag
    · obtain ⟨Cβ,πβ,hPβ⟩ := hπβX
      apply ActualThresholdReplacementInput.mono (show 0 < X by omega)
        (show sizeβ ≤ A from (le_max_right sizeτ sizeβ).trans ((le_max_right 2 _).trans hAmin))
        (le_max_right _ _)
      exact hβX beta tau U Y false Cβ πβ (hCut false) hPβ (hLegal false) (hSum false)
        (fun g d hd => (hLocal false g.val d g.property hd).1)
        (fun g d hd => (hLocal false g.val d g.property hd).2)
    · obtain ⟨Cτ,πτ,hPτ⟩ := hπτX
      apply ActualThresholdReplacementInput.mono (show 0 < X by omega)
        (show sizeτ ≤ A from (le_max_left sizeτ sizeβ).trans ((le_max_right 2 _).trans hAmin))
        (le_max_left _ _)
      exact hτX beta tau U Y true Cτ πτ (hCut true) hPτ (hLegal true) (hSum true)
        (fun g d hd => (hLocal true g.val d g.property hd).1)
        (fun g d hd => (hLocal true g.val d g.property hd).2)
  exact GreavesSerialize.concrete_two_thresholds_class_replacements beta tau U X Y A C δ θ
    (fun t => (hCut t).symm) hBoth

theorem R37_main_of_analytic_packet_laws (τ δ : ℝ)
    (hτ : 0 < τ) (hδ : 0 < δ) (hgap : τ+δ ≤ 1/2) (hLaw : R37AnalyticPacketLaws τ δ) :
    R37MainClaim :=
  (R37_replacements_of_analytic_packet_laws τ δ hτ hδ hgap hLaw).raw.main

/-- Conditional on the isolated analytic packet law, the exact R37
counterexample refutes both formal zero-defect variants in the baseline. -/
theorem R37_not_zero_defect_of_analytic_packet_laws (τ δ : ℝ)
    (hτ : 0 < τ) (hδ : 0 < δ) (hgap : τ+δ ≤ 1/2) (hLaw : R37AnalyticPacketLaws τ δ) :
    ¬ GreavesBridge.ZeroDefect ∧ ¬ GreavesBridge.ZeroDefectShort :=
  let h := (R37_replacements_of_analytic_packet_laws τ δ hτ hδ hgap hLaw).raw
  ⟨not_zeroDefect_of_raw h,not_zeroDefectShort_of_raw h⟩

end GreavesFinite
#print axioms GreavesFinite.R37_replacements_of_analytic_packet_laws
#print axioms GreavesFinite.R37_main_of_analytic_packet_laws

#print axioms GreavesFinite.R37_not_zero_defect_of_analytic_packet_laws
