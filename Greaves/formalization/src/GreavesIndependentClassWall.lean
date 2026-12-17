import GreavesUniformTrueClassInterval

/-! The wall constant at tau is chosen without looking at beta,
not merely independently of epsilon for a fixed pair of thresholds. -/
noncomputable section
namespace GreavesFinite
open Finset Filter GreavesBracket
open scoped BigOperators

def wallBaseConstant (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :=
  Classical.choose (uniformly_topCofactors_mass t ht ht1)

def classWallConstant (t : ℝ) : ℝ :=
  if h : 0 < t ∧ t < 1 then 2*wallBaseConstant t h.1 h.2+1 else 1

theorem classWallConstant_pos (t : ℝ) : 0 < classWallConstant t := by
  by_cases h : 0 < t ∧ t < 1
  · rw [classWallConstant,dite_eq_left h]
    have hC : 0 < wallBaseConstant t h.1 h.2 :=
      (Classical.choose_spec (uniformly_topCofactors_mass t h.1 h.2)).1
    linarith
  · rw [classWallConstant,dite_eq_right h]
    norm_num

theorem R37_true_class_interval_independent (β τ : ℝ) (hβ : 0 < β) (hBT : β ≤ τ) (hτ : τ < 1) :
      ∀ (Amin : ℕ) (α ζ : ℝ) (ε : Bool → ℝ), α ≤ 1 → 3*β/2 ≤ α → β ≤ 2/3 → 0 < ζ →
        (∀ t, 0 < ε t) → (∀ t, ε t ≤ 1) → (∀ t, ζ ≤ ε t-labelExponent α t) →
      ∃ (A : ℕ) (T : ℝ), Amin ≤ A ∧
      ∀ X : ℕ, T ≤ (X : ℝ) → ∀ (D top : Bool → Finset ℕ),
        (∀ t d, d ∈ D t → Squarefree d ∧ IntervalRoughPrimes (concreteCut β τ X t) d ∧
          (d : ℝ) ≤ (X : ℝ)^(1-ε t)) →
        (∀ t r, r ∈ top t → GeometricTop (X : ℝ) (thresholdExponent β τ t) (ε t) r) →
        ∃ good : Finset ℕ, good ⊆ (translatedInterval (X^A) (X^A)).toFinset ∧ X^A ≤ 2*good.card ∧
          ∀ Y ∈ good,
          (∀ t u d, u ∈ r05Classes (concreteCut β τ X false) ⌊(X : ℝ)^α⌋₊ t →
            d ∈ D t →
            |(actualClassM (concreteCut β τ X false) (concreteCut β τ X true) ⌊(X : ℝ)^α⌋₊ X Y t u d : ℝ)
              - classScale X u (concreteV β τ X t)/(d : ℝ)| ≤
              4*(ε t*classScale X u (concreteV β τ X t))/(d : ℝ) ∧
            (actualWall (top t) (concreteCut β τ X false) (concreteCut β τ X true) ⌊(X : ℝ)^α⌋₊ X Y t u d : ℝ)
              ≤ classWallConstant (thresholdExponent β τ t)*(ε t*classScale X u (concreteV β τ X t))/(d : ℝ)) ∧
          (∀ retained : List ℕ, retained.Nodup → retained ⊆ translatedInterval Y X →
            (↑(retained.filter (retainedExceptional X ⌊(X : ℝ)^β⌋₊
              ⌊(X : ℝ)^α⌋₊)).length : ℝ) ≤ 3*(X : ℝ)^(1-β/2)) := by
  classical
  let tt := thresholdExponent β τ
  have ht (t : Bool) : 0 < tt t := by cases t <;> simp [tt,thresholdExponent,hβ,hβ.trans_le hBT]
  have ht1 (t : Bool) : tt t < 1 := by cases t <;> simp [tt,thresholdExponent,hτ,hBT.trans_lt hτ]
  let C := fun t => wallBaseConstant (tt t) (ht t) (ht1 t)
  have hC (t : Bool) : 0 < C t :=
    (Classical.choose_spec (uniformly_topCofactors_mass (tt t) (ht t) (ht1 t))).1
  have hCW (t : Bool) : classWallConstant (tt t) = 2*C t+1 := by
    simp [classWallConstant,dite_eq_left (And.intro (ht t) (ht1 t)),C]
  have hTopBand (t : Bool) := (Classical.choose_spec (uniformly_topCofactors_mass (tt t) (ht t) (ht1 t))).2
  intro Amin α ζ ε hα hβα hβcap hζ hε hε1 hζgap
  choose L₀ hBracket using fun t : Bool => R37_explicit_rough_bracket (tt t) (ε t) (ht t).le (hε t)
  let L := ⌈max (L₀ false) (L₀ true)⌉₊+2
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hLL (t : Bool) : L₀ t ≤ ((L-1 : ℕ) : ℝ) := by
    have h := Nat.le_ceil (max (L₀ false) (L₀ true))
    have h' : (⌈max (L₀ false) (L₀ true)⌉₊ : ℕ) ≤ L-1 := by dsimp [L]; omega
    have hh := h.trans (show (⌈max (L₀ false) (L₀ true)⌉₊ : ℝ) ≤ ((L-1 : ℕ) : ℝ) by exact_mod_cast h')
    cases t
    · exact (le_max_left _ _).trans hh
    · exact (le_max_right _ _).trans hh
  let k := ⌈8/ζ⌉₊+1
  have hk : 0 < k := by dsimp [k]; omega
  have hGap : (3:ℝ)+1 < ζ*(k : ℝ)/2 := by
    have h₁ : 8/ζ < (k : ℝ) := by
      have h := Nat.le_ceil (8/ζ)
      dsimp [k]
      push_cast
      linarith
    have h₂ := (div_lt_iff₀ hζ).mp h₁
    linarith only [h₂,show (k : ℝ)*ζ=ζ*(k : ℝ) by ring]
  let A := max Amin (1+(3*L+2)*(2*k))
  obtain ⟨η,T₀,hη,hSelect⟩ := R37_class_tests_many_Ioc k L A ζ 3 1 α β
    hk (by omega) (by norm_num) (le_max_right _ _) hGap hβ hβα hβcap
  have hUniform : ∀ᶠ X : ℝ in atTop, (24 : ℝ) ≤ X ∧ (2:ℝ) ≤ X^η ∧
      (∀ t top, (∀ r ∈ top, GeometricTop X (tt t) (ε t) r) →
        ∀ d : ℕ, 0 < d → (d : ℝ) ≤ X^(1-ε t) →
          (∑ j ∈ topCofactors top d, (1 : ℝ)/(j : ℝ)) ≤ C t*ε t) ∧
      (∀ t, (dNum X (tt t) : ℝ)+1 ≤ X^η) ∧
      (∀ t, (∀ d : ℕ, Squarefree d → (d : ℝ) ≤ X → IntervalRoughPrimes ⌊X^(tt t)⌋₊ d →
        ((d.primeFactors.card : ℝ)+1)/((⌊X^(tt t)⌋₊ : ℕ) : ℝ) ≤
          ε t*GreavesMertens.smallPrimeProduct (X^(tt t))) ∧
        ∀ H : ℝ, X^ζ ≤ H → H^(3/4 : ℝ) ≤ ε t*(H*GreavesMertens.smallPrimeProduct (X^(tt t)))) := by
    filter_upwards [hTopBand false (ε false) (hε false),hTopBand true (ε true) (hε true),
      dNum_add_one_subpolynomial (tt false) (ht false).le hη,
      dNum_add_one_subpolynomial (tt true) (ht true).le hη,
      eventual_squareMean_and_tolerance (tt false) ζ (ε false) (ht false) hζ (hε false),
      eventual_squareMean_and_tolerance (tt true) ζ (ε true) (ht true) hζ (hε true),
      (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop (2:ℝ)),
      eventually_ge_atTop (24:ℝ)] with X hW0 hW1 hc0 hc1 hE0 hE1 hXη hX24
    exact ⟨hX24,hXη,fun t => by cases t <;> assumption,fun t => by cases t <;> assumption,
      fun t => by cases t <;> assumption⟩
  obtain ⟨T₁,hT₁⟩ := eventually_atTop.mp hUniform
  refine ⟨A,max T₀ T₁,le_max_left _ _,?_⟩
  intro X hX D top hD hTop
  obtain ⟨hX24,hXη,hW,hAmp,hErrSize⟩ := hT₁ X ((le_max_right _ _).trans hX)
  have hX1 : (1:ℝ) < X := by linarith
  have hX0 : 0 < X := by exact_mod_cast (zero_lt_one.trans hX1)
  choose cm cp hPoint hm hp hCoef hSupport using fun t : Bool => hBracket t (X : ℝ) hX1
  let βc := concreteCut β τ X false
  let τc := concreteCut β τ X true
  let U : ℕ := ⌊(X : ℝ)^α⌋₊
  let b := classTestKeys βc U D
  have hc (t : Bool) : r05Cut βc τc t = concreteCut β τ X t := concreteCut_eq β τ X t
  have hβc : βc ≤ τc := Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hX1.le hBT)
  have hU : U ≤ X := by
    exact Nat.floor_le_of_le (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1.le hα)
  have hDle (t : Bool) (d : ℕ) (hd : d ∈ D t) : d ≤ X := by
    have h0 : (d : ℝ) ≤ X := (hD t d hd).2.2.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1.le
        (show 1-ε t ≤ 1 by have := hε t; linarith))
    exact_mod_cast h0
  have hDpos (t : Bool) (d : ℕ) (hd : d ∈ D t) : 0 < d := Nat.pos_of_ne_zero (hD t d hd).1.ne_zero
  have hS (t : Bool) (u d : ℕ) (hu : u ∈ r05Classes βc U t) (hd : d ∈ D t) :
      (X : ℝ)^ζ ≤ stepScale X u d := by
    exact (Real.rpow_le_rpow_of_exponent_le hX1.le (hζgap t)).trans
      (stepScale_lower hX0 (classLabel_positive hu) (hDpos t d hd)
        (label_value_bound β τ α X t u hu) (hD t d hd).2.2)
  have hSu (t : Bool) (r : ℕ) (hr : r ∈ (cp t).support) : 0 < r ∧ r ≤ X^(L-1) ∧
      IntervalSmallPrimes (concreteCut β τ X t) r := by
    obtain ⟨h0,h1,h2,h3⟩ := hSupport t r (mem_union_right _ hr)
    refine ⟨h0,?_ ,h3⟩
    have hr0 := h1.trans (Real.rpow_le_rpow_of_exponent_le hX1.le (hLL t))
    rw [Real.rpow_natCast] at hr0
    exact_mod_cast hr0
  have hSl (t : Bool) (r : ℕ) (hr : r ∈ (cm t).support) : 0 < r ∧ r ≤ X^(L-1) := by
    obtain ⟨h0,h1,_,_⟩ := hSupport t r (mem_union_left _ hr)
    refine ⟨h0,?_⟩
    have hr0 := h1.trans (Real.rpow_le_rpow_of_exponent_le hX1.le (hLL t))
    rw [Real.rpow_natCast] at hr0
    exact_mod_cast hr0
  have hTopo (t : Bool) (r : ℕ) (hr : r ∈ top t) :
      0 < r ∧ r ≤ X ∧ IntervalRoughPrimes (concreteCut β τ X t) r := by
    obtain ⟨hs,hR,_,hle⟩ := hTop t r hr
    exact ⟨Nat.pos_of_ne_zero hs.ne_zero,Nat.cast_le.mp hle,hR⟩
  let cfs := classTestCoeffsDirect (concreteCut β τ X) X top cm cp
  obtain ⟨good,hGood,hCard,hAll⟩ := hSelect X ((le_max_left _ _).trans hX) b cfs
    (finite_test_card_cubic D hX24 hU hDle) (by
      rintro ⟨t,u,d,i⟩ hq
      obtain ⟨hu,hd⟩ := (mem_classTestKeys _ _ _ _ _ _ _).mp hq
      have hh := hS t u d hu hd
      have b0 : 0 < u*d := Nat.mul_pos (classLabel_positive hu) (hDpos t d hd)
      refine ⟨b0,?_ ,hh⟩
      have he : (1:ℝ) ≤ (X : ℝ)^ζ := by
        simpa using Real.rpow_le_rpow_of_exponent_le hX1.le hζ.le
      have hpos : 0 < (↑(u*d) : ℝ) := by exact_mod_cast b0
      have hle := (le_div_iff₀ hpos).mp (he.trans hh)
      exact_mod_cast (show (↑(u*d) : ℝ) ≤ (X : ℝ) from by simpa using hle))
    (by
      rintro ⟨t,u,d,i⟩ hq
      obtain ⟨hu,hd⟩ := (mem_classTestKeys _ _ _ _ _ _ _).mp hq
      exact classTestDirect_support_and_norm _ X L top cm cp η hX0 hL hSu hSl
        (fun t r => (hCoef t r).2) (fun t r => (hCoef t r).1.trans (hAmp t)) hTopo
        hXη t u d i (hDpos t d hd))
  refine ⟨good,hGood,hCard,?_⟩
  intro Y hY
  obtain ⟨hE,hExc⟩ := hAll Y hY
  refine ⟨?_,hExc⟩
  intro t u d hu hd
  have herr (i : Fin 4) := hE (t,u,d,i) ((mem_classTestKeys βc U D t u d i).mpr ⟨hu,hd⟩)
  have hs := hD t d hd
  have hd0 := hDpos t d hd
  have hc0 : 0 < concreteCut β τ X t := by
    have h : (1 : ℝ) ≤ (X : ℝ)^tt t := by simpa using Real.rpow_le_rpow_of_exponent_le hX1.le (ht t).le
    exact (Nat.le_floor (by simpa using h) : 1 ≤ concreteCut β τ X t)
  have hV0 : 0 ≤ concreteV β τ X t := by
    unfold concreteV GreavesMertens.smallPrimeProduct GreavesMertens.primeProduct
    exact prod_nonneg fun p hp => sub_nonneg.mpr (div_le_one_of_le₀
      (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos) (by positivity))
  have hEq := actualClass_centers_from_tests (cm t).support (cp t).support (top t) (cm t) (cp t)
    (X := X) (Y := Y) hβc hu (classLabel_positive hu) hs.1 (by simpa [hc] using hs.2.1)
    (fun a ha => (hSu t a ha).1) (fun a ha => by simpa [hc] using (hSu t a ha).2.2)
    (fun r hr => by simpa [hc] using (hTopo t r hr).2.2)
    (fun v => by simpa [plonk_support_self,hc,concreteCut,tt] using (hPoint t v).1)
    (fun v => by simpa [plonk_support_self,hc,concreteCut,tt] using (hPoint t v).2)
    (ε t) 1 1 (C t) (concreteV β τ X t) (stepScale X u d^(3/4 : ℝ))
    (hε t).le (by norm_num) hV0
    (by simpa [concreteV,tt,plonk_support_self] using hm t)
    (by simpa [concreteV,tt,plonk_support_self] using hp t)
    (by
      rw [one_mul,hc]
      exact (squareTestMean_le _ X d hc0 hd0).trans
        ((hErrSize t).1 d hs.1 (by exact_mod_cast hDle t d hd) hs.2.1))
    (hW t (top t) (hTop t) d hd0 hs.2.2)
    ((hErrSize t).2 (stepScale X u d) (hS t u d hu hd))
    (by simpa [cfs,classTestCoeffsDirect,classTestCoeffs,classTestLen,plonk_support_self] using herr 0)
    (by simpa [cfs,classTestCoeffsDirect,classTestCoeffs,classTestLen,plonk_support_self] using herr 1)
    (by simpa [cfs,classTestCoeffsDirect,classTestCoeffs,classTestLen] using herr 2)
    (by simpa [cfs,classTestCoeffsDirect,classTestCoeffs,classTestLen] using herr 3)
  norm_num at hEq
  refine ⟨hEq.1,hEq.2.trans ?_⟩
  have hc₁ : (1+ε t)*C t+1 ≤ classWallConstant (tt t) := by
    have h := mul_le_mul_of_nonneg_right (show 1+ε t ≤ 2 by linarith [hε1 t]) (hC t).le
    rw [hCW]
    linarith
  have hT : 0 ≤ ε t * classScale X u (concreteV β τ X t) := by
    have he := (hε t).le
    unfold classScale
    positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc₁ hT) (by positivity)

end GreavesFinite
#print axioms GreavesFinite.R37_true_class_interval_independent
