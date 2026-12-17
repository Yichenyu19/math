import GreavesPrimeSingletonTightness
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Derive singleton retention from actual level-one coefficients and
the forbidden sign, not from an asserted limiting tightness. -/

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Nat.Prime Topology Interval

namespace GreavesMertens

noncomputable def coefficientKernel {P : Type*} (coef : Finset P → ℝ) (T : Finset P) : ℝ :=
  ∑ A ∈ T.powerset, coef A

theorem levelOne_first_difference_ignores {P : Type*} [DecidableEq P]
    (x : P → ℝ) (coef : Finset P → ℝ) (q p : P) {T : Finset P}
    (hpq : q ≠ p) (hq : q ∉ T) (hp : p ∉ T)
    (hhigh : ∀ a ∈ T, 1-x q < x a)
    (hx : ∀ a ∈ T, 0 ≤ x a) (hxp : 0 ≤ x p) (hxq : 0 ≤ x q)
    (hlevel : ∀ A ⊆ insert q (insert p T), 1 < ∑ a ∈ A, x a → coef A = 0) :
    coefficientKernel coef (insert p T) - coefficientKernel coef (insert q (insert p T)) =
      coefficientKernel coef {p} - coefficientKernel coef (insert q {p}) := by
  have hqT : q ∉ insert p T := fun h => (Finset.mem_insert.mp h).elim hpq hq
  have hqp : q ∉ ({p}:Finset P) := by simpa
  unfold coefficientKernel
  rw [Finset.sum_powerset_insert hqT,Finset.sum_powerset_insert hqp]
  simp only [sub_add_cancel_left]
  congr 1
  symm
  apply Finset.sum_subset (Finset.powerset_mono.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
  intro A hA hAp
  have hAT := Finset.mem_powerset.mp hA
  obtain ⟨a,ha,hap⟩ := Finset.not_subset.mp (fun h => hAp (Finset.mem_powerset.mpr h))
  have hpa : a ≠ p := by simpa using hap
  have haT : a ∈ T := Finset.mem_insert.mp (hAT ha) |>.resolve_left hpa
  have haq : a ≠ q := fun r => hq (r ▸ haT)
  have hsub : {a,q} ⊆ insert q A := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [ha]
  have hs : insert q A ⊆ insert q (insert p T) := Finset.insert_subset_insert _ hAT
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub (f:=x) (fun k hk _ => by
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact hxq
    · rcases Finset.mem_insert.mp (hAT hk) with rfl|hk
      · exact hxp
      · exact hx _ hk)
  rw [Finset.sum_pair haq] at hh
  exact hlevel _ hs (by linarith only [hh,hhigh _ haT])

noncomputable def smallPrimes (D : ℝ) (S E : Finset ℕ) : Finset ℕ :=
  (retainedPrimes D S E).filter (fun p => primePosition D p ≤ 1/2)

noncomputable def largePrimes (D : ℝ) (S E : Finset ℕ) : Finset ℕ :=
  (retainedPrimes D S E).filter (fun p => (1/2 : ℝ) < primePosition D p)

noncomputable def singletonPositiveMass (D : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ)
    (coef : Finset ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ p ∈ (smallPrimes D S E).filter (fun p => primePosition D p < u),
    (θ p/(1-θ p))*max (coefficientKernel coef {p}) 0

noncomputable def correctionBudget (D : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ)
    (coef : Finset ℕ → ℝ) : ℝ :=
  ∑ q ∈ largePrimes D S E, θ q * (∑ T ∈ (smallPrimes D S E).powerset,
    (∏ p ∈ T, θ p/(1-θ p))*|coefficientKernel coef T-coefficientKernel coef (insert q T)|)

/-- One fixed positive cutoff: the true R36 level condition and the
packet sign imply the pairing estimate defining the tightness budget. -/
theorem actual_singleton_tightness_budget {D v Δ B : ℝ} (hD : 1 < D) (hv : 0 < v) (hv' : v ≤ 1/2)
    (hΔ : Δ < v/2) (hB : 2 ≤ B)
    (S E : Finset ℕ) (θ : ℕ → ℝ) (coef : Finset ℕ → ℝ)
    (hθ : ∀ p ∈ retainedPrimes D S E, 1/((p:ℝ)+1) ≤ θ p ∧ θ p ≤ 1/(p:ℝ))
    (hlevel : ∀ A ⊆ retainedPrimes D S E, 1 < ∑ p ∈ A, primePosition D p → coef A = 0)
    (hallowed : ∀ A ⊆ retainedPrimes D S E, (∑ p ∈ A, primePosition D p) < B →
      1+Δ < (A.card:ℝ) - ∑ p ∈ A, primePosition D p → coefficientKernel coef A ≤ 0) :
    singletonPositiveMass D S E θ coef (v/2)*largeSingletonAverage D v S E θ ≤
      correctionBudget D S E θ coef := by
  classical
  let R := retainedPrimes D S E
  let Q := smallPrimes D S E
  let J := primeBand (D^(1/2:ℝ)) (D^(1-v)) \ (S ∪ E)
  let x := primePosition D
  let d (p : ℕ) := coefficientKernel coef {p}
  let b (q : ℕ) := 1-x q
  let w (p : ℕ) := θ p/(1-θ p)
  let C (q : ℕ) (T : Finset ℕ) := coefficientKernel coef T - coefficientKernel coef (insert q T)
  have hDj : 1-v ≤ 1 := by linarith
  have hdl := log_pos hD
  have hJ (q : ℕ) (hq : q ∈ J) : q ∈ R ∧ 1/2 < x q ∧ x q ≤ 1-v := by
    change q ∈ primeBand (D^(1/2:ℝ)) (D^(1-v)) \ (S ∪ E) at hq
    rw [← atomBand_retainedPrimes_eq hD hDj] at hq
    exact Finset.mem_filter.mp hq
  have hQ (p : ℕ) (hp : p ∈ Q) : p ∈ R ∧ x p ≤ 1/2 := Finset.mem_filter.mp hp
  have hx (p : ℕ) : 0 ≤ x p := div_nonneg (log_natCast_nonneg _) hdl.le
  have hθ₀ (p : ℕ) (hp : p ∈ R) : 0 ≤ θ p :=
    (by positivity : 0 ≤ 1/((p:ℝ)+1)).trans (hθ p hp).1
  have hw (p : ℕ) (hp : p ∈ R) : 0 ≤ w p := by
    have hP := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
    have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hP.two_le
    have hp₀ : (0:ℝ) < p := by linarith
    have hθ₁ := (hθ p hp).2.trans_lt ((div_lt_iff₀ hp₀).mpr (show 1 < 1*(p:ℝ) by linarith))
    exact div_nonneg (hθ₀ p hp) (sub_nonneg.mpr hθ₁.le)
  have hpair (q : ℕ) (hq : q ∈ J) (p : ℕ) (hp : p ∈ Q) (hpv : x p < v/2) : d p ≤ C q {p} := by
    obtain ⟨hqR,hqL,hqu⟩ := hJ q hq
    obtain ⟨hpR,hpL⟩ := hQ p hp
    have hne : q ≠ p := fun h => by linarith only [h ▸ hqL,hpL]
    have hs : ({q,p}:Finset ℕ) ⊆ R := by simpa [Finset.insert_subset_iff] using And.intro hqR hpR
    have h := hallowed _ hs
    rw [Finset.sum_pair hne,Finset.card_pair hne] at h
    norm_num at h
    have hn := h (by linarith only [hB,hqu,hpv,hv]) (by linarith only [hqu,hpv,hΔ])
    change coefficientKernel coef {p} ≤ coefficientKernel coef {p}-coefficientKernel coef {q,p}
    linarith only [hn]
  have hignore (q : ℕ) (hq : q ∈ J) (p : ℕ) (hp : p ∈ Q) (hpv : x p < v/2)
      (T : Finset ℕ) (hT : T ∈ (Q.filter (fun p => b q < x p)).powerset) :
      C q (insert p T) = C q {p} := by
    obtain ⟨hqR,hqL,hqu⟩ := hJ q hq
    obtain ⟨hpR,hpL⟩ := hQ p hp
    have hRT (k : ℕ) (hk : k ∈ T) : k ∈ R ∧ x k ≤ 1/2 ∧ b q < x k := by
      obtain ⟨hkQ,hkb⟩ := Finset.mem_filter.mp ((Finset.mem_powerset.mp hT) hk)
      exact ⟨(hQ k hkQ).1,(hQ k hkQ).2,hkb⟩
    refine levelOne_first_difference_ignores x coef q p
      (fun h => by linarith only [h ▸ hqL,hpL])
      (fun hqT => by linarith only [(hRT q hqT).2.1,hqL])
      (fun hpT => by have hh := (hRT p hpT).2.2; dsimp [b] at hh; linarith only [hh,hqu,hpv,hv])
      (fun k hk => (hRT k hk).2.2) (fun k _ => hx k) (hx p) (hx q) ?_
    intro A hA
    apply hlevel A (hA.trans ?_)
    exact Finset.insert_subset_iff.mpr ⟨hqR,Finset.insert_subset_iff.mpr ⟨hpR,fun k hk => (hRT k hk).1⟩⟩
  have hfactor (q : ℕ) :
      localOddsProduct D (b q) (1/2) (S ∪ E) θ = ∏ p ∈ Q.filter (fun p => b q < x p), (1+w p) := by
    unfold localOddsProduct
    rw [← atomBand_retainedPrimes_eq hD (by norm_num : (1/2:ℝ)≤1)]
    rw [show atomBand (retainedPrimes D S E) (primePosition D) (b q) (1/2) =
        Q.filter (fun p => b q < x p) by
      ext p
      simp only [atomBand,Q,smallPrimes,x,Finset.mem_filter]
      tauto]
  have hM : (∑ q ∈ J, θ q*(∑ T ∈ Q.powerset, (∏ p ∈ T, w p)*|C q T|)) ≤
      correctionBudget D S E θ coef := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      exact Finset.mem_filter.mpr ⟨(hJ q hq).1,(hJ q hq).2.1⟩
    · intro q hq _
      exact mul_nonneg (hθ₀ q (Finset.mem_filter.mp hq).1) (Finset.sum_nonneg fun T hT =>
        mul_nonneg (Finset.prod_nonneg fun p hp => hw p ((hQ p ((Finset.mem_powerset.mp hT) hp)).1))
          (abs_nonneg _))
  have h := singleton_tightness_finite Q J x w d b θ C (u:=v/2) (h:=v) (by linarith)
    (fun p hp => hw p (hQ p hp).1) (fun q hq => hθ₀ q (hJ q hq).1)
    (fun q hq => by have hh := (hJ q hq).2.2; dsimp [b]; linarith) hpair hignore hM
  simpa only [singletonPositiveMass,largeSingletonAverage,hfactor,Q,J,x,w,d,b] using h

/-- Actual R36 lower-end tightness for the positive pre-limit singleton
measures of any normalized violating kernel sequence. No exchange of
the positive part with a signed weak limit occurs. -/
theorem actual_positive_singleton_tightness {ι : Type*} {F : Filter ι}
    (D h₀ Δ B : ι → ℝ) (S E : ι → Finset ℕ) (θ : ι → ℕ → ℝ)
    (coef : ι → Finset ℕ → ℝ)
    (hD : Tendsto D F atTop) (hh₀ : Tendsto h₀ F (𝓝 0))
    (hΔ : Tendsto Δ F (𝓝 0)) (hB : Tendsto B F atTop)
    (hvalid : ∀ᶠ j in F, S j ⊆ Nat.primesLE ⌊D j ^ h₀ j⌋₊ ∧
      (∀ p ∈ E j, p.Prime) ∧ (∏ p ∈ E j, (p : ℝ)) ≤ D j^(4:ℝ) ∧
      ∀ p ∈ retainedPrimes (D j) (S j) (E j), 1/((p:ℝ)+1) ≤ θ j p ∧ θ j p ≤ 1/(p:ℝ))
    (hlevel : ∀ᶠ j in F, ∀ A ⊆ retainedPrimes (D j) (S j) (E j),
      1 < ∑ p ∈ A, primePosition (D j) p → coef j A = 0)
    (hallowed : ∀ᶠ j in F, ∀ A ⊆ retainedPrimes (D j) (S j) (E j),
      (∑ p ∈ A, primePosition (D j) p) < B j →
      1+Δ j < (A.card:ℝ) - ∑ p ∈ A, primePosition (D j) p → coefficientKernel (coef j) A ≤ 0)
    (hnorm : ∀ᶠ j in F, correctionBudget (D j) (S j) (E j) (θ j) (coef j) ≤ 1) :
    ∀ ε > 0, ∃ u : ℝ, 0 < u ∧ u ≤ 1/4 ∧ ∀ᶠ j in F,
      singletonPositiveMass (D j) (S j) (E j) (θ j) (coef j) u < ε := by
  apply singleton_mass_tight_of_budget (fun j => singletonPositiveMass (D j) (S j) (E j) (θ j) (coef j))
    (fun j v => largeSingletonAverage (D j) v (S j) (E j) (θ j)) 1 (by norm_num)
  · intro v hv hv'
    apply largeSingletonAverage_tendsto D h₀ S E θ hD hv hv'
    filter_upwards [hvalid,hh₀.eventually (gt_mem_nhds hv)] with j hj hcut
    exact ⟨hcut.le,hj⟩
  · intro v hv hv'
    filter_upwards [hvalid,hlevel,hallowed,hnorm,hD.eventually (eventually_gt_atTop (1:ℝ)),
      hΔ.eventually (gt_mem_nhds (show (0:ℝ) < v/2 by positivity)),
      hB.eventually (eventually_ge_atTop (2:ℝ))] with j hj hlev hall hnn hjD hjΔ hjB
    exact (actual_singleton_tightness_budget hjD hv hv' hjΔ hjB (S j) (E j) (θ j) (coef j)
      hj.2.2.2 hlev hall).trans hnn

#print axioms actual_positive_singleton_tightness
#print axioms levelOne_first_difference_ignores
#print axioms actual_singleton_tightness_budget

end GreavesMertens
