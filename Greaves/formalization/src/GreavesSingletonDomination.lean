import GreavesStrictSplitTightness

/-! Local absolute-continuity bounds for positive pre-limit singletons. -/

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Nat.Prime Topology Interval

namespace GreavesMertens

private theorem log_ratio_lower {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hr : r ≤ 1) :
    r-l ≤ log (r/l) := by
  have hr₀ := hl.trans_le hlr
  have h := log_le_sub_one_of_pos (div_pos hl hr₀)
  rw [log_div hl.ne' hr₀.ne',← neg_sub,← log_div hr₀.ne' hl.ne'] at h
  have hh : r-l ≤ (r-l)/r :=
    (le_div_iff₀ hr₀).mpr (mul_le_of_le_one_right (sub_nonneg.mpr hlr) hr)
  have he : (r-l)/r = 1-l/r := by rw [sub_div,div_self hr₀.ne']
  linarith only [hh,he,h]

private theorem weighted_constant_bound {P : Type*} (J : Finset P) (θ g : P → ℝ)
    {d k m : ℝ} (hm : 0 < m) (hmass : m ≤ ∑ p ∈ J, θ p)
    (hθ : ∀ p ∈ J, 0 ≤ θ p) (hbound : ∑ p ∈ J, θ p*g p ≤ 1)
    (hpoint : ∀ p ∈ J, d ≤ g p+k) :
    d ≤ 1/m+k := by
  let A := ∑ p ∈ J, θ p
  have hA := hm.trans_le hmass
  have hs : (d-k)*A ≤ ∑ p ∈ J, θ p*g p := by
    rw [mul_comm,Finset.sum_mul]
    exact Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (by linarith only [hpoint _ hp]) (hθ _ hp)
  have hh := (le_div_iff₀ hA).mpr (hs.trans hbound)
  have hc := one_div_le_one_div_of_le hm hmass
  linarith only [hh,hc]

/-- A three-atom kernel whose three two-atom coefficients and top
coefficient vanish has its exact three-singleton form. -/
private theorem three_singleton_kernel {P : Type*} [DecidableEq P] (c : Finset P → ℝ)
    (p q z : P) (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z)
    (hc₁ : c {p,q} = 0) (hc₂ : c {p,z} = 0) (hc₃ : c {q,z} = 0) (hc₄ : c {p,q,z} = 0) :
    coefficientKernel c {p,q,z} =
      coefficientKernel c {p} +
      (coefficientKernel c {q}-coefficientKernel c ∅) +
      (coefficientKernel c {z}-coefficientKernel c ∅) := by
  have hp₀ : p ∉ ({q,z}:Finset P) := by simp [hpq,hpz]
  have hq₀ : q ∉ ({z}:Finset P) := by simp [hqz]
  unfold coefficientKernel
  rw [Finset.sum_powerset_insert hp₀]
  have hsingle (a : P) (f : Finset P → ℝ) :
      (∑ t ∈ ({a}:Finset P).powerset, f t) = f ∅+f {a} := by
    rw [show ({a}:Finset P) = insert a ∅ from rfl,Finset.sum_powerset_insert (by simp)]
    simp
  simp only [Finset.sum_powerset_insert hq₀,hsingle,Finset.powerset_empty,Finset.sum_singleton,
    Finset.insert_empty, hc₁,hc₂,hc₃,hc₄]
  ring

/-- Type-level linear domination of the positive pre-limit singleton
density away from the lower endpoint. This is distinct from taking
the positive part of a weak limit. -/
theorem actual_positive_singleton_domination {ι : Type*} {F : Filter ι}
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
    (hnorm : ∀ᶠ j in F, correctionBudget (D j) (S j) (E j) (θ j) (coef j) ≤ 1)
    {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/2) :
    ∀ᶠ j in F, ∀ p ∈ smallPrimes (D j) (S j) (E j), v ≤ primePosition (D j) p →
      max (coefficientKernel (coef j) {p}) 0 ≤ 56/v := by
  have hε : 0 < v/32 := by positivity
  filter_upwards [hvalid,hlevel,hallowed,hnorm,hD.eventually (eventually_gt_atTop (1:ℝ)),
    hΔ.eventually (gt_mem_nhds (show (0:ℝ) < v/8 by positivity)),
    hB.eventually (eventually_ge_atTop (3:ℝ)),
    hh₀.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    hD.eventually (deleted_actual_band_eventually (show (0:ℝ)<1/2 by norm_num) hε)]
    with j hj hlev hall hnn hjD hjΔ hjB hjcut hjBoxes p hp hvp
  let R := retainedPrimes (D j) (S j) (E j)
  let x := primePosition (D j)
  let g (q : ℕ) := coefficientKernel (coef j) ∅ - coefficientKernel (coef j) {q}
  let w (p : ℕ) := θ j p/(1-θ j p)
  obtain ⟨hpR,hpx⟩ := Finset.mem_filter.mp hp
  have hpv : v ≤ x p := hvp
  have hp5 : x p ≤ 1/2 := hpx
  have hx (q : ℕ) : 0 ≤ x q := div_nonneg (log_natCast_nonneg _) (log_pos hjD).le
  have hθ₀ (q : ℕ) (hq : q ∈ R) : 0 ≤ θ j q :=
    (by positivity : 0 ≤ 1/((q:ℝ)+1)).trans (hj.2.2.2 q hq).1
  have hw (q : ℕ) (hq : q ∈ R) : 0 ≤ w q := by
    have hP := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hq).1
    have hp₂ : (2:ℝ) ≤ q := by exact_mod_cast hP.two_le
    have hp₀ : (0:ℝ) < q := by linarith
    have hθ₁ := (hj.2.2.2 q hq).2.trans_lt ((div_lt_iff₀ hp₀).mpr (show 1 < 1*(q:ℝ) by linarith))
    exact div_nonneg (hθ₀ q hq) (sub_nonneg.mpr hθ₁.le)
  let l₁ := 1-(x p-v/16)
  let r₁ := 1-(x p-v/8)
  let l₂ := 1-v/3
  let r₂ := 1-v/4
  let K (l r : ℝ) := primeBand (D j^l) (D j^r) \ (S j ∪ E j)
  have hl₁ : 1/2 ≤ l₁ := by dsimp [l₁]; linarith
  have hr₁ : r₁ ≤ 1 := by dsimp [r₁]; linarith
  have hl₂ : 1/2 ≤ l₂ := by dsimp [l₂]; linarith
  have hr₂ : r₂ ≤ 1 := by dsimp [r₂]; linarith
  have hK (l r : ℝ) (hr : r ≤ 1) (q : ℕ) (hq : q ∈ K l r) : q ∈ R ∧ l < x q ∧ x q ≤ r := by
    change q ∈ primeBand (D j^l) (D j^r) \ (S j ∪ E j) at hq
    rw [← atomBand_retainedPrimes_eq hjD hr] at hq
    exact Finset.mem_filter.mp hq
  have hbox (l r : ℝ) (hl : 1/2 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
      r-l-v/32 ≤ ∑ q ∈ K l r, θ j q := by
    have hh := (hjBoxes hl hlr hr hjcut.le (S j) (E j) hj.1 hj.2.1 hj.2.2.1 (θ j)
      (fun q hq => hj.2.2.2 q (hK l r hr q hq).1)).1
    have hlog := log_ratio_lower (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hl) hlr hr
    exact (by linarith only [hlog,(abs_lt.mp hh).1])
  have hlow₁ : v/32 ≤ ∑ q ∈ K l₁ r₁, θ j q := by
    have h := hbox l₁ r₁ hl₁ (by dsimp [l₁,r₁]; linarith) hr₁
    dsimp [l₁,r₁] at h
    linarith only [h]
  have hlow₂ : v/24 ≤ ∑ q ∈ K l₂ r₂, θ j q := by
    have h := hbox l₂ r₂ hl₂ (by dsimp [l₂,r₂]; linarith) hr₂
    dsimp [l₂,r₂] at h
    linarith only [h,hv]
  have hBudgetSingle (l r : ℝ) (hl : 1/2 ≤ l) (hr : r ≤ 1) :
      ∑ q ∈ K l r, θ j q*max (g q) 0 ≤ 1 := by
    refine le_trans ?_ hnn
    unfold correctionBudget
    have hs : K l r ⊆ largePrimes (D j) (S j) (E j) := fun q hq =>
      Finset.mem_filter.mpr ⟨(hK l r hr q hq).1,hl.trans_lt (hK l r hr q hq).2.1⟩
    let H := smallPrimes (D j) (S j) (E j)
    calc
      _ ≤ ∑ q ∈ K l r, θ j q*(∑ T ∈ H.powerset, (∏ p ∈ T,w p)*
          |coefficientKernel (coef j) T-coefficientKernel (coef j) (insert q T)|) := by
        apply Finset.sum_le_sum
        intro q hq
        apply mul_le_mul_of_nonneg_left _ (hθ₀ q (hK l r hr q hq).1)
        have he : (∅ : Finset ℕ) ∈ H.powerset := by simp
        have hh := Finset.single_le_sum
          (f:=fun T : Finset ℕ => (∏ p ∈ T,w p)*|coefficientKernel (coef j) T-
            coefficientKernel (coef j) (insert q T)|)
          (fun T hT => mul_nonneg (Finset.prod_nonneg fun p hp' => hw p
            ((Finset.mem_filter.mp ((Finset.mem_powerset.mp hT) hp')).1)) (abs_nonneg _)) he
        simp only [Finset.prod_empty,one_mul] at hh
        change |g q| ≤ _ at hh
        exact (max_le (le_abs_self _) (abs_nonneg _)).trans hh
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun q hq _ =>
        mul_nonneg (hθ₀ q (Finset.mem_filter.mp hq).1)
          (Finset.sum_nonneg fun T hT => mul_nonneg (Finset.prod_nonneg fun p hp' => hw p
            ((Finset.mem_filter.mp ((Finset.mem_powerset.mp hT) hp')).1)) (abs_nonneg _)))
  have hpqz (q z : ℕ) (hq : q ∈ K l₁ r₁) (hz : z ∈ K l₂ r₂) :
      max (coefficientKernel (coef j) {p}) 0 ≤ max (g q) 0+max (g z) 0 := by
    obtain ⟨hqR,hql,hqr⟩ := hK l₁ r₁ hr₁ q hq
    obtain ⟨hzR,hzl,hzr⟩ := hK l₂ r₂ hr₂ z hz
    have hq5 := hl₁.trans_lt hql
    have hz5 := hl₂.trans_lt hzl
    have hpq : p ≠ q := fun h => by linarith only [h ▸ hp5,hq5]
    have hpz : p ≠ z := fun h => by linarith only [h ▸ hp5,hz5]
    have hqz : q ≠ z := fun h => by
      dsimp [l₂,r₁] at hzl hqr
      linarith only [h ▸ hqr,hzl,hpv,hv]
    have hfull : ({p,q,z}:Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr
      ⟨hpR,Finset.insert_subset_iff.mpr ⟨hqR,Finset.singleton_subset_iff.mpr hzR⟩⟩
    have hA : 1 < x p+x q := by dsimp [l₁] at hql; linarith only [hql,hv]
    have hB' : 1 < x p+x z := by dsimp [l₂] at hzl; linarith only [hzl,hpv,hv]
    have hC : 1 < x q+x z := by linarith only [hq5,hz5]
    have hsum : ∑ k ∈ ({p,q,z}:Finset ℕ), x k = x p+x q+x z := by
      rw [Finset.sum_insert (by simp [hpq,hpz]),Finset.sum_pair hqz]
      ring
    have hc₁ : coef j {p,q} = 0 := hlev _ (Finset.insert_subset_iff.mpr ⟨hpR,Finset.singleton_subset_iff.mpr hqR⟩)
      (by rwa [Finset.sum_pair hpq])
    have hc₂ : coef j {p,z} = 0 := hlev _ (Finset.insert_subset_iff.mpr ⟨hpR,Finset.singleton_subset_iff.mpr hzR⟩)
      (by rwa [Finset.sum_pair hpz])
    have hc₃ : coef j {q,z} = 0 := hlev _ (Finset.insert_subset_iff.mpr ⟨hqR,Finset.singleton_subset_iff.mpr hzR⟩)
      (by rwa [Finset.sum_pair hqz])
    have hc₄ : coef j {p,q,z} = 0 := hlev _ hfull (by rw [hsum]; linarith only [hA,hx z])
    have hcard : ({p,q,z}:Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hpq,hpz]),Finset.card_pair hqz]
    have hW := hall _ hfull
    rw [hsum,hcard] at hW
    norm_num at hW
    have hm : coefficientKernel (coef j) {p,q,z} ≤ 0 :=
      hW (by linarith only [hp5,hqr,hr₁,hzr,hr₂,hjB])
        (by dsimp [r₁,r₂] at hqr hzr; linarith only [hqr,hzr,hjΔ])
    have hd : coefficientKernel (coef j) {p} ≤ g q+g z := by
      rw [three_singleton_kernel _ _ _ _ hpq hpz hqz hc₁ hc₂ hc₃ hc₄] at hm
      dsimp [g]
      linarith only [hm]
    exact max_le (hd.trans (add_le_add (le_max_left ..) (le_max_left ..)))
      (add_nonneg (le_max_right ..) (le_max_right ..))
  have h₁ q (hq : q ∈ K l₁ r₁) : max (coefficientKernel (coef j) {p}) 0 ≤ max (g q) 0+1/(v/24) := by
    have h := weighted_constant_bound (K l₂ r₂) (θ j) (fun z => max (g z) 0)
      (show 0<v/24 by positivity) hlow₂ (fun z hz => hθ₀ z (hK l₂ r₂ hr₂ z hz).1)
      (hBudgetSingle l₂ r₂ hl₂ hr₂) (fun z hz => by simpa only [add_comm] using hpqz q z hq hz)
    simpa only [add_comm] using h
  have h := weighted_constant_bound (K l₁ r₁) (θ j) (fun q => max (g q) 0)
    (show 0<v/32 by positivity) hlow₁ (fun q hq => hθ₀ q (hK l₁ r₁ hr₁ q hq).1)
    (hBudgetSingle l₁ r₁ hl₁ hr₁) h₁
  convert h using 1
  field_simp [hv.ne']
  ring

#print axioms actual_positive_singleton_domination

end GreavesMertens

#print axioms GreavesMertens.log_ratio_lower

#print axioms GreavesMertens.weighted_constant_bound

#print axioms GreavesMertens.three_singleton_kernel
