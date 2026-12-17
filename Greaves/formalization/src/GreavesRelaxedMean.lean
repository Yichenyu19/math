import GreavesUpperExclusion

open Filter MeasureTheory Set GreavesSecondOrder
open scoped Topology
noncomputable section
namespace GreavesQuadratic

/-- A fixed positive slack eliminates the final compactness argument on upper kernels. -/
def slope : ℝ := 9999/10000

theorem incompatible_relaxed_budget (d : ℝ → ℝ)
    (hd : ∀ᶠ a : ℝ in atTop, slope * (1 - Real.exp (-Real.sqrt a)) ≤ d a)
    (hbudget : ∀ᶠ a : ℝ in atTop,
      let ε : ℝ := 1/10000
      let b : ℝ := (Real.sqrt a)⁻¹
      d a * (1 - Real.exp (-a)) * Real.log (1+ε) +
        d a * ε * ((1/2-ε)^2/2 - 3*b/2) / 162 ≤ ε+b+1/a) : False := by
  let ε : ℝ := 1/10000
  let b (a : ℝ) := (Real.sqrt a)⁻¹
  let F (a : ℝ) := (1 - Real.exp (-a)) * Real.log (1+ε) +
        ε * ((1/2-ε)^2/2 - 3*b a/2) / 162
  let K := Real.log (1+ε) + ε*(1/2-ε)^2/324
  have hK : ε < slope*K := by
    have he : 0 < 1+ε := by dsimp [ε]; norm_num
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr he)
    rw [Real.log_inv] at hl
    have hnum : ε < slope*(1 - (1+ε)⁻¹ + ε*(1/2-ε)^2/324) := by dsimp [slope,ε]; norm_num
    dsimp [K,slope] at *
    linarith only [hl,hnum]
  have heps : 0 < ε := by dsimp [ε]; norm_num
  have hexp : Tendsto (fun a : ℝ => Real.exp (-a)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hexp' : Tendsto (fun a : ℝ => Real.exp (-Real.sqrt a)) atTop (𝓝 0) :=
    hexp.comp Real.tendsto_sqrt_atTop
  have hb : Tendsto b atTop (𝓝 0) := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hc : Tendsto (fun a : ℝ => 1/a) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0))
  have hF : Tendsto F atTop (𝓝 K) := by
    have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp |>.mul_const (Real.log (1+ε))
    have h₂ := (tendsto_const_nhds (x := ((1/2-ε)^2/2))).sub
      ((hb.const_mul (3 : ℝ)).div_const (2 : ℝ))
    have h₃ := (h₂.const_mul ε).div_const (162 : ℝ)
    have hs := h₁.add h₃
    change Tendsto F atTop _ at hs
    convert hs using 2
    dsimp [K]
    ring
  have hlow : Tendsto (fun a : ℝ => slope * (1 - Real.exp (-Real.sqrt a)) * F a) atTop (𝓝 (slope*K)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp').const_mul slope).mul hF
  have hright : Tendsto (fun a : ℝ => ε+b a+1/a) atTop (𝓝 ε) := by
    simpa using ((tendsto_const_nhds (x := ε)).add hb).add hc
  have hK0 : 0 < K := by unfold slope at hK; linarith
  have hev := hF.eventually_const_lt hK0
  have horder : ∀ᶠ a : ℝ in atTop, slope * (1 - Real.exp (-Real.sqrt a)) * F a ≤ ε+b a+1/a := by
    filter_upwards [hev, hd, hbudget] with a ha hd' hbudget'
    have hs := mul_le_mul_of_nonneg_right hd' ha.le
    have hupper : d a * F a ≤ ε+b a+1/a := by
      dsimp only [F, b]
      dsimp only at hbudget'
      change d a * (1 - Real.exp (-a)) * Real.log (1+ε) +
        d a * ε * ((1/2-ε)^2/2 - 3*(Real.sqrt a)⁻¹/2) / 162 ≤
          ε+(Real.sqrt a)⁻¹+1/a at hbudget'
      nlinarith only [hbudget']
    exact hs.trans hupper
  exact hK.not_ge (le_of_tendsto_of_tendsto hlow hright horder)


theorem dMass_lower_relaxed {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hb' : b ≤ 1/6)
    {c : ℝ → ℝ} (hc : IntegrableOn (fun x => c x / x) oneWindow)
    (hn : ∀ᵐ x ∂volume.restrict oneWindow, slope*x ≤ c x) :
    slope * (1 - Real.exp (-b*a)) ≤ dMass a b c := by
  have hsub : Ioo 0 b ⊆ oneWindow := by
    intro x hx
    exact ⟨hx.1, hx.2.trans_le (by linarith)⟩
  let f : ℝ → ℝ := fun x => a * Real.exp (-x*a)
  have hf : Continuous f := by unfold f; fun_prop
  have hd : ∀ x ∈ uIcc 0 b, HasDerivAt (fun y => -Real.exp (-y*a)) (f x) x := by
    intro x _
    convert (((hasDerivAt_id x).neg.mul_const a).exp.neg) using 1
    · rfl
    · dsimp [f]; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf.intervalIntegrable 0 b)
  rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo] at h
  simp only [neg_zero, zero_mul, Real.exp_zero] at h
  rw [show 1 - Real.exp (-b*a) = ∫ x in Ioo 0 b, f x by linarith]
  rw [← integral_const_mul]
  apply integral_mono_ae (((hf.integrableOn_Icc).mono_set Ioo_subset_Icc_self).integrable.const_mul slope)
    ((Wone_integrable ha hc).mono_set hsub).integrable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset hsub hn] with x hx hcx
  have hx0 : 0 < x := hx.1
  calc
    slope * f x = W a x * (slope*x) := by dsimp [f,W]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hcx (W_nonneg ha hx0.le)


theorem eventual_relaxed_tail (K : ℝ) (d : ℝ → ℝ)
    (hd : ∀ᶠ a : ℝ in atTop, slope * (1 - Real.exp (-Real.sqrt a)) ≤ d a) :
    ∀ᶠ a : ℝ in atTop, 0 < d a ∧ 2 * a * Real.exp (-Real.sqrt a) * K ≤ d a := by
  have h0 : Tendsto (fun a : ℝ => Real.exp (-Real.sqrt a)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp Real.tendsto_sqrt_atTop)
  have h1 : Tendsto (fun a : ℝ => a * Real.exp (-Real.sqrt a)) atTop (𝓝 0) := by
    refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
    simp only [Function.comp_apply, Real.sq_sqrt ha]
  have h2 : Tendsto (fun a : ℝ => 2 * a * Real.exp (-Real.sqrt a) * K) atTop (𝓝 0) := by
    simpa only [mul_assoc, mul_zero, zero_mul] using (h1.const_mul 2).mul_const K
  filter_upwards [hd, h0.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    h2.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)] with a ha hb hc
  unfold slope at ha
  constructor <;> linarith


theorem eventually_relaxed_lower {c : ℝ → ℝ}
    (hc : IntegrableOn (fun x => c x / x) oneWindow)
    (hn : ∀ᵐ x ∂volume.restrict oneWindow, slope*x ≤ c x) :
    ∀ᶠ a : ℝ in atTop, slope * (1 - Real.exp (-Real.sqrt a)) ≤ dMass a (width a) c := by
  filter_upwards [eventually_width] with a ha
  obtain ⟨h0, hb, hb', he⟩ := ha
  rw [← he]
  exact dMass_lower_relaxed h0.le hb hb' hc hn

/-- The micromark mean estimate using the odd majorant, level-three
identity and quadratic tests. No boundary regularity or pointwise bound
on the normalized singleton density is required. -/
theorem eventually_relaxed_edge_mean {c : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ → ℝ}
    (hc : IntegrableOn (fun x => c x / x) oneWindow)
    (hg : IntegrableOn (fun z => g z.1 z.2/(z.1*z.2)) unitBox plane)
    (hcn : ∀ᵐ x ∂volume.restrict oneWindow, slope*x ≤ c x)
    (hgn : ∀ᵐ z ∂plane.restrict unitBox, 0 ≤ g z.1 z.2)
    (hzero : ∀ᵐ z ∂plane.restrict unitBox, z.1+z.2 < 1/2 → g z.1 z.2 = 0)
    (hm : Measurable (pairGap c g))
    (hod : ∀ᵐ t ∂volume.restrict (Ioo (1:ℝ) 2), oddSlice k t)
    (hl : ∀ b, 0 < b → b ≤ 1/6 →
      ∀ᵐ h ∂volume.restrict (Ioo (0:ℝ) (1/2)), triLevelSquare c g k b h)
    (ht : ∀ b, 0 < b → b ≤ 1/6 → pairTests c g b) :
    ∀ᶠ a : ℝ in atTop,
      0 < dMass a (width a) c ∧ 1/2 ≤ edgeMean a (width a) c g ∧
        edgeMean a (width a) c g ≤ 1/2+width a := by
  have hcn0 : ∀ᵐ x ∂volume.restrict oneWindow, 0 ≤ c x := by
    filter_upwards [hcn,ae_restrict_mem (μ := volume)
      (show MeasurableSet oneWindow from measurableSet_Ioo)] with x hx hx'
    exact (mul_nonneg (by norm_num [slope] : (0:ℝ) ≤ slope) hx'.1.le).trans hx
  let K := ∫ x in oneWindow, c x / x
  have hK : 0 ≤ K := by
    apply integral_nonneg_of_ae
    filter_upwards [hcn0,ae_restrict_mem (μ := volume)
      (show MeasurableSet oneWindow from measurableSet_Ioo)] with x hx hx'
    exact div_nonneg hx hx'.1.le
  have htiny := eventual_relaxed_tail K (fun a => dMass a (width a) c) (eventually_relaxed_lower hc hcn)
  filter_upwards [eventually_width,htiny] with a ha hsmall
  obtain ⟨h0, hb, hb', he⟩ := ha
  obtain ⟨hd,htail⟩ := hsmall
  have hw := wall_of_odd_slices hb' hc hg hod (hl _ hb hb')
  have hsq := square_cost h0.le hb hb' hc hg hcn0 hgn hzero hm hw (ht _ hb hb')
  rw [he] at hsq
  have hxl : a * Real.exp (-Real.sqrt a) * K ≤ dMass a (width a) c := by
    nlinarith only [htail,show (0 : ℝ) ≤ a*Real.exp (-Real.sqrt a)*K by positivity]
  have hE : 0 ≤ edgeMass a (width a) g := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (window_unit hb') hgn,
      ae_restrict_mem (μ := plane) (show MeasurableSet (window (width a)) from
        measurableSet_Ioo.prod measurableSet_Ioo)] with z hz hz'
    exact mul_nonneg (W_nonneg h0.le hz'.1.1.le) hz
  refine ⟨hd, le_add_of_nonneg_right (div_nonneg hE hd.le), ?_⟩
  apply add_le_add_right
  apply (div_le_iff₀ hd).mpr
  have hmul := mul_le_mul_of_nonneg_left hxl hb.le
  unfold K at hmul
  linarith only [hmul, hsq]


theorem cardinal_relaxed_mean {K : Kernel} (h0 : K 0 Fin.elim0 = 1)
    (hm : ∀ n, Measurable (K n)) (hn : nonnegativeOnUnit K) (hl : levelOneOnUnit K)
    (hc : IntegrableOn (fun x => kernelSingleton K x / x) oneWindow)
    (hg : IntegrableOn (fun z => kernelPair K z.1 z.2/(z.1*z.2)) unitBox plane)
    (hsingle : ∀ᵐ x ∂volume.restrict oneWindow, slope*x ≤ kernelSingleton K x)
    (hzero : ∀ᵐ z ∂plane.restrict unitBox, z.1+z.2 < 1/2 → kernelPair K z.1 z.2 = 0)
    (hod : ∀ᵐ t ∂volume.restrict (Ioo (1:ℝ) 2), oddSlice (kernelTriple K) t) :
    ∀ᶠ a : ℝ in atTop,
      0 < dMass a (width a) (kernelSingleton K) ∧
      1/2 ≤ edgeMean a (width a) (kernelSingleton K) (kernelPair K) ∧
      edgeMean a (width a) (kernelSingleton K) (kernelPair K) ≤ 1/2+width a :=
  eventually_relaxed_edge_mean hc hg hsingle (pair_nonnegative hn) hzero
    (pair_gap_measurable hm) hod (fun _ _ hb => level_three_slices h0 hn hl hb)
    (fun _ hb hb' => tests_of_cardinal_kernel h0 hn hl hc hg hb hb')


#print axioms incompatible_relaxed_budget
#print axioms dMass_lower_relaxed
#print axioms eventual_relaxed_tail
#print axioms eventually_relaxed_lower
#print axioms eventually_relaxed_edge_mean
#print axioms cardinal_relaxed_mean
end GreavesQuadratic
