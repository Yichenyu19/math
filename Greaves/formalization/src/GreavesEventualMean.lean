import GreavesWall

open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace GreavesQuadratic

def width (a : ℝ) := (Real.sqrt a)⁻¹

theorem eventually_width : ∀ᶠ a in atTop,
    0 < (a:ℝ) ∧ 0 < width a ∧ width a ≤ 1/6 ∧ -(width a)*a = -Real.sqrt a := by
  have h : Tendsto width atTop (𝓝 0) := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  filter_upwards [eventually_gt_atTop (0:ℝ),h.eventually_lt_const
    (show (0:ℝ) < 1/6 by norm_num)] with a ha hb
  have hs := Real.sqrt_pos.mpr ha
  refine ⟨ha, inv_pos.mpr hs, hb.le, ?_⟩
  unfold width
  field_simp
  nlinarith [Real.sq_sqrt ha.le]

theorem eventually_lower {c : ℝ → ℝ}
    (hc : IntegrableOn (fun x => c x / x) oneWindow)
    (hn : ∀ᵐ x ∂volume.restrict oneWindow, x ≤ c x) :
    ∀ᶠ a : ℝ in atTop, 1 - Real.exp (-Real.sqrt a) ≤ dMass a (width a) c := by
  filter_upwards [eventually_width] with a ha
  obtain ⟨h0, hb, hb', he⟩ := ha
  rw [← he]
  exact dMass_lower h0.le hb hb' hc hn

/-- The micromark mean estimate using the odd majorant, level-three
identity and quadratic tests. No boundary regularity or pointwise bound
on the normalized singleton density is required. -/
theorem eventually_edge_mean {c : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ → ℝ}
    (hc : IntegrableOn (fun x => c x / x) oneWindow)
    (hg : IntegrableOn (fun z => g z.1 z.2/(z.1*z.2)) unitBox plane)
    (hcn : ∀ᵐ x ∂volume.restrict oneWindow, x ≤ c x)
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
    exact hx'.1.le.trans hx
  let K := ∫ x in oneWindow, c x / x
  have hK : 0 ≤ K := by
    apply integral_nonneg_of_ae
    filter_upwards [hcn0,ae_restrict_mem (μ := volume)
      (show MeasurableSet oneWindow from measurableSet_Ioo)] with x hx hx'
    exact div_nonneg hx hx'.1.le
  have htiny := eventual_small_tail K (fun a => dMass a (width a) c) (eventually_lower hc hcn)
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

#print axioms eventually_width
#print axioms eventually_lower
#print axioms eventually_edge_mean
end GreavesQuadratic
