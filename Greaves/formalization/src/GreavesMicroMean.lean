import GreavesMicroWeight

open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace GreavesQuadratic

def pairGap (c : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (z : ℝ × ℝ) :=
  g (1/2-z.1) (1/2-z.2) - c (1/2-z.1) - c (1/2-z.2) + 1

def wallIdentity (c : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (b : ℝ) :=
  ∀ᵐ z ∂plane.restrict (box b), g (z.1+z.2) (1/2-z.1) +
    g (z.1+z.2) (1/2-z.2) + pairGap c g z = c (z.1+z.2)

def pairTests (c : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (b : ℝ) :=
  ∀ s : ℝ, 0 < s → 0 ≤ ∫ z in box b, Real.exp (-(z.1+z.2)*s) * pairGap c g z ∂plane

def edgeMean (a b : ℝ) (c : ℝ → ℝ) (g : ℝ → ℝ → ℝ) :=
  1/2 + edgeMass a b g / dMass a b c

theorem dMass_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hb' : b ≤ 1/6)
    {c : ℝ → ℝ} (hc : IntegrableOn (fun x => c x / x) oneWindow)
    (hn : ∀ᵐ x ∂volume.restrict oneWindow, x ≤ c x) :
    1 - Real.exp (-b*a) ≤ dMass a b c := by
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
  apply integral_mono_ae ((hf.integrableOn_Icc).mono_set Ioo_subset_Icc_self).integrable
    ((Wone_integrable ha hc).mono_set hsub).integrable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset hsub hn] with x hx hcx
  have hx0 : 0 < x := hx.1
  calc
    f x = W a x * x := by dsimp [f,W]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hcx (W_nonneg ha hx0.le)

theorem square_cost {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hb' : b ≤ 1/6)
    {c : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hc : IntegrableOn (fun x => c x / x) oneWindow)
    (hg : IntegrableOn (fun z => g z.1 z.2/(z.1*z.2)) unitBox plane)
    (hn : ∀ᵐ x ∂volume.restrict oneWindow, 0 ≤ c x)
    (hgn : ∀ᵐ z ∂plane.restrict unitBox, 0 ≤ g z.1 z.2)
    (hzero : ∀ᵐ z ∂plane.restrict unitBox, z.1+z.2 < 1/2 → g z.1 z.2 = 0)
    (hm : Measurable (pairGap c g)) (hw : wallIdentity c g b) (ht : pairTests c g b) :
    2 * edgeMass a b g ≤ b * dMass a b c +
      b * (a * Real.exp (-b*a) * (∫ x in oneWindow, c x / x)) := by
  let μ := plane.restrict (box b)
  let G := fun z => Wpair a g (shear z)
  let C := fun z => Wone a c (shear z).1
  let L := fun z : ℝ × ℝ => W a (z.1+z.2) * pairGap c g z
  have hgs := (Wpair_integrable ha hg).mono_set (strip_unit hb')
  have hcs := Wone_strip_integrable ha hb' hc
  have hG : Integrable G μ := boxIntegrable_of_strip hgs
  have hG' : Integrable (fun z => G z.swap) μ :=
    IntegrableOn.swap (boxIntegrable_of_strip hgs)
  have hC : Integrable C μ := boxIntegrable_of_strip hcs
  have hEq : ∀ᵐ z ∂μ, G z + G z.swap + L z = C z := by
    filter_upwards [hw] with z hz
    dsimp [G, C, L, Wone, Wpair, shear]
    rw [add_comm z.2 z.1, ← hz]
    ring
  have hL : Integrable L μ := by
    apply (hC.sub (hG.add hG')).congr
    filter_upwards [hEq] with z hz
    exact sub_eq_of_eq_add' hz.symm
  have hpos : ∀ᵐ z ∂μ, 0 < z.1+z.2 := by
    filter_upwards [ae_restrict_mem (μ := plane) (show MeasurableSet (box b) from
      measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    exact add_pos hz.1.1 hz.2.1
  have hL0 : 0 ≤ ∫ z, L z ∂μ :=
    signed_mixture_nonneg μ (fun z => z.1+z.2) (pairGap c g)
      (measurable_fst.add measurable_snd) hm hpos ha hL (fun s hs => ht s (ha.trans_lt hs))
  have hEq' := integral_congr_ae hEq
  have hGG : Integrable (fun z => G z + G z.swap) μ := hG.add hG'
  have hswap : (∫ z, G z.swap ∂μ) = ∫ z, G z ∂μ := boxIntegral_swap G b
  rw [integral_add hGG hL, integral_add hG hG', hswap] at hEq'
  have hgs0 : ∀ᵐ z ∂plane.restrict (strip b), 0 ≤ Wpair a g z := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (strip_unit hb') hgn,
      ae_restrict_mem (μ := plane) (show MeasurableSet (strip b) from
      measurableSet_Ioo.prod measurableSet_Ioo)] with z hz hz'
    exact mul_nonneg (W_nonneg ha hz'.1.1.le) hz
  have hcs0 : ∀ᵐ z ∂plane.restrict (strip b), 0 ≤ Wone a c z.1 := by
    have hv : ∀ᵐ z ∂plane.restrict unitBox, 0 ≤ c z.1 := by
      rw [plane, unitBox, ← Measure.prod_restrict]
      exact Measure.quasiMeasurePreserving_fst.ae hn
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (strip_unit hb') hv,
      ae_restrict_mem (μ := plane) (show MeasurableSet (strip b) from
      measurableSet_Ioo.prod measurableSet_Ioo)] with z hz hz'
    exact mul_nonneg (W_nonneg ha hz'.1.1.le) hz
  have hw0 : ∀ᵐ z ∂plane.restrict (window b), z.1+z.2 < 1/2 → Wpair a g z = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (window_unit hb') hzero] with z hz
    exact fun h => by simp only [Wpair, hz h, mul_zero]
  have hge : edgeMass a b g ≤ ∫ z, G z ∂μ := boxIntegral_lower hgs hgs0 hw0
  have hcle : (∫ z, C z ∂μ) ≤ _ := (boxIntegral_upper hcs hcs0).trans
    (Wone_strip_bound ha hb hb' hc hn)
  linarith only [hge,hEq',hL0,hcle]

#print axioms dMass_lower
#print axioms square_cost
end GreavesQuadratic
