import GreavesTriangle

open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace GreavesQuadratic

/-- Unnormalized mark densities; no division by d in the triangle. -/
def densityValue (d : ℝ) (p : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (z : ℝ × ℝ) :=
  d - 3*p z.1 + 3*q z.1 z.2

def J (d : ℝ) (p : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ z in tri t, densityValue d p q z ∂plane

def residual (d : ℝ) (p : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (z : ℝ × ℝ) :=
  q z.1 z.2 - p z.1 - p z.2 + d

def intercept (d : ℝ) (p : ℝ → ℝ) (q : ℝ → ℝ → ℝ) :=
  3*(∫ z in tri 2, residual d p q z ∂plane) -
    3*(∫ y in Ioo (0:ℝ) (1/2), y*(p y-d))

def edgeIncome (p : ℝ → ℝ) := ∫ y in Ioo (0:ℝ) (1/2), p y

def parabola (d e c : ℝ) (t : ℝ) := d*t^2/2 + 3*t*(e-d/2) + c

structure MarkedLow (d : ℝ) (p : ℝ → ℝ) (q : ℝ → ℝ → ℝ) : Prop where
  hp : IntegrableOn p (Ioo 0 2)
  hq : IntegrableOn (fun z => q z.1 z.2) (tri 2) plane
  hhalf : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 2), 1/2 < y → p y = d
  hpair : ∀ᵐ z ∂plane.restrict (tri 2), 1 < z.1+z.2 → q z.1 z.2 = p z.1 + p z.2 - d

theorem tri_constant_integrable (t d : ℝ) : IntegrableOn (fun _ => d) (tri t) plane :=
  tri_integrable_snd (f := fun _ => d) (integrableOn_const (by simp [Real.volume_Ioo]))

theorem residual_integrable {d : ℝ} {p : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (h : MarkedLow d p q) : IntegrableOn (residual d p q) (tri 2) plane := by
  have h₁ : IntegrableOn (fun z : ℝ × ℝ => p z.1) (box 2) plane := by
    rw [IntegrableOn, plane, box, ← Measure.prod_restrict]
    exact h.hp.integrable.comp_fst _
  exact ((h.hq.sub (h₁.mono_set (tri_subset_box le_rfl))).sub
    (tri_integrable_snd h.hp)).add (tri_constant_integrable 2 d)

theorem residual_mass_stable {d t : ℝ} {p : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (h : MarkedLow d p q) (ht : 1 < t) (ht' : t ≤ 2) :
    (∫ z in tri t, residual d p q z ∂plane) = ∫ z in tri 2, residual d p q z ∂plane := by
  symm
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (tri_measurable 2).nullMeasurableSet
    (tri_mono ht')
  filter_upwards [ae_imp_of_ae_restrict h.hpair] with z hz
  rintro ⟨hmem,hnot⟩
  have hx : 1 < z.1+z.2 :=
    ht.trans_le (le_of_not_gt (fun hlt => hnot ⟨hmem.1,hmem.2.1,hlt⟩))
  unfold residual
  rw [hz hmem hx]
  ring

theorem J_eq_parabola {d t : ℝ} {p : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (h : MarkedLow d p q) (ht : 1 < t) (ht' : t ≤ 2) :
    J d p q t = parabola d (edgeIncome p) (intercept d p q) t := by
  let f := fun x => p x-d
  have hs : Ioo (0:ℝ) t ⊆ Ioo 0 2 := Ioo_subset_Ioo_right ht'
  have hf : IntegrableOn f (Ioo 0 t) :=
    (h.hp.mono_set hs).sub (integrableOn_const (by simp [Real.volume_Ioo]))
  have hfz : ∀ᵐ y ∂volume.restrict (Ioo 0 t), 1/2 < y → f y = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs h.hhalf] with y hy
    exact fun h' => sub_eq_zero.mpr (hy h')
  have hf0 : (∫ y in Ioo (0:ℝ) (1/2), f y) = edgeIncome p - d/2 := by
    have hp := h.hp.mono_set (Ioo_subset_Ioo_right (by norm_num : (1:ℝ)/2 ≤ 2))
    have hd : IntegrableOn (fun _ : ℝ => d) (Ioo (0:ℝ) (1/2)) :=
      integrableOn_const (by simp [Real.volume_Ioo])
    unfold f edgeIncome
    rw [integral_sub hp.integrable hd.integrable,setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  have hf1 := thin_triangle_formula ht hf hfz
  rw [hf0] at hf1
  have hD := (tri_constant_integrable t d).integrable
  have hF : Integrable (fun z => 3*f z.2) (plane.restrict (tri t)) :=
    (tri_integrable_snd hf).integrable.const_mul 3
  have hR : Integrable (fun z => 3*residual d p q z) (plane.restrict (tri t)) :=
    ((residual_integrable h).mono_set (tri_mono ht')).integrable.const_mul 3
  have hDF : Integrable (fun z => d+3*f z.2) (plane.restrict (tri t)) := hD.add hF
  have hEq : densityValue d p q = fun z => d+3*f z.2+3*residual d p q z := by
    ext z
    unfold densityValue f residual
    ring
  unfold J parabola intercept
  rw [hEq,integral_add hDF hR,integral_add hD hF,tri_integral_const (by linarith),
    integral_const_mul,integral_const_mul,hf1,residual_mass_stable h ht ht']
  unfold f
  ring

theorem parabola_nonnegative {d : ℝ} {p : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (h : MarkedLow d p q) (hn : ∀ᵐ t ∂volume.restrict (Ioo (1:ℝ) 2), 0 ≤ J d p q t) :
    0 ≤ parabola d (edgeIncome p) (intercept d p q) (3/2) := by
  let P := parabola d (edgeIncome p) (intercept d p q)
  have hc : Continuous P := by unfold P parabola; fun_prop
  have he : (fun t => max 0 (P t)) =ᵐ[volume.restrict (Ioo (1:ℝ) 2)] P := by
    filter_upwards [hn,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht ht'
    exact max_eq_right (ht.trans_eq (J_eq_parabola h ht'.1 ht'.2.le))
  have heq := Measure.eqOn_open_of_ae_eq he isOpen_Ioo
    (continuous_const.max hc).continuousOn hc.continuousOn
  exact le_max_left _ _ |>.trans_eq (heq (show (3/2:ℝ) ∈ Ioo 1 2 by constructor <;> norm_num))

#print axioms tri_constant_integrable
#print axioms residual_integrable
#print axioms residual_mass_stable
#print axioms J_eq_parabola
#print axioms parabola_nonnegative
end GreavesQuadratic
