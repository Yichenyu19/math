import GreavesParabola

open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace GreavesQuadratic

def triangleFlip (t : ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun z := (z.1,t-z.1-z.2)
  invFun z := (z.1,t-z.1-z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  measurable_toFun := by
    change Measurable (fun z : ℝ × ℝ => (z.1,t-z.1-z.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : ℝ × ℝ => (z.1,t-z.1-z.2))
    fun_prop

theorem triangleFlip_preserving (t : ℝ) : MeasurePreserving (triangleFlip t) plane plane := by
  apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun x y => t-x-y)
  · change Measurable (fun z : ℝ × ℝ => t-z.1-z.2)
    fun_prop
  · filter_upwards with x
    have h := (measurePreserving_add_left (volume : Measure ℝ) (t-x)).comp
      (Measure.measurePreserving_neg volume)
    simpa only [sub_eq_add_neg,Function.comp_def] using h.map_eq

theorem triangleFlip_image (t : ℝ) : triangleFlip t '' tri t = tri t := by
  have h : ∀ z ∈ tri t, triangleFlip t z ∈ tri t := by
    rintro z ⟨hx,hy,hs⟩
    change 0 < z.1 ∧ 0 < t-z.1-z.2 ∧ z.1+(t-z.1-z.2) < t
    exact ⟨hx,by linarith,by linarith⟩
  exact Set.Subset.antisymm (by rintro _ ⟨z,hz,rfl⟩; exact h z hz)
    (fun z hz => ⟨triangleFlip t z,h z hz,(triangleFlip t).apply_symm_apply z⟩)

theorem tri_swap_image (t : ℝ) : Prod.swap '' tri t = tri t := by
  have h : ∀ z ∈ tri t, z.swap ∈ tri t := by
    rintro z ⟨hx,hy,hs⟩
    exact ⟨hy,hx,by simpa only [Prod.fst_swap,Prod.snd_swap,add_comm] using hs⟩
  exact Set.Subset.antisymm (by rintro _ ⟨z,hz,rfl⟩; exact h z hz)
    (fun z hz => ⟨z.swap,h z hz,rfl⟩)

theorem tri_flip_integral (f : ℝ × ℝ → ℝ) (t : ℝ) :
    (∫ z in tri t, f (triangleFlip t z) ∂plane) = ∫ z in tri t, f z ∂plane := by
  have h := (triangleFlip_preserving t).setIntegral_image_emb (triangleFlip t).measurableEmbedding f (tri t)
  rw [triangleFlip_image] at h
  exact h.symm

theorem tri_swap_integral (f : ℝ × ℝ → ℝ) (t : ℝ) :
    (∫ z in tri t, f z.swap ∂plane) = ∫ z in tri t, f z ∂plane := by
  have hp : MeasurePreserving Prod.swap plane plane := Measure.measurePreserving_swap
  have h := hp.setIntegral_image_emb MeasurableEquiv.prodComm.measurableEmbedding f (tri t)
  rw [tri_swap_image] at h
  exact h.symm

theorem tri_flip_integrable {f : ℝ × ℝ → ℝ} {t : ℝ} (hi : IntegrableOn f (tri t) plane) :
    IntegrableOn (fun z => f (triangleFlip t z)) (tri t) plane := by
  apply ((triangleFlip_preserving t).integrableOn_image (triangleFlip t).measurableEmbedding).mp
  rw [triangleFlip_image]
  exact hi

theorem tri_swap_integrable {f : ℝ × ℝ → ℝ} {t : ℝ} (hi : IntegrableOn f (tri t) plane) :
    IntegrableOn (fun z => f z.swap) (tri t) plane := by
  have hp : MeasurePreserving Prod.swap plane plane := Measure.measurePreserving_swap
  apply (hp.integrableOn_image MeasurableEquiv.prodComm.measurableEmbedding).mp
  rw [tri_swap_image]
  exact hi

def sliceJ (r : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ z in tri t, r z.1 z.2 (t-z.1-z.2) ∂plane

def sliceLevel (d : ℝ) (p : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (r : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :=
  ∀ᵐ z ∂plane.restrict (tri t),
    let w := t-z.1-z.2
    r z.1 z.2 w = d - (p z.1 + p z.2 + p w) + (q z.1 z.2 + q z.1 w + q z.2 w)

theorem sliceJ_eq_J {d t : ℝ} {p : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {r : ℝ → ℝ → ℝ → ℝ}
    (h : MarkedLow d p q) (ht : t ≤ 2) (hr : sliceLevel d p q r t) :
    sliceJ r t = J d p q t := by
  let μ := plane.restrict (tri t)
  let P := fun z : ℝ × ℝ => p z.2
  let Q := fun z : ℝ × ℝ => q z.1 z.2
  let R := fun z => Q (triangleFlip t z)
  have hp : IntegrableOn P (tri t) plane :=
    tri_integrable_snd (h.hp.mono_set (Ioo_subset_Ioo_right ht))
  have hq : IntegrableOn Q (tri t) plane := h.hq.mono_set (tri_mono ht)
  have hp₁ : Integrable (fun z => P z.swap) μ := tri_swap_integrable hp
  have hp₂ : Integrable P μ := hp
  have hp₃ : Integrable (fun z => P (triangleFlip t z)) μ := tri_flip_integrable hp
  have hq₁ : Integrable Q μ := hq
  have hq₂ : Integrable R μ := tri_flip_integrable hq
  have hq₃ : Integrable (fun z => R z.swap) μ := tri_swap_integrable (tri_flip_integrable hq)
  have hd : Integrable (fun _ => d) μ := tri_constant_integrable t d
  have hP : Integrable (fun z => P z.swap + P z) μ := hp₁.add hp₂
  have hQ : Integrable (fun z => Q z + R z) μ := hq₁.add hq₂
  have hPP : Integrable (fun z => P z.swap + P z + P (triangleFlip t z)) μ := hP.add hp₃
  have hQQ : Integrable (fun z => Q z + R z + R z.swap) μ := hQ.add hq₃
  have hDP : Integrable (fun z => d-(P z.swap+P z+P (triangleFlip t z))) μ := hd.sub hPP
  have hDP' : Integrable (fun z => d-3*P z.swap) μ := hd.sub (hp₁.const_mul 3)
  have he : sliceJ r t = ∫ z, d - (P z.swap + P z + P (triangleFlip t z)) +
      (Q z + R z + R z.swap) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hr] with z hz
    dsimp [P,Q,R,triangleFlip]
    rw [show t-z.2-z.1 = t-z.1-z.2 by ring]
    exact hz
  have hf : J d p q t = ∫ z, d-3*P z.swap + 3*Q z ∂μ := rfl
  have hps : (∫ z, P z.swap ∂μ) = ∫ z, P z ∂μ := tri_swap_integral P t
  have hpf : (∫ z, P (triangleFlip t z) ∂μ) = ∫ z, P z ∂μ := tri_flip_integral P t
  have hqs : (∫ z, R z.swap ∂μ) = ∫ z, R z ∂μ := tri_swap_integral R t
  have hqf : (∫ z, R z ∂μ) = ∫ z, Q z ∂μ := tri_flip_integral Q t
  rw [he,hf, integral_add hDP hQQ, integral_sub hd hPP, integral_add hP hp₃,
    integral_add hp₁ hp₂, integral_add hQ hq₃, integral_add hq₁ hq₂,
    integral_add hDP' (hq₁.const_mul 3),integral_sub hd (hp₁.const_mul 3),
    integral_const_mul,integral_const_mul, hps,hpf,hqs,hqf]
  ring

#print axioms triangleFlip_preserving
#print axioms triangleFlip_image
#print axioms tri_swap_image
#print axioms tri_flip_integral
#print axioms tri_swap_integral
#print axioms tri_flip_integrable
#print axioms tri_swap_integrable
#print axioms sliceJ_eq_J
end GreavesQuadratic
