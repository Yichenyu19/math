import GreavesSingleScale
import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! R36 many inequality: two genuine independently sampled positions
recover the one-point bound, and normalization excludes the zero kernel. -/
noncomputable section
open Filter MeasureTheory Set IsUnifLocDoublingMeasure GreavesSecondOrder
open scoped Topology ENNReal
namespace GreavesQuadratic

/-- Every a.e. point of an arbitrary set has positive measure of that set
in all open intervals immediately on its left. The endpoint is not used. -/
theorem ae_positive_left_intersections (S : Set ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ S →
      ∀ a < x, (volume : Measure ℝ) (S ∩ Ioo a x) ≠ 0 := by
  apply ae_imp_of_ae_restrict
  filter_upwards [(vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_measure_inter_div S]
    with x hD a ha
  have ht := hD.comp (Real.tendsto_Icc_vitaliFamily_left x)
  have hnear := ht.eventually (Ioi_mem_nhds (show (0 : ℝ≥0∞) < 1 by norm_num))
  have hright : ∀ᶠ y in 𝓝[<] x, y < x :=
    self_mem_nhdsWithin
  have hleft : ∀ᶠ y in 𝓝[<] x, a < y :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)
  obtain ⟨y,hpos,hy,hxy⟩ := (hnear.and (hleft.and hright)).exists
  intro hn
  have hsub : S ∩ Icc y x ⊆ (S ∩ Ioo a x) ∪ {x} := by
    rintro z ⟨hz,hyz,hzx⟩
    rcases hzx.eq_or_lt with h | h
    · exact Or.inr (mem_singleton_iff.mpr h)
    · exact Or.inl ⟨hz,hy.trans_le hyz,h⟩
  have h0 := measure_mono_null hsub
    (measure_union_null hn (measure_singleton x))
  simp [h0] at hpos

private theorem ae_sublevel_positive_left (g : ℝ → ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), ∀ r : ℚ, g x < (r : ℝ) →
      ∀ a < x, (volume : Measure ℝ) ({y | g y < (r : ℝ)} ∩ Ioo a x) ≠ 0 := by
  rw [ae_all_iff]
  exact fun r => ae_positive_left_intersections {y | g y < (r : ℝ)}

/-- Integrability of g/x forces positive mass with g small in every
origin-neighbourhood. A null sublevel would force 1/x to be integrable. -/
theorem small_g_positive_near_zero {g : ℝ → ℝ} {L u ε : ℝ}
    (hint : Integrable (fun x => g x/x) (openWindowBase L)) (hu : 0 < u)
    (huL : u ≤ L) (he : 0 < ε) :
    (volume : Measure ℝ) ({x | g x < ε} ∩ Ioo 0 u) ≠ 0 := by
  intro hzero
  have hle : ∀ᵐ x ∂openWindowBase u, ε ≤ g x := by
    rw [ae_iff,openWindowBase,Measure.restrict_apply' measurableSet_Ioo]
    simpa only [not_le,Set.ofPred_mem_eq] using hzero
  have hn := hint.mono_measure (window_mono huL)
  have hi : Integrable (fun x : ℝ => ε/x) (openWindowBase u) := by
    apply hn.mono' (by fun_prop)
    filter_upwards [hle,ae_restrict_mem (μ := volume) (measurableSet_Ioo
      (a := (0:ℝ)) (b := u))] with x hg hx
    have hh : 0 < x := hx.1
    rw [Real.norm_eq_abs,abs_of_pos (div_pos he hh)]
    exact div_le_div_of_nonneg_right hg hh.le
  have hInv : IntegrableOn (fun x : ℝ => x^(-1 : ℝ)) (Ioo 0 u) := by
    have hi' := hi.const_mul ε⁻¹
    have heq : (fun x : ℝ => x^(-1 : ℝ)) = (fun x : ℝ => ε⁻¹*(ε/x)) := by
      ext x
      rw [Real.rpow_neg_one, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ he.ne', one_mul]
    rw [heq]
    exact hi'
  exact (by norm_num : ¬(-1 : ℝ) < -1) ((intervalIntegral.integrableOn_Ioo_rpow_iff hu).mp hInv)

/-- The k=2 test is an iterated a.e. statement; taking a small b₂ below
does not evaluate the original product inequality on a null slice. -/
theorem many_two_iterated {x A : ℝ} {g : ℝ → ℝ} (h : manyInequality x A g) :
    ∀ᵐ b₂ ∂openWindowBase x, ∀ᵐ b₁ ∂openWindowBase x,
      x < b₂+b₁ → A ≤ g b₂+g b₁ := by
  have hh :=
    (measurePreserving_piFinTwo (fun _ : Fin 2 => openWindowBase x)).symm.quasiMeasurePreserving.ae (h 2)
  apply Measure.ae_ae_of_ae_prod (p := fun z : ℝ × ℝ => x < z.1+z.2 → A ≤ g z.1+g z.2)
  filter_upwards [hh] with b hp
  simpa [Fin.sum_univ_two, MeasurableEquiv.piFinTwo] using hp

/-- The manuscript's one-point comparison from the two-parameter part
of many: actual left densities and near-zero positive mass give two
positions whose total exceeds x and whose total g-value is below p(x). -/
theorem ae_le_of_manyInequality {L : ℝ} {p g : ℝ → ℝ}
    (hm : ∀ᵐ x ∂openWindowBase L, manyInequality x (p x) g)
    (hint : Integrable (fun x => g x/x) (openWindowBase L)) :
    ∀ᵐ x ∂openWindowBase L, p x ≤ g x := by
  filter_upwards [hm,ae_restrict_of_ae (ae_sublevel_positive_left g),
    ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := L))]
    with x hmany hleft' hx
  by_contra! hbad
  obtain ⟨r,hr,hp⟩ := exists_rat_btwn hbad
  let ε : ℝ := p x-(r:ℝ)
  have hε : 0 < ε := by dsimp [ε]; linarith
  let S₂ := {y : ℝ | g y < ε} ∩ Ioo 0 x
  have hS₂ : (openWindowBase x) S₂ ≠ 0 := by
    rw [openWindowBase,Measure.restrict_apply' measurableSet_Ioo]
    rw [inter_assoc,inter_self]
    exact small_g_positive_near_zero hint hx.1 hx.2.le hε
  obtain ⟨b₂,h2,hfix⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hS₂
    (ae_restrict_of_ae (many_two_iterated hmany))
  have hb₂ : b₂ ∈ Ioo 0 x := h2.2
  let S₁ := {y : ℝ | g y < (r : ℝ)} ∩ Ioo (x-b₂) x
  have hS₁ : (openWindowBase x) S₁ ≠ 0 := by
    rw [openWindowBase,Measure.restrict_apply' measurableSet_Ioo]
    have hsub : S₁ ⊆ Ioo 0 x := fun y hy => ⟨by linarith [hy.2.1,hb₂.2],hy.2.2⟩
    rw [inter_eq_left.mpr hsub]
    exact hleft' r hr (x-b₂) (by linarith [hb₂.1])
  obtain ⟨b₁,h1,hboth⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hS₁
    (ae_restrict_of_ae hfix)
  have hgt : x < b₂+b₁ := by linarith [h1.2.1]
  have h1g : g b₁ < (r:ℝ) := h1.1
  have h2g : g b₂ < ε := h2.1
  dsimp [ε] at h2g
  linarith only [hboth hgt,h1g,h2g]

#print axioms ae_positive_left_intersections
#print axioms small_g_positive_near_zero
#print axioms many_two_iterated
#print axioms ae_le_of_manyInequality

/-- The three middle coordinates have positive product measure. In
particular this test rules out positive empty mass if g≤0 a.e. -/
theorem empty_mass_nonpos_of_ae_nonpos {a : ℝ} {g : ℝ → ℝ}
    (hEmpty : ∀ᵐ b ∂packetBox (1/2) 3,
      (∀ i, b i ∈ Ioo (7/20 : ℝ) (2/5)) → a ≤ ∑ i, g (b i))
    (hgp : ∀ᵐ x ∂openWindowBase (1/2), g x ≤ 0) : a ≤ 0 := by
  let S : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Ioo (7/20 : ℝ) (2/5)
  have hi : (openWindowBase (1/2)) (Ioo (7/20 : ℝ) (2/5)) ≠ 0 := by
    rw [openWindowBase,Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr
      (Ioo_subset_Ioo (by norm_num) (by norm_num)),Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
  have hs : packetBox (1/2) 3 S ≠ 0 := by
    change Measure.pi (fun _ : Fin 3 => openWindowBase (1/2)) (Set.univ.pi (fun _ : Fin 3 => Ioo (7/20 : ℝ) (2/5))) ≠ 0
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hi)
  have ha : ∀ᵐ b ∂packetBox (1/2) 3, ∀ i, g (b i) ≤ 0 :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 => openWindowBase (1/2)) i).ae hgp
  obtain ⟨b,hb,hgood,hgg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hs
    (ae_restrict_of_ae (hEmpty.and ha))
  exact (hgood fun i => mem_univ_pi.mp hb i).trans (Finset.sum_nonpos fun i _ => hgg i)

/-- Nontriviality needs no signed negative-part separation: the positive
part of the real normalization already excludes an a.e. zero correction. -/
theorem correction_nontrivial_of_many {a : ℝ} {p g : ℝ → ℝ}
    (hm : ∀ᵐ x ∂openWindowBase (1/2), manyInequality x (p x) g)
    (hint : Integrable (fun x => g x/x) (openWindowBase (1/2)))
    (hNorm : (1/2 : ℝ≥0∞) ≤ ENNReal.ofReal a +
      ∫⁻ x, ENNReal.ofReal (p x) * ENNReal.ofReal x⁻¹ ∂openWindowBase (1/2))
    (hEmpty : ∀ᵐ b ∂packetBox (1/2) 3,
      (∀ i, b i ∈ Ioo (7/20 : ℝ) (2/5)) → a ≤ ∑ i, g (b i)) :
    ¬ (∀ᵐ x ∂openWindowBase (1/2), g x ≤ 0) := by
  intro hgp
  have ha := empty_mass_nonpos_of_ae_nonpos hEmpty hgp
  have hpg := ae_le_of_manyInequality hm hint
  have hzero : (fun x => ENNReal.ofReal (p x) * ENNReal.ofReal x⁻¹) =ᵐ[openWindowBase (1/2)]
      (fun _ => 0) := by
    filter_upwards [hpg,hgp] with x h₁ h₂
    simp only [ENNReal.ofReal_eq_zero.mpr (h₁.trans h₂), zero_mul]
  rw [lintegral_congr_ae hzero,lintegral_zero,ENNReal.ofReal_eq_zero.mpr ha,add_zero] at hNorm
  norm_num at hNorm

#print axioms empty_mass_nonpos_of_ae_nonpos
#print axioms correction_nontrivial_of_many
end GreavesQuadratic

#print axioms GreavesQuadratic.ae_sublevel_positive_left
