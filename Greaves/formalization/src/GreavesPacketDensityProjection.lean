import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Sub

/-! Linear and order-preserving a.c. projection in the packet
limit. The product of a discarded singular component and a
background factor is still singular. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace GreavesMertens
open MeasureTheory.Measure

private theorem singular_prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} (h : μ ⟂ₘ ν) (ρ σ : Measure β)
    [SFinite ρ] [SFinite σ] : μ.prod ρ ⟂ₘ ν.prod σ := by
  obtain ⟨A,hA,hμ,hν⟩ := h
  refine ⟨A ×ˢ Set.univ,hA.prod MeasurableSet.univ,by simp [hμ],?_⟩
  rw [show (A ×ˢ (Set.univ : Set β))ᶜ = Aᶜ ×ˢ (Set.univ : Set β) by ext p; simp]
  simp [hν]

private theorem singular_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) {ρ σ : Measure β} (h : ρ ⟂ₘ σ)
    [SFinite ρ] [SFinite σ] : μ.prod ρ ⟂ₘ ν.prod σ := by
  obtain ⟨A,hA,hρ,hσ⟩ := h
  refine ⟨Set.univ ×ˢ A,MeasurableSet.univ.prod hA,by simp [hρ],?_⟩
  rw [show ((Set.univ : Set α) ×ˢ A)ᶜ = (Set.univ : Set α) ×ˢ Aᶜ by ext p; simp]
  simp [hσ]

/-- The RN projection of the product is the product of the RN
projections. The three remaining terms are genuinely singular,
even if the two input positive measures are not a.c. -/
theorem packet_product_rnDeriv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) (ρ σ : Measure β)
    [IsFiniteMeasure μ] [SigmaFinite ν] [IsFiniteMeasure ρ] [SigmaFinite σ] :
    (μ.prod ρ).rnDeriv (ν.prod σ) =ᵐ[ν.prod σ]
      fun x => (μ.rnDeriv ν x.1)*(ρ.rnDeriv σ x.2) := by
  let s := μ.singularPart ν
  let t := ρ.singularPart σ
  let a := ν.withDensity (μ.rnDeriv ν)
  let b := σ.withDensity (ρ.rnDeriv σ)
  let d := (s.prod t + s.prod b) + a.prod t
  have hμ : s+a = μ := singularPart_add_rnDeriv μ ν
  have hρ : t+b = ρ := singularPart_add_rnDeriv ρ σ
  have hd : d ⟂ₘ ν.prod σ := by
    have hs := mutuallySingular_singularPart μ ν
    have ht := mutuallySingular_singularPart ρ σ
    exact ((singular_prod_left hs t σ).add_left (singular_prod_left hs b σ)).add_left
      (singular_prod_right a ν ht)
  have hprod : μ.prod ρ = d+(ν.prod σ).withDensity (fun x => μ.rnDeriv ν x.1*ρ.rnDeriv σ x.2) := by
    have hab : a.prod b = (ν.prod σ).withDensity (fun x => μ.rnDeriv ν x.1*ρ.rnDeriv σ x.2) :=
      prod_withDensity (measurable_rnDeriv μ ν) (measurable_rnDeriv ρ σ)
    rw [← hab,← hμ,← hρ,Measure.add_prod,Measure.prod_add,Measure.prod_add]
    unfold d
    abel
  exact (eq_rnDeriv (((measurable_rnDeriv μ ν).comp measurable_fst).mul
    ((measurable_rnDeriv ρ σ).comp measurable_snd)) hd hprod).symm

private theorem finite_rnDeriv_order {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (ρ : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ρ]
    (h : μ ≤ ν) : μ.rnDeriv ρ ≤ᵐ[ρ] ν.rnDeriv ρ := by
  have hs : ν-μ+μ = ν := Measure.sub_add_cancel_of_le h
  have ha := Measure.rnDeriv_add (ν-μ) μ ρ
  rw [hs] at ha
  filter_upwards [ha] with x hx
  rw [hx]
  exact le_add_left le_rfl

/-- An order between signed differences written as a cross-add
of positive measures passes to the differences of the corresponding
real densities. It does not assert anything about the positive part
of the resulting signed difference. -/
theorem projected_signed_density_order {α : Type*} [MeasurableSpace α]
    (P N Q M ρ : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure N]
    [IsFiniteMeasure Q] [IsFiniteMeasure M] [SigmaFinite ρ]
    (hle : P+M ≤ Q+N) :
    ∀ᵐ x ∂ρ, (P.rnDeriv ρ x).toReal-(N.rnDeriv ρ x).toReal ≤
      (Q.rnDeriv ρ x).toReal-(M.rnDeriv ρ x).toReal := by
  filter_upwards [finite_rnDeriv_order ρ hle,Measure.rnDeriv_add P M ρ,Measure.rnDeriv_add Q N ρ,
    Measure.rnDeriv_ne_top P ρ,Measure.rnDeriv_ne_top N ρ,
    Measure.rnDeriv_ne_top Q ρ,Measure.rnDeriv_ne_top M ρ] with x h hPM hQN hp hn hq hm
  rw [hPM,hQN] at h
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hq,hn⟩) h
  simp only [Pi.add_apply,ENNReal.toReal_add hp hm,ENNReal.toReal_add hq hn] at hreal
  linarith only [hreal]

#print axioms packet_product_rnDeriv
#print axioms projected_signed_density_order

end GreavesMertens

#print axioms GreavesMertens.singular_prod_left

#print axioms GreavesMertens.singular_prod_right

#print axioms GreavesMertens.finite_rnDeriv_order
