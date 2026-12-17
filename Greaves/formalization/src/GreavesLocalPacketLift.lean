import GreavesLocalSignedOrder
import GreavesFiniteWeakProducts
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
Packet subsets lift to the full ordered coordinate space by taking
the product with the free atom measures, then moving coordinates.
Every signed term is stored as a positive pair.
-/

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal NNReal BigOperators

namespace GreavesMertens

noncomputable def packetLift {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (e : X × Y ≃ᵐ Z) (μ : FiniteMeasure X) (ν : FiniteMeasure Y) :
    FiniteMeasure Z := (μ.prod ν).map e

theorem packetLift_tendsto {X Y Z ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [SecondCountableTopology X]
    [SecondCountableTopology Y] [PseudoMetrizableSpace X] [PseudoMetrizableSpace Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y] [BorelSpace Z] [Nonempty X] [Nonempty Y]
    {F : Filter ι} (e : X × Y ≃ᵐ Z) (he : Continuous e)
    {μs : ι → FiniteMeasure X} {νs : ι → FiniteMeasure Y} {μ : FiniteMeasure X} {ν : FiniteMeasure Y}
    (hμ : Tendsto μs F (𝓝 μ)) (hν : Tendsto νs F (𝓝 ν)) :
    Tendsto (fun j => packetLift e (μs j) (νs j)) F (𝓝 (packetLift e μ ν)) :=
  (FiniteMeasure.continuous_map he).tendsto _ |>.comp (finite_positive_products_tendsto hμ hν)

theorem packetLift_toMeasure {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (e : X × Y ≃ᵐ Z) (μ : FiniteMeasure X) (ν : FiniteMeasure Y) :
    (packetLift e μ ν : Measure Z) = ((μ : Measure X).prod (ν : Measure Y)).map e := rfl

/-- Projection of a lifted positive measure in the original subset
coordinates. The RN derivative of the free, unmodified reference
factor is one. -/
theorem packetLift_rnDeriv_reference {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (e : X × Y ≃ᵐ Z) (μ : FiniteMeasure X) (ν : FiniteMeasure Y)
    (ρ : Measure X) [SigmaFinite ρ] :
    ∀ᵐ z ∂(ρ.prod (ν : Measure Y)).map e,
      (packetLift e μ ν : Measure Z).rnDeriv ((ρ.prod (ν : Measure Y)).map e) z =
        (μ : Measure X).rnDeriv ρ (e.symm z).1 := by
  rw [e.measurableEmbedding.ae_map_iff]
  have hmap := e.measurableEmbedding.rnDeriv_map ((μ : Measure X).prod (ν : Measure Y)) (ρ.prod (ν : Measure Y))
  have hp := packet_product_rnDeriv (μ : Measure X) ρ (ν : Measure Y) (ν : Measure Y)
  have hν : ∀ᵐ z ∂ρ.prod (ν : Measure Y),
      (ν : Measure Y).rnDeriv (ν : Measure Y) z.2 = 1 :=
    (Measure.quasiMeasurePreserving_snd (μ:=ρ) (ν:=(ν : Measure Y))).ae
      (Measure.rnDeriv_self (ν : Measure Y))
  filter_upwards [hmap,hp,hν] with z hz hp hν
  simp only [packetLift_toMeasure,e.symm_apply_apply]
  exact hz.trans (hp.trans (by rw [hν,mul_one]))

/-- The finite signed difference after projection is exactly the
subset density difference under the same coordinate map. -/
theorem packetLift_signed_reference_density {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (e : X × Y ≃ᵐ Z) (μp μn : FiniteMeasure X) (ν : FiniteMeasure Y)
    (ρ : Measure X) [SigmaFinite ρ] :
    ∀ᵐ z ∂(ρ.prod (ν : Measure Y)).map e,
      ((packetLift e μp ν : Measure Z).rnDeriv ((ρ.prod (ν : Measure Y)).map e) z).toReal -
      ((packetLift e μn ν : Measure Z).rnDeriv ((ρ.prod (ν : Measure Y)).map e) z).toReal =
      ((μp : Measure X).rnDeriv ρ (e.symm z).1).toReal-((μn : Measure X).rnDeriv ρ (e.symm z).1).toReal := by
  filter_upwards [packetLift_rnDeriv_reference e μp ν ρ,packetLift_rnDeriv_reference e μn ν ρ]
    with z h₁ h₂
  rw [h₁,h₂]

section FiniteAlternating

variable {I X : Type*} [MeasurableSpace X]

noncomputable def alternatingPositive (s : Finset I) (ε : I → Bool)
    (P N : I → FiniteMeasure X) : FiniteMeasure X :=
  ∑ i ∈ s, if ε i then P i else N i

noncomputable def alternatingNegative (s : Finset I) (ε : I → Bool)
    (P N : I → FiniteMeasure X) : FiniteMeasure X :=
  ∑ i ∈ s, if ε i then N i else P i

private theorem rnDeriv_real_finset_sum (s : Finset I) (P : I → FiniteMeasure X)
    (ρ : Measure X) [SigmaFinite ρ] :
    ∀ᵐ z ∂ρ, (((∑ i ∈ s, P i : FiniteMeasure X) : Measure X).rnDeriv ρ z).toReal =
      ∑ i ∈ s, ((P i : Measure X).rnDeriv ρ z).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Measure.rnDeriv_zero ρ] with z hz
    simpa only [Finset.sum_empty,FiniteMeasure.toMeasure_zero,hz,Pi.zero_apply,ENNReal.toReal_zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi,FiniteMeasure.toMeasure_add]
    filter_upwards [ih,Measure.rnDeriv_add (P i : Measure X) ((∑ i ∈ s, P i : FiniteMeasure X) : Measure X) ρ,
      Measure.rnDeriv_ne_top (P i : Measure X) ρ,
      Measure.rnDeriv_ne_top ((∑ i ∈ s, P i : FiniteMeasure X) : Measure X) ρ] with z hz ha h₁ h₂
    rw [ha,Pi.add_apply,ENNReal.toReal_add h₁ h₂,hz]

theorem rnDeriv_signed_alternating_sum (s : Finset I) (ε : I → Bool)
    (P N : I → FiniteMeasure X) (ρ : Measure X) [SigmaFinite ρ] :
    ∀ᵐ z ∂ρ, ((alternatingPositive s ε P N : Measure X).rnDeriv ρ z).toReal -
        ((alternatingNegative s ε P N : Measure X).rnDeriv ρ z).toReal =
      ∑ i ∈ s, (if ε i then (1:ℝ) else -1) *
        (((P i : Measure X).rnDeriv ρ z).toReal-((N i : Measure X).rnDeriv ρ z).toReal) := by
  unfold alternatingPositive alternatingNegative
  filter_upwards [rnDeriv_real_finset_sum s (fun i => if ε i then P i else N i) ρ,
    rnDeriv_real_finset_sum s (fun i => if ε i then N i else P i) ρ] with z hP hN
  rw [hP,hN,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs with h
  · ring
  · ring

end FiniteAlternating

/-- Local Möbius identity transfer, allowing a positive measure error
of vanishing mass from excluding repeated indices. The same weak
filter is used by every lifted term. -/
theorem local_alternating_density_vanishes {X I ι : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {F : Filter ι} [F.NeBot]
    (s : Finset I) (ε : I → Bool) {G : Set X} (hG : IsOpen G)
    (pos neg : I → ι → FiniteMeasure X) (P N : I → FiniteMeasure X)
    (hP : ∀ i ∈ s, Tendsto (pos i) F (𝓝 (P i)))
    (hN : ∀ i ∈ s, Tendsto (neg i) F (𝓝 (N i)))
    (err : ι → FiniteMeasure X) (he : Tendsto (fun j => (err j).mass) F (𝓝 0))
    (hlocal : ∀ᶠ j in F,
      (alternatingPositive s ε (fun i => pos i j) (fun i => neg i j) : Measure X).restrict G ≤
        ((alternatingNegative s ε (fun i => pos i j) (fun i => neg i j)+err j : FiniteMeasure X) : Measure X).restrict G ∧
      (alternatingNegative s ε (fun i => pos i j) (fun i => neg i j) : Measure X).restrict G ≤
        ((alternatingPositive s ε (fun i => pos i j) (fun i => neg i j)+err j : FiniteMeasure X) : Measure X).restrict G)
    (ρ : Measure X) [SigmaFinite ρ] :
    ∀ᵐ z ∂ρ, z ∈ G →
      (∑ i ∈ s, (if ε i then (1:ℝ) else -1) *
        (((P i : Measure X).rnDeriv ρ z).toReal-((N i : Measure X).rnDeriv ρ z).toReal)) = 0 := by
  let p j := alternatingPositive s ε (fun i => pos i j) (fun i => neg i j)
  let n j := alternatingNegative s ε (fun i => pos i j) (fun i => neg i j)
  let p' := alternatingPositive s ε P N
  let n' := alternatingNegative s ε P N
  have hp : Tendsto p F (𝓝 p') := by
    apply tendsto_finsetSum
    intro i hi
    split_ifs
    · exact hP i hi
    · exact hN i hi
  have hn : Tendsto n F (𝓝 n') := by
    apply tendsto_finsetSum
    intro i hi
    split_ifs
    · exact hN i hi
    · exact hP i hi
  have he₀ := FiniteMeasure.tendsto_zero_of_tendsto_zero_mass he
  have hpE : Tendsto (fun j => p j+err j) F (𝓝 p') := by simpa only [add_zero] using hp.add he₀
  have hnE : Tendsto (fun j => n j+err j) F (𝓝 n') := by simpa only [add_zero] using hn.add he₀
  have hz : Tendsto (fun _ : ι => (0 : FiniteMeasure X)) F (𝓝 0) := tendsto_const_nhds
  have hle := signed_weak_local_density_order hG p (fun _ => 0) (fun j => n j+err j) (fun _ => 0)
    p' 0 n' 0 hp hz hnE hz (hlocal.mono fun _ h => by simpa only [add_zero] using h.1) ρ
  have hge := signed_weak_local_density_order hG n (fun _ => 0) (fun j => p j+err j) (fun _ => 0)
    n' 0 p' 0 hn hz hpE hz (hlocal.mono fun _ h => by simpa only [add_zero] using h.2) ρ
  filter_upwards [hle,hge,Measure.rnDeriv_zero ρ,rnDeriv_signed_alternating_sum s ε P N ρ]
    with z h₁ h₂ hz hsum hzG
  have ha := h₁ hzG
  have hb := h₂ hzG
  rw [FiniteMeasure.toMeasure_zero,hz,Pi.zero_apply,ENNReal.toReal_zero,sub_zero,sub_zero] at ha hb
  rw [← hsum,le_antisymm ha hb,sub_self]

#print axioms packetLift_tendsto
#print axioms packetLift_rnDeriv_reference
#print axioms packetLift_signed_reference_density
#print axioms rnDeriv_signed_alternating_sum
#print axioms local_alternating_density_vanishes

end GreavesMertens

#print axioms GreavesMertens.rnDeriv_real_finset_sum
