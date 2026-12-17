import GreavesR36References
import Mathlib.Analysis.SpecificLimits.Basic

/-! A countable exhaustion by positive windows. All density limits
use the same global extracted measures before this exhaustion. -/

open Set Filter Finset Real MeasureTheory
open scoped ENNReal NNReal Topology BigOperators

namespace GreavesMertens

noncomputable def windowLower (n : ℕ) : ℝ := 1/((n:ℝ)+10)
noncomputable def windowUpper (n : ℕ) : ℝ := 1/2-windowLower n

theorem windowLower_pos (n : ℕ) : 0 < windowLower n := by unfold windowLower; positivity
theorem windowUpper_lt (n : ℕ) : windowUpper n < 1/2 := sub_lt_self _ (windowLower_pos n)
theorem windowLower_le_upper (n : ℕ) : windowLower n ≤ windowUpper n := by
  have hh : windowLower n ≤ 1/10 := by
    unfold windowLower
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  unfold windowUpper
  linarith

theorem windowLower_tendsto : Tendsto windowLower atTop (𝓝 0) := by
  have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 9)
  refine hh.congr (fun n => ?_)
  unfold windowLower
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_ofNat,add_assoc,
    show (9:ℝ)+1 = 10 by norm_num]

theorem smallPrimeReference_ae_open : ∀ᵐ x ∂smallPrimeReference, x ∈ Set.Ioo 0 (1/2) :=
  (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioo)

theorem pi_smallPrimeReference_ae_open {I : Type*} [Fintype I] :
    ∀ᵐ z ∂Measure.pi (fun _ : I => smallPrimeReference), ∀ i, z i ∈ Set.Ioo 0 (1/2) := by
  apply ae_all_iff.mpr
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : I => smallPrimeReference) (i:=i)) smallPrimeReference_ae_open

theorem exists_actual_open_window {I : Type*} [Fintype I] (z : I → ℝ)
    (hz : ∀ i, z i ∈ Set.Ioo (0:ℝ) (1/2)) :
    ∃ n : ℕ, ∀ i, z i ∈ Set.Ioo (windowLower n) (windowUpper n) := by
  have h (i : I) : ∀ᶠ n in atTop, z i ∈ Set.Ioo (windowLower n) (windowUpper n) := by
    filter_upwards [windowLower_tendsto.eventually (gt_mem_nhds (hz i).1),
      windowLower_tendsto.eventually (gt_mem_nhds (sub_pos.mpr (hz i).2))] with n h₁ h₂
    exact ⟨h₁,by unfold windowUpper; linarith only [h₂]⟩
  exact (Filter.eventually_all.mpr h).exists

theorem ae_small_from_all_windows {I : Type*} [Fintype I] (P : (I → ℝ) → Prop)
    (h : ∀ n, ∀ᵐ z ∂Measure.pi (fun _ : I =>
      (primeReferenceWindow (windowLower n) (windowUpper n) (windowLower_pos n) : Measure ℝ)),
      (∀ i, z i ∈ Set.Ioo (windowLower n) (windowUpper n)) → P z) :
    ∀ᵐ z ∂Measure.pi (fun _ : I => smallPrimeReference), P z := by
  let ρ := Measure.pi (fun _ : I => smallPrimeReference)
  have hh (n : ℕ) : ∀ᵐ z ∂ρ, (∀ i, z i ∈ Set.Ioo (windowLower n) (windowUpper n)) → P z := by
    let W : Set (I → ℝ) := Set.univ.pi (fun _ => Set.Ioc (windowLower n) (windowUpper n))
    have hW : MeasurableSet W := MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
    have h' := h n
    simp_rw [← smallPrimeReference_restrict_eq (windowLower_pos n) (windowUpper_lt n)] at h'
    rw [← Measure.restrict_pi_pi] at h'
    change ∀ᵐ z ∂ρ.restrict W, _ at h'
    rw [ae_restrict_iff' hW] at h'
    filter_upwards [h'] with z hz ho
    exact hz (fun i _ => ⟨(ho i).1,(ho i).2.le⟩) ho
  filter_upwards [ae_all_iff.mpr hh,pi_smallPrimeReference_ae_open (I:=I)] with z hp hz
  obtain ⟨n,hn⟩ := exists_actual_open_window z hz
  exact hp n hn

theorem ae_marked_from_all_windows {I : Type*} [Fintype I] (P : (ℝ × (I → ℝ)) → Prop)
    (h : ∀ n, ∀ᵐ z ∂markPrimeReference.prod (Measure.pi (fun _ : I =>
      (primeReferenceWindow (windowLower n) (windowUpper n) (windowLower_pos n) : Measure ℝ))),
      (∀ i, z.2 i ∈ Set.Ioo (windowLower n) (windowUpper n)) → P z) :
    ∀ᵐ z ∂markPrimeReference.prod (Measure.pi (fun _ : I => smallPrimeReference)), P z := by
  let ρ := Measure.pi (fun _ : I => smallPrimeReference)
  have hh (n : ℕ) : ∀ᵐ z ∂markPrimeReference.prod ρ,
      (∀ i, z.2 i ∈ Set.Ioo (windowLower n) (windowUpper n)) → P z := by
    let W : Set (I → ℝ) := Set.univ.pi (fun _ => Set.Ioc (windowLower n) (windowUpper n))
    have hW : MeasurableSet W := MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
    have h' := h n
    simp_rw [← smallPrimeReference_restrict_eq (windowLower_pos n) (windowUpper_lt n)] at h'
    rw [← Measure.restrict_pi_pi] at h'
    change ∀ᵐ z ∂markPrimeReference.prod (ρ.restrict W), _ at h'
    rw [← Measure.restrict_univ (μ:=markPrimeReference), Measure.prod_restrict] at h'
    rw [ae_restrict_iff' (MeasurableSet.univ.prod hW)] at h'
    filter_upwards [h'] with z hz ho
    exact hz ⟨Set.mem_univ _,fun i _ => ⟨(ho i).1,(ho i).2.le⟩⟩ ho
  have hsup := (Measure.quasiMeasurePreserving_snd (μ:=markPrimeReference) (ν:=ρ)).ae
    (pi_smallPrimeReference_ae_open (I:=I))
  filter_upwards [ae_all_iff.mpr hh,hsup] with z hp hz
  obtain ⟨n,hn⟩ := exists_actual_open_window z.2 hz
  exact hp n hn

#print axioms ae_small_from_all_windows
#print axioms ae_marked_from_all_windows
end GreavesMertens
