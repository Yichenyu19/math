import GreavesMarkAlgebra

open Filter MeasureTheory Set GreavesSecondOrder
open scoped Topology
noncomputable section
namespace GreavesQuadratic

abbrev packetBox (L : ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => openWindowBase L)

def boxLevel (K : Kernel) (L : ℝ) :=
  ∀ n, ∀ᵐ ω ∂packetBox L n, 1 < ∑ i, ω i →
    packetMobius (kernelOnPacket K ω) Finset.univ = 0

def boxNonneg (K : Kernel) (L : ℝ) :=
  ∀ n, ∀ᵐ ω ∂packetBox L n, 0 ≤ K n ω

def boxIntegrable (K : Kernel) (L : ℝ) :=
  ∀ n, Integrable (K n) (packetBox L n)

def weightedBoxIntegrable (K : Kernel) (L : ℝ) :=
  ∀ n, Integrable (fun ω => K n ω / ∏ i, ω i) (packetBox L n)

theorem packetBox_mem (L : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂packetBox L n, ∀ i, ω i ∈ Ioo 0 L := by
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => openWindowBase L) i).ae
    (ae_restrict_mem measurableSet_Ioo)

theorem cons_preserving (L : ℝ) (n : ℕ) :
    MeasurePreserving (fun z : ℝ × (Fin n → ℝ) => Fin.cons z.1 z.2)
      ((openWindowBase L).prod (packetBox L n)) (packetBox L (n+1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hem : MeasurePreserving e.symm ((openWindowBase L).prod (packetBox L n)) (packetBox L (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ => openWindowBase L) (0:Fin (n+1))).symm
  convert hem using 1
  funext z
  exact (Fin.insertNth_zero' _ _).symm

theorem window_mono {b L : ℝ} (hb : b ≤ L) :
    openWindowBase b ≤ openWindowBase L :=
  Measure.restrict_mono (Ioo_subset_Ioo_right hb) le_rfl

theorem packetBox_mono {b L : ℝ} (hb : b ≤ L) (n : ℕ) :
    packetBox b n ≤ packetBox L n := by
  have hh := Measure.restrict_mono
    (μ := Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
    (ν := Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
    (s := Set.univ.pi (fun _ => Ioo (0:ℝ) b)) (s' := Set.univ.pi (fun _ => Ioo (0:ℝ) L))
    (Set.pi_mono (fun _ _ => Ioo_subset_Ioo_right hb)) le_rfl
  rw [Measure.restrict_pi_pi,Measure.restrict_pi_pi] at hh
  exact hh

theorem mark_integrand_integrable {K : Kernel} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2)
    (h : weightedBoxIntegrable K 2) (n : ℕ) :
    Integrable (fun z : ℝ × (Fin n → ℝ) => W a z.1 * withHead K z.1 n z.2)
      ((openWindowBase b).prod (packetBox 2 n)) := by
  let μ := (openWindowBase b).prod (packetBox 2 n)
  let F := fun z : ℝ × (Fin n → ℝ) => withHead K z.1 n z.2 / (z.1 * ∏ i, z.2 i)
  let U := fun z : ℝ × (Fin n → ℝ) => a * Real.exp (-z.1*a) * ∏ i, z.2 i
  have hi := ((cons_preserving 2 n).integrable_comp (h (n+1)).aestronglyMeasurable).mpr (h (n+1))
  have hi' := hi.mono_measure (Measure.prod_mono (window_mono hb) le_rfl)
  have hF : Integrable F μ := by
    apply hi'.congr
    filter_upwards with z
    simp only [Function.comp_apply,Fin.prod_univ_succ, Fin.cons_zero,Fin.cons_succ, F,withHead]
  have hU : Measurable U := by unfold U; fun_prop
  have hz : ∀ᵐ z ∂μ, 0 < z.1 ∧ (∀ i, z.2 i ∈ Ioo (0:ℝ) 2) := by
    have hx : ∀ᵐ x ∂openWindowBase b, 0 < x := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo
        (a := (0:ℝ)) (b := b))] with x hx
      exact hx.1
    exact (Measure.quasiMeasurePreserving_fst.ae hx).and
      (Measure.quasiMeasurePreserving_snd.ae (packetBox_mem 2 n))
  have hu : ∀ᵐ z ∂μ, ‖U z‖ ≤ a * 2^n := by
    filter_upwards [hz] with z hz'
    have hx := hz'.1
    have hy := hz'.2
    have hp : 0 < ∏ i, z.2 i := Finset.prod_pos (fun i _ => (hy i).1)
    have hu' : (∏ i, z.2 i) ≤ (2:ℝ)^n := by
      simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (f := z.2) (g := fun _ => (2:ℝ))
        (fun i _ => (hy i).1.le) (fun i _ => (hy i).2.le))
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le) ha)
    unfold U
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_of_le_one_right ha he) hu' hp.le ha
  apply (hF.mul_bdd hU.aestronglyMeasurable hu).congr
  filter_upwards [hz] with z hz'
  have hx := hz'.1
  have hp : 0 < ∏ i, z.2 i := Finset.prod_pos (fun i _ => (hz'.2 i).1)
  change F z * U z = _
  unfold F U W
  field_simp

theorem marked_integrable {K : Kernel} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2)
    (h : weightedBoxIntegrable K 2) : boxIntegrable (markedKernel K a b) 2 :=
  fun n => (mark_integrand_integrable ha hb h n).integral_prod_right

theorem marked_nonneg {K : Kernel} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2)
    (h : boxNonneg K 2) : boxNonneg (markedKernel K a b) 2 := by
  intro n
  have ht := (cons_preserving 2 n).quasiMeasurePreserving.ae (h (n+1))
  have hc := ae_mono (Measure.prod_mono (window_mono hb) le_rfl) ht
  have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hc
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with ω hω
  apply integral_nonneg_of_ae
  filter_upwards [hω,ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hx'
  exact mul_nonneg (W_nonneg ha hx'.1.le) hx

#print axioms packetBox_mem
#print axioms cons_preserving
#print axioms window_mono
#print axioms packetBox_mono
#print axioms mark_integrand_integrable
#print axioms marked_integrable
#print axioms marked_nonneg
end GreavesQuadratic
