import GreavesPalmBlock

open Filter MeasureTheory Set GreavesSecondOrder
open scoped Topology
noncomputable section
namespace GreavesQuadratic

theorem append_preserving (μ : Measure ℝ) [SigmaFinite μ] (n k : ℕ) :
    MeasurePreserving (fun z : (Fin n → ℝ) × (Fin k → ℝ) => Fin.append z.1 z.2)
      ((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin k => μ)))
      (Measure.pi (fun _ : Fin (n+k) => μ)) := by
  let f := fun z : (Fin n → ℝ) × (Fin k → ℝ) => Fin.append z.1 z.2
  have hm : Measurable f := by
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [f,Fin.append_left]; exact (measurable_pi_apply j).comp measurable_fst
    · simp only [f,Fin.append_right]; exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm,?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  have he : f ⁻¹' Set.univ.pi S =
      (Set.univ.pi (fun i : Fin n => S (Fin.castAdd k i))) ×ˢ
      (Set.univ.pi (fun i : Fin k => S (Fin.natAdd n i))) := by
    ext z
    rw [mem_preimage,mem_univ_pi,mem_prod,mem_univ_pi,mem_univ_pi]
    constructor
    · intro h
      constructor
      · intro i; simpa only [f,Fin.append_left] using h (Fin.castAdd k i)
      · intro i; simpa only [f,Fin.append_right] using h (Fin.natAdd n i)
    · rintro ⟨h,g⟩ i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [f,Fin.append_left] using h j
      · simpa only [f,Fin.append_right] using g j
  rw [Measure.map_apply hm (.univ_pi hS),he,Measure.prod_prod,
    Measure.pi_pi,Measure.pi_pi,Fin.prod_univ_add]

/-- If all finite independent sums are a.e. bounded below, the common
summand is a.e. nonnegative. This never tests the diagonal of a product. -/
theorem ae_nonnegative_of_iid_sums (μ : Measure ℝ) [SigmaFinite μ] (A : ℝ) (f : ℝ → ℝ)
    (h : ∀ n : ℕ, ∀ᵐ y ∂Measure.pi (fun _ : Fin n => μ), 0 ≤ A + ∑ i, f (y i)) :
    ∀ᵐ y ∂μ, 0 ≤ f y := by
  have hN : ∀ᵐ y ∂μ, ∀ m : ℕ, 0 ≤ A + ((m:ℝ)+1)*f y := by
    rw [ae_all_iff]
    intro m
    rw [ae_iff]
    let B := {y : ℝ | ¬ 0 ≤ A + ((m:ℝ)+1)*f y}
    change μ B = 0
    by_contra hb
    have hp : (Measure.pi (fun _ : Fin (m+1) => μ)) (Set.univ.pi (fun _ => B)) ≠ 0 := by
      rw [Measure.pi_pi]
      exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hb)
    obtain ⟨y,hy,hs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp
      (ae_restrict_of_ae (h (m+1)))
    have hi : ∀ i : Fin (m+1), A + ((m:ℝ)+1)*f (y i) < 0 :=
      fun i => lt_of_not_ge (mem_univ_pi.mp hy i)
    have hsum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty)
      (fun i _ => hi i)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.mul_sum,Finset.sum_const_zero,Nat.cast_add,Nat.cast_one] at hsum
    nlinarith only [hsum, mul_nonneg (by positivity : 0 ≤ (m:ℝ)+1) hs]
  filter_upwards [hN] with y hy
  by_contra! hneg
  obtain ⟨m,hm⟩ := exists_nat_gt (A / (-f y))
  have hbad := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hm
  nlinarith only [hneg,hbad,hy m]

abbrev largeBase := (volume : Measure ℝ).restrict (Ioo (1/2:ℝ) 1)

theorem high_append_nonnegative {K : Kernel} {L : ℝ} (hL : 1 ≤ L)
    (h0 : K 0 Fin.elim0 = 1) (hn : boxNonneg K L) (hl : boxLevel K L) (n k : ℕ) :
    ∀ᵐ ω ∂packetBox L k, ∀ᵐ y ∂Measure.pi (fun _ : Fin n => largeBase),
      0 ≤ K k ω + ∑ i : Fin n, (withHead K (y i) k ω - K k ω) := by
  have h' := cardinal_kernel_ae_packets_measure (openWindowBase L) K h0 hn hl (n+k)
  have ha := (append_preserving (openWindowBase L) n k).quasiMeasurePreserving.ae h'
  have he : Measure.pi (fun _ : Fin n => largeBase) ≤ packetBox L n := by
    have hsub := Ioo_subset_Ioo (by norm_num : (0:ℝ) ≤ 1/2) hL
    have hle := Measure.restrict_mono
      (μ := Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
      (ν := Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
      (show Set.univ.pi (fun _ : Fin n => Ioo (1/2:ℝ) 1) ⊆
        Set.univ.pi (fun _ : Fin n => Ioo (0:ℝ) L) from Set.pi_mono (fun _ _ => hsub)) le_rfl
    rw [Measure.restrict_pi_pi,Measure.restrict_pi_pi] at hle
    exact hle
  have hw := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (ae_mono (Measure.prod_mono he le_rfl) ha)
  have hmem : ∀ᵐ y ∂Measure.pi (fun _ : Fin n => largeBase), ∀ i, 1/2 < y i := by
    rw [ae_all_iff]
    intro i
    have hh : ∀ᵐ y ∂largeBase, 1/2 < y := by
      filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_Ioo (a := (1/2:ℝ)) (b := 1))] with y hy
      exact hy.1
    exact Measure.tendsto_eval_ae_ae hh
  filter_upwards [Measure.ae_ae_of_ae_prod hw,packetBox_mem L k] with ω hω hm
  filter_upwards [hω,hmem] with y hy hy'
  rw [← high_append_formula K y ω hy' (fun i => (hm i).1) hy.2.2.1,
    ← kernelOnPacket_univ K (Fin.append y ω)]
  exact hy.2.1

theorem palm_increment_nonnegative {K : Kernel} {L : ℝ} (hL : 1 ≤ L)
    (h0 : K 0 Fin.elim0 = 1) (hn : boxNonneg K L) (hl : boxLevel K L) (k : ℕ) :
    ∀ᵐ ω ∂packetBox L k, ∀ᵐ x ∂largeBase, K k ω ≤ withHead K x k ω := by
  have hN := ae_all_iff.mpr (fun n => high_append_nonnegative hL h0 hn hl n k)
  filter_upwards [hN] with ω hω
  have h := ae_nonnegative_of_iid_sums largeBase (K k ω) (fun x => withHead K x k ω-K k ω) hω
  filter_upwards [h] with x hx
  exact sub_nonneg.mp hx

#print axioms append_preserving
#print axioms ae_nonnegative_of_iid_sums
#print axioms high_append_nonnegative
#print axioms palm_increment_nonnegative
end GreavesQuadratic
