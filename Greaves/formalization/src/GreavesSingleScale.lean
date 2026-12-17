import GreavesPalmAssembly
open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

/-- Form of the many-parameter inequality after fixing a good x₀.
The product test is over labelled coordinates less than x₀. -/
def manyInequality (x₀ d₀ : ℝ) (g : ℝ → ℝ) :=
  ∀ k : ℕ, ∀ᵐ y ∂packetBox x₀ k, x₀ < ∑ i, y i → d₀ ≤ ∑ i, g (y i)

/-- A product of a positive-measure exceptional set would violate the
many-parameter inequality. There is no evaluation on a diagonal. -/
theorem many_pointwise {x₀ d₀ : ℝ} {g : ℝ → ℝ} (hm : manyInequality x₀ d₀ g)
    (k : ℕ) (hk : 0 < k) :
    ∀ᵐ y ∂openWindowBase x₀, x₀ < (k:ℝ)*y → d₀ ≤ (k:ℝ)*g y := by
  rw [ae_iff]
  let B := {y : ℝ | ¬(x₀ < (k:ℝ)*y → d₀ ≤ (k:ℝ)*g y)}
  change openWindowBase x₀ B = 0
  by_contra hB
  have hbox : packetBox x₀ k (Set.univ.pi (fun _ => B)) ≠ 0 := by
    rw [packetBox,Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hB)
  obtain ⟨y,hy,hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hbox
    (ae_restrict_of_ae (hm k))
  have hbad (i : Fin k) : x₀ < (k:ℝ)*y i ∧ (k:ℝ)*g (y i) < d₀ := by
    have hh : ¬(x₀ < (k:ℝ)*y i → d₀ ≤ (k:ℝ)*g (y i)) := mem_univ_pi.mp hy i
    push Not at hh
    exact hh
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  have h₁ := Finset.sum_lt_sum_of_nonempty hne (fun i _ => (hbad i).1)
  have h₂ := Finset.sum_lt_sum_of_nonempty hne (fun i _ => (hbad i).2)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at h₁ h₂
  have hp : (0:ℝ)<k := by exact_mod_cast hk
  exact (not_lt.mpr (hy' (lt_of_mul_lt_mul_left h₁ hp.le))) (lt_of_mul_lt_mul_left h₂ hp.le)

theorem many_uniform_positive {x₀ d₀ : ℝ} {g : ℝ → ℝ}
    (hx : 0 < x₀) (hd : 0 < d₀) (hm : manyInequality x₀ d₀ g) :
    ∀ᵐ y ∂openWindowBase x₀, d₀/(2*x₀) ≤ g y/y := by
  have h := ae_all_iff.mpr (fun k => many_pointwise hm (k+1) (Nat.succ_pos k))
  filter_upwards [h,ae_restrict_mem (μ := volume) (measurableSet_Ioo
    (a := (0:ℝ)) (b := x₀))] with y hy hw
  have hy₀ := hw.1
  let k := ⌊x₀/y⌋₊
  have h₁ : x₀ < ((k:ℝ)+1)*y := (div_lt_iff₀ hy₀).mp (Nat.lt_floor_add_one _)
  have h₂ : (k:ℝ)*y ≤ x₀ := (le_div_iff₀ hy₀).mp (Nat.floor_le (div_nonneg hx.le hy₀.le))
  have hp := hy k
  push_cast at hp
  have h₃ := hp h₁
  have hg : 0 < g y := pos_of_mul_pos_right (hd.trans_le h₃) (by positivity)
  rw [div_le_div_iff₀ (by positivity) hy₀]
  calc
    _ ≤ (((k:ℝ)+1)*g y)*y := mul_le_mul_of_nonneg_right h₃ hy₀.le
    _ = g y * (((k:ℝ)+1)*y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hw.2]) hg.le

/-- Select one b with slope within a factor 10000/9999 of the true infimum
on a full-measure good set. No sequence of kernels or second compactness
argument enters here. The predicate P carries all b-wise side conditions. -/
theorem select_single_good_scale {x₀ d₀ : ℝ} {g : ℝ → ℝ} {P : ℝ → Prop}
    (hx : 0 < x₀) (hd : 0 < d₀) (hm : manyInequality x₀ d₀ g)
    (hP : ∀ᵐ b ∂openWindowBase x₀, P b) :
    ∃ b ∈ Ioo 0 x₀, P b ∧ 0 < g b ∧
      ∀ᵐ y ∂openWindowBase b, slope * (g b/b) ≤ g y/y := by
  let S := {b : ℝ | b ∈ Ioo 0 x₀ ∧ P b ∧ d₀/(2*x₀) ≤ g b/b}
  let D := (fun b => g b/b) '' S
  have hS : ∀ᵐ b ∂openWindowBase x₀, b ∈ S := by
    filter_upwards [hP,many_uniform_positive hx hd hm,ae_restrict_mem (μ := volume)
      (measurableSet_Ioo (a := (0:ℝ)) (b := x₀))] with b hp hh hw
    exact ⟨hw,hp,hh⟩
  have hnonempty : S.Nonempty := by
    have hμ : (volume : Measure ℝ) (Ioo 0 x₀) ≠ 0 := by
      rw [Real.volume_Ioo,sub_zero]
      exact ENNReal.ofReal_ne_zero_iff.mpr hx
    obtain ⟨x,_,hx'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμ hS
    exact ⟨x,hx'⟩
  have hD : D.Nonempty := hnonempty.image _
  have hl : d₀/(2*x₀) ∈ lowerBounds D := by
    rintro _ ⟨b,hb,rfl⟩
    exact hb.2.2
  have hpos : 0 < sInf D := (show 0 < d₀/(2*x₀) by positivity).trans_le (le_csInf hD hl)
  have hlt : sInf D < sInf D / slope := by
    rw [lt_div_iff₀ (by norm_num [slope] : 0 < slope)]
    unfold slope
    linarith
  obtain ⟨_,⟨b,hb,rfl⟩,hnear⟩ := exists_lt_of_csInf_lt hD hlt
  have hp : 0 < g b/b := (show 0 < d₀/(2*x₀) by positivity).trans_le hb.2.2
  refine ⟨b,hb.1,hb.2.1,(by simpa using (lt_div_iff₀ hb.1.1).mp hp),?_⟩
  filter_upwards [ae_mono (window_mono hb.1.2.le) hS] with y hy
  have hmin : sInf D ≤ g y/y := csInf_le ⟨_,hl⟩ ⟨y,hy,rfl⟩
  apply le_trans _ hmin
  rw [mul_comm]
  exact ((lt_div_iff₀ (by norm_num [slope] : 0 < slope)).mp hnear).le

#print axioms many_pointwise
#print axioms many_uniform_positive
#print axioms select_single_good_scale
end GreavesQuadratic
