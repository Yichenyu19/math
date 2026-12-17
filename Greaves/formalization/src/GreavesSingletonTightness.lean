import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

/-! The positive-singleton lower-end tightness argument of R36. -/

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Topology Interval

namespace GreavesMertens

private theorem singleton_packet_fan_bound {P : Type*} [DecidableEq P]
    (S L H : Finset P) (hL : L ⊆ S) (hH : H ⊆ S) (hdisj : Disjoint L H)
    (w d : P → ℝ) (C : Finset P → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p)
    (hc : ∀ p ∈ L, d p ≤ C {p})
    (hignore : ∀ p ∈ L, ∀ Q ∈ H.powerset, C (insert p Q) = C {p}) :
    (∑ p ∈ L, w p*max (d p) 0)*(∏ q ∈ H, (1+w q)) ≤
      ∑ T ∈ S.powerset, (∏ q ∈ T, w q)*|C T| := by
  classical
  let R := L ×ˢ H.powerset
  let join (v : P × Finset P) := insert v.1 v.2
  have hnot (v : P × Finset P) (hv : v ∈ R) : v.1 ∉ v.2 := by
    obtain ⟨hp,hQ⟩ := Finset.mem_product.mp hv
    exact fun hv => Finset.disjoint_left.mp hdisj hp ((Finset.mem_powerset.mp hQ) hv)
  have hsub : R.image join ⊆ S.powerset := by
    intro T hT
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hp,hQ⟩ := Finset.mem_product.mp hv
    exact Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hL hp,
      (Finset.mem_powerset.mp hQ).trans hH⟩)
  have hinj : Set.InjOn join R := by
    rintro ⟨p,Q⟩ hv ⟨p',Q'⟩ hv' he
    obtain ⟨hp,_⟩ := Finset.mem_product.mp hv
    obtain ⟨_,hQ'⟩ := Finset.mem_product.mp hv'
    change insert p Q = insert p' Q' at he
    have hpp : p = p' := by
      have hm : p ∈ insert p' Q' := he ▸ Finset.mem_insert_self p Q
      rcases Finset.mem_insert.mp hm with hh | hh
      · exact hh
      · exact False.elim (Finset.disjoint_left.mp hdisj hp ((Finset.mem_powerset.mp hQ') hh))
    subst p'
    have he' := congrArg (Finset.erase · p) he
    rw [Finset.erase_insert (hnot _ hv),Finset.erase_insert (hnot _ hv')] at he'
    exact Prod.ext rfl he'
  have hprod : (∏ q ∈ H, (1+w q)) = ∑ Q ∈ H.powerset, ∏ q ∈ Q, w q := by
    have h := Finset.prod_add w (fun _ => (1:ℝ)) (s:=H)
    simp only [Finset.prod_const_one,mul_one] at h
    simpa only [add_comm] using h
  have hfact :
      (∑ p ∈ L, w p*max (d p) 0)*(∏ q ∈ H, (1+w q)) =
        ∑ v ∈ R, (w v.1 * max (d v.1) 0)*(∏ q ∈ v.2, w q) := by
    rw [hprod,Finset.sum_product]
    simp only [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_comm
  calc
    _ = _ := hfact
    _ ≤ ∑ v ∈ R, (∏ q ∈ join v, w q)*|C (join v)| := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨hp,hQ⟩ := Finset.mem_product.mp hv
      have hd : max (d v.1) 0 ≤ |C {v.1}| :=
        max_le ((hc _ hp).trans (le_abs_self _)) (abs_nonneg _)
      have hn : 0 ≤ (∏ q ∈ v.2, w q) := Finset.prod_nonneg
        (fun q hq => hw q (hH ((Finset.mem_powerset.mp hQ) hq)))
      calc
        _ = (w v.1*(∏ q ∈ v.2, w q))*max (d v.1) 0 := by ring
        _ ≤ _ := by
          change _ ≤ (∏ q ∈ insert v.1 v.2, w q)*|C (insert v.1 v.2)|
          rw [hignore _ hp _ hQ,Finset.prod_insert (hnot _ hv)]
          exact mul_le_mul_of_nonneg_left hd (mul_nonneg (hw _ (hL hp)) hn)
    _ = ∑ T ∈ R.image join, (∏ q ∈ T, w q)*|C T| := (Finset.sum_image (f:=fun T : Finset P => (∏ q ∈ T, w q)*|C T|) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun T hT _ =>
      mul_nonneg (Finset.prod_nonneg (fun q hq => hw q ((Finset.mem_powerset.mp hT) hq))) (abs_nonneg _))

/-- Exact finite weighted form of the unique-low-atom insertion argument.
No independent choices or normalized probability are assumed. -/
theorem singleton_tightness_finite {P Q : Type*} [DecidableEq P] (S : Finset P) (J : Finset Q)
    (x w d : P → ℝ) (b θ : Q → ℝ) (C : Q → Finset P → ℝ)
    {u h M : ℝ} (hu : u ≤ h) (hw : ∀ p ∈ S, 0 ≤ w p)
    (hθ : ∀ q ∈ J, 0 ≤ θ q) (hlarge : ∀ q ∈ J, h ≤ b q)
    (hc : ∀ q ∈ J, ∀ p ∈ S, x p < u → d p ≤ C q {p})
    (hignore : ∀ q ∈ J, ∀ p ∈ S, x p < u → ∀ T ∈ (S.filter (fun p => b q < x p)).powerset,
      C q (insert p T) = C q {p})
    (hM : (∑ q ∈ J, θ q*(∑ T ∈ S.powerset, (∏ p ∈ T, w p)*|C q T|)) ≤ M) :
    (∑ p ∈ S.filter (fun p => x p < u), w p*max (d p) 0) *
      (∑ q ∈ J, θ q*(∏ p ∈ S.filter (fun p => b q < x p), (1+w p))) ≤ M := by
  classical
  let L := S.filter (fun p => x p < u)
  let H q := S.filter (fun p => b q < x p)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum ?_).trans hM
  intro q hq
  have hdisj : Disjoint L (H q) := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    have h₁ := (Finset.mem_filter.mp hp).2
    have h₂ := (Finset.mem_filter.mp hp').2
    exact (not_lt_of_ge ((hu.trans (hlarge q hq)).trans h₂.le)) h₁
  have hf := singleton_packet_fan_bound S L (H q) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hdisj w d (C q) hw
    (fun p hp => hc q hq p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
    (fun p hp T hT => hignore q hq p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2 T hT)
  simpa only [L,H,mul_left_comm] using mul_le_mul_of_nonneg_left hf (hθ q hq)

/-- The limiting averaging factor diverges logarithmically at the
lower endpoint. Coordinate x=1-b is the large-prime coordinate. -/
theorem singleton_tightness_integral_lower {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/2) :
    (1/2 : ℝ) * log ((1/2)/v) ≤
      ∫ x in (1/2 : ℝ)..(1-v), (1/(2*(1-x)))/x := by
  have hv₁ : (1/2:ℝ) ≤ 1-v := by linarith
  have hg : ContinuousOn (fun x : ℝ => (1/(2*(1-x)))/x) (Set.Icc (1/2) (1-v)) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have h₁ : x ≠ 0 := by linarith [hx.1]
    have h₂ : 2*(1-x) ≠ 0 := by linarith [hx.2]
    fun_prop
  have hf : ContinuousOn (fun x : ℝ => (1/2 : ℝ)*(1-x)⁻¹) (Set.Icc (1/2) (1-v)) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have h₁ : 1-x ≠ 0 := by linarith [hx.2]
    fun_prop
  have hlog : (∫ x in (1/2 : ℝ)..(1-v), (1-x)⁻¹) = log ((1/2)/v) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) 1]
    norm_num [integral_inv_of_pos hv (show (0:ℝ)<1/2 by norm_num)]
  rw [← hlog,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hv₁ (hf.intervalIntegrable_of_Icc hv₁) (hg.intervalIntegrable_of_Icc hv₁)
  intro x hx
  have hx₀ : 0 < x := by linarith [hx.1]
  have hx₁ : x ≤ 1 := by linarith [hx.2]
  have hp₀ : 0 ≤ (1:ℝ)/(2*(1-x)) := by positivity
  calc
    _ = 1/(2*(1-x)) := by
      have hn : 1-x ≠ 0 := by linarith [hx.2]
      field_simp [hn]
    _ ≤ _ := (le_div_iff₀ hx₀).mpr (mul_le_of_le_one_right hp₀ hx₁)

/-- An arbitrarily large lower limit for every sufficiently small v. -/
theorem singleton_tightness_integral_eventually (M : ℝ) :
    ∀ᶠ v : ℝ in 𝓝[>] 0, M < ∫ x in (1/2 : ℝ)..(1-v), (1/(2*(1-x)))/x := by
  let δ := min (1/2 : ℝ) ((1/2)/exp (2*(|M|+1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have he : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v ∧ v < δ :=
    Ioo_mem_nhdsGT hδ
  filter_upwards [he] with v hv
  have hcut := hv.2.trans_le (min_le_right _ _)
  have hfrac : exp (2*(|M|+1)) < (1/2)/v := by
    apply (lt_div_iff₀ hv.1).mpr
    rw [mul_comm]
    exact (lt_div_iff₀ (exp_pos _)).mp hcut
  have hlog := log_lt_log (exp_pos _) hfrac
  rw [log_exp] at hlog
  have hl := singleton_tightness_integral_lower hv.1 (hv.2.trans_le (min_le_left _ _)).le
  linarith only [hlog,hl,le_abs_self M]

#print axioms singleton_tightness_finite
#print axioms singleton_tightness_integral_lower
#print axioms singleton_tightness_integral_eventually

end GreavesMertens

#print axioms GreavesMertens.singleton_packet_fan_bound
