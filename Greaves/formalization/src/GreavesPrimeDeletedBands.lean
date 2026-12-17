import GreavesPrimeBandConvergence
import GreavesPrimeFrequency
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact finite-box convergence after uniformly permitted R36 deletions. -/

open Set Finset Real Filter
open scoped BigOperators Nat.Prime Topology

namespace GreavesMertens

private theorem band_recip_le_pow_inverse {D a l r : ℝ} (hD : 1 < D) (_ha : 0 < a)
    (hal : a ≤ l) {p : ℕ} (hp : p ∈ primeBand (D^l) (D^r)) :
    1/(p : ℝ) ≤ 1/D^a := by
  have hD₀ : 0 < D := by linarith
  have hpa := ((mem_primeBand (rpow_nonneg hD₀.le _) (rpow_nonneg hD₀.le _)).mp hp).1
  exact one_div_le_one_div_of_le (rpow_pos_of_pos hD₀ _) 
    ((rpow_le_rpow_of_exponent_le hD.le hal).trans hpa.le)

theorem deleted_band_card_le {D a l r C : ℝ} (hD : 1 < D) (ha : 0 < a)
    (hal : a ≤ l) (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime)
    (hprod : (∏ p ∈ E, (p : ℝ)) ≤ D^C) :
    ((primeBand (D^l) (D^r) ∩ E).card : ℝ) ≤ C/a := by
  let K := primeBand (D^l) (D^r) ∩ E
  have hD₀ : 0 < D := by linarith
  have hDl := log_pos hD
  have hpos : 0 < ∏ p ∈ K, (p : ℝ) :=
    Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hE p (Finset.mem_inter.mp hp).2).pos
  have hprod' : (∏ p ∈ K, (p : ℝ)) ≤ D^C := by
    have hnat : (∏ p ∈ K, p) ≤ ∏ p ∈ E, p :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.inter_subset_right : K ⊆ E)
        (fun p hp _ => (hE p hp).one_lt.le)
    have hr : ((∏ p ∈ K, p : ℕ) : ℝ) ≤ ((∏ p ∈ E, p : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simp only [Nat.cast_prod] at hr
    exact hr.trans hprod
  have hlog := log_le_log hpos hprod'
  rw [log_prod (s:=K) (f:=fun p : ℕ => (p : ℝ)) (fun p hp => (Nat.cast_pos.mpr (hE p (Finset.mem_inter.mp hp).2).pos : (0:ℝ) < p).ne'),
    log_rpow hD₀] at hlog
  have hlow : (K.card : ℝ)*(a*log D) ≤ ∑ p ∈ K, log (p : ℝ) := by
    calc
      _ = ∑ _p ∈ K, a*log D := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        have hm := (mem_primeBand (rpow_nonneg hD₀.le _) (rpow_nonneg hD₀.le _)).mp
          (Finset.mem_inter.mp hp).1
        rw [← log_rpow hD₀]
        apply log_le_log (rpow_pos_of_pos hD₀ _)
        exact (rpow_le_rpow_of_exponent_le hD.le hal).trans hm.1.le
  apply (le_div_iff₀ ha).mpr
  apply (le_of_mul_le_mul_right ?_ hDl)
  rw [mul_assoc]
  exact hlow.trans hlog

theorem reciprocal_weight_perturbation {p : ℕ} (hp : p.Prime) {θ : ℝ}
    (hθlow : 1/((p : ℝ)+1) ≤ θ) (hθhigh : θ ≤ 1/(p : ℝ)) :
    |θ-1/(p : ℝ)| ≤ 2/(p : ℝ)^2 ∧
      |θ/(1-θ)-1/(p : ℝ)| ≤ 2/(p : ℝ)^2 := by
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : (0:ℝ) < p := by linarith
  have hp₁ : (0:ℝ) < (p : ℝ)-1 := by linarith
  have hpA : (0:ℝ) < (p : ℝ)+1 := by linarith
  have hθ₁ : θ < 1 := hθhigh.trans_lt ((div_lt_iff₀ hp₀).mpr (by linarith))
  have hθp : θ*(p : ℝ) ≤ 1 := (le_div_iff₀ hp₀).mp hθhigh
  have hθq : 1 ≤ θ*((p : ℝ)+1) := (div_le_iff₀ hpA).mp hθlow
  have ho₀ : 1/(p : ℝ) ≤ θ/(1-θ) := by
    apply (div_le_div_iff₀ hp₀ (sub_pos.mpr hθ₁)).mpr
    linarith only [hθq]
  have ho₁ : θ/(1-θ) ≤ 1/((p : ℝ)-1) := by
    apply (div_le_div_iff₀ (sub_pos.mpr hθ₁) hp₁).mpr
    linarith only [hθp]
  constructor
  · rw [abs_of_nonpos (sub_nonpos.mpr hθhigh)]
    have hb : 1/(p : ℝ)-1/((p : ℝ)+1) ≤ 2/(p : ℝ)^2 := by
      field_simp [hp₀.ne',hpA.ne']
      linarith
    linarith only [hb,hθlow]
  · rw [abs_of_nonneg (sub_nonneg.mpr ho₀)]
    have hb : 1/((p : ℝ)-1)-1/(p : ℝ) ≤ 2/(p : ℝ)^2 := by
      field_simp [hp₀.ne',hp₁.ne']
      nlinarith only [hp₂,mul_nonneg hp₀.le (show 0 ≤ (p : ℝ)-2 by linarith)]
    linarith only [hb,ho₁]

/-- Uniform shrinking error after deleting exceptional primes of
product ≤D^C and changing weights by at most K/p². No lower bound
on a moving box's width is assumed. -/
theorem deleted_power_band_error {D a l r C K : ℝ} (hD : 1 < D) (ha : 0 < a)
    (hal : a ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (hDa : 2 ≤ D^a) (hK : 0 ≤ K)
    (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) (hprod : (∏ p ∈ E, (p : ℝ)) ≤ D^C)
    (w : ℕ → ℝ) (hw : ∀ p ∈ primeBand (D^l) (D^r) \ E, |w p-1/(p : ℝ)| ≤ K/(p : ℝ)^2) :
    |(∑ p ∈ primeBand (D^l) (D^r) \ E, w p)-log (r/l)| ≤
      2*mertensConstant/(a*log D) + (C/a+K*(log (1/a)+2*mertensConstant/(a*log D)))/D^a := by
  let B := primeBand (D^l) (D^r)
  let Z := B \ E
  let A := B ∩ E
  let e := 2*mertensConstant/(a*log D)
  have hD₀ : 0 < D := by linarith
  have hDa₀ := rpow_pos_of_pos hD₀ a
  have hratio : log (r/l) ≤ log (1/a) :=
    log_le_log (div_pos (ha.trans_le (hal.trans hlr)) (ha.trans_le hal))
      ((div_le_div_of_nonneg_right hr (ha.trans_le hal).le).trans
        (one_div_le_one_div_of_le ha hal))
  have hs : |bandMass (D^l) (D^r)-log (r/l)| ≤ e :=
    reciprocal_power_band_uniform hD ha hal hlr hDa
  have hmass : bandMass (D^l) (D^r) ≤ log (1/a)+e := by
    linarith only [(abs_le.mp hs).2,hratio]
  have hA : ∑ p ∈ A, 1/(p:ℝ) ≤ (C/a)/D^a := by
    calc
      _ ≤ ∑ _p ∈ A, 1/D^a := Finset.sum_le_sum fun p hp =>
        band_recip_le_pow_inverse hD ha hal (Finset.mem_inter.mp hp).1
      _ = (A.card : ℝ)/D^a := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (deleted_band_card_le hD ha hal E hE hprod) hDa₀.le
  have hZ : |(∑ p ∈ Z, w p)-(∑ p ∈ Z, 1/(p:ℝ))| ≤ (K*(log (1/a)+e))/D^a := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ p ∈ Z, |w p-1/(p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Z, (K/D^a)*(1/(p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        refine (hw p hp).trans ?_
        have hpB := (Finset.mem_sdiff.mp hp).1
        calc
          _ = (K*(1/(p : ℝ)))*(1/(p : ℝ)) := by ring
          _ ≤ (K*(1/D^a))*(1/(p : ℝ)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (band_recip_le_pow_inverse hD ha hal hpB) hK) (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have hsub : ∑ p ∈ Z, 1/(p:ℝ) ≤ bandMass (D^l) (D^r) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset : Z ⊆ B) (fun _ _ _ => by positivity)
        calc
          _ ≤ (K/D^a)*(log (1/a)+e) := mul_le_mul_of_nonneg_left (hsub.trans hmass) (by positivity)
          _ = _ := by ring
  have hpart : (∑ p ∈ Z, 1/(p:ℝ))+(∑ p ∈ A, 1/(p:ℝ)) = bandMass (D^l) (D^r) := by
    have hf := Finset.sum_sdiff (f := fun p : ℕ => 1/(p:ℝ))
      (Finset.inter_subset_left : A ⊆ B)
    rw [show B \ A = Z by ext p; simp [Z,A,Finset.mem_sdiff]] at hf
    exact hf
  have hA₀ : 0 ≤ ∑ p ∈ A, 1/(p:ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  rw [abs_le] at ⊢ hZ hs
  constructor <;> linarith only [hZ.1,hZ.2,hs.1,hs.2,hpart,hA₀,hA,add_div (C/a) (K*(log (1/a)+e)) (D^a)]

/-- Explicit limiting-box statement for the two actual atom masses,
including initial deletion below the fixed box cutoff. -/
theorem deleted_actual_band_eventually {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ {l r h₀ : ℝ}, a ≤ l → l ≤ r → r ≤ 1 → h₀ ≤ a →
      ∀ (S E : Finset ℕ), S ⊆ Nat.primesLE ⌊D^h₀⌋₊ →
      (∀ p ∈ E, p.Prime) → (∏ p ∈ E, (p : ℝ)) ≤ D^(4:ℝ) →
      ∀ (θ : ℕ → ℝ), (∀ p ∈ primeBand (D^l) (D^r) \ (S ∪ E),
        1/((p:ℝ)+1) ≤ θ p ∧ θ p ≤ 1/(p:ℝ)) →
      |(∑ p ∈ primeBand (D^l) (D^r) \ (S ∪ E), θ p)-log (r/l)| < ε ∧
      |(∑ p ∈ primeBand (D^l) (D^r) \ (S ∪ E), θ p/(1-θ p))-log (r/l)| < ε := by
  let e (D : ℝ) := 2*mertensConstant/(a*log D)
  have hl : Tendsto (fun D : ℝ => a*log D) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop ha
  have he : Tendsto e atTop (𝓝 0) := tendsto_const_nhds.div_atTop hl
  have hh : Tendsto (fun D : ℝ => (4/a+2*(log (1/a)+e D))/D^a) atTop (𝓝 0) :=
    (tendsto_const_nhds.add ((tendsto_const_nhds.add he).const_mul 2)).div_atTop (tendsto_rpow_atTop ha)
  have hf : Tendsto (fun D : ℝ => e D + (4/a+2*(log (1/a)+e D))/D^a) atTop (𝓝 0) := by
    simpa only [add_zero] using he.add hh
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop (2:ℝ)),
    hf.eventually (gt_mem_nhds hε)] with D hD hDa heε l r h₀ hal hlr hr hh₀ S E hS hE hprod θ hθ
  have hD₀ : 0 < D := by linarith
  have hdisj : Disjoint (primeBand (D^l) (D^r)) S := by
    apply Finset.disjoint_left.mpr
    intro p hp hpS
    have h₁ := ((mem_primeBand (rpow_nonneg hD₀.le _) (rpow_nonneg hD₀.le _)).mp hp).1
    have h₂ := (Nat.le_floor_iff (rpow_nonneg hD₀.le _)).mp (Nat.mem_primesLE.mp (hS hpS)).1
    exact (not_lt_of_ge (h₂.trans (rpow_le_rpow_of_exponent_le hD.le (hh₀.trans hal)))) h₁
  have hsets : primeBand (D^l) (D^r) \ (S ∪ E) = primeBand (D^l) (D^r) \ E := by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_union]
    constructor
    · tauto
    · rintro ⟨hp,hpE⟩
      exact ⟨hp,fun h => h.elim (fun hpS => Finset.disjoint_left.mp hdisj hp hpS) hpE⟩
  rw [hsets] at hθ ⊢
  have hb : ∀ p ∈ primeBand (D^l) (D^r) \ E,
      |θ p-1/(p:ℝ)| ≤ 2/(p:ℝ)^2 ∧ |θ p/(1-θ p)-1/(p:ℝ)| ≤ 2/(p:ℝ)^2 := by
    intro p hp
    have hp' := ((mem_primeBand (rpow_nonneg hD₀.le _) (rpow_nonneg hD₀.le _)).mp
      (Finset.mem_sdiff.mp hp).1).2.2
    exact reciprocal_weight_perturbation hp' (hθ p hp).1 (hθ p hp).2
  exact ⟨(deleted_power_band_error hD ha hal hlr hr hDa (by norm_num) E hE hprod θ
      (fun p hp => (hb p hp).1)).trans_lt heε,
    (deleted_power_band_error hD ha hal hlr hr hDa (by norm_num) E hE hprod
      (fun p => θ p/(1-θ p)) (fun p hp => (hb p hp).2)).trans_lt heε⟩

#print axioms deleted_actual_band_eventually
#print axioms deleted_band_card_le
#print axioms reciprocal_weight_perturbation
#print axioms deleted_power_band_error

end GreavesMertens

#print axioms GreavesMertens.band_recip_le_pow_inverse
