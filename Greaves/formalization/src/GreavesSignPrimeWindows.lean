import GreavesPrimeSignInputs

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Nat.Prime Topology

namespace GreavesMertens

noncomputable def signBox (D l r : ℝ) (S E : Finset ℕ) :=
  primeBand (D^l) (D^r) \ (S ∪ E)

noncomputable def signMedium (D : ℝ) (S E : Finset ℕ) := signBox D (3/5) (13/20) S E

noncomputable def signThin (D : ℝ) (S E : Finset ℕ) (m : ℕ) :=
  (largePrimes D S E).filter (fun q => 1-primePosition D q ≤ 2/(m:ℝ))

theorem signBox_mem {D l r : ℝ} (hD : 1 < D) (hr : r ≤ 1) (S E : Finset ℕ)
    (q : ℕ) :
    q ∈ signBox D l r S E ↔ q ∈ retainedPrimes D S E ∧ l < primePosition D q ∧ primePosition D q ≤ r := by
  unfold signBox
  rw [← atomBand_retainedPrimes_eq hD hr]
  exact Finset.mem_filter

theorem signMedium_properties {D : ℝ} (hD : 1 < D) (S E : Finset ℕ) :
    signMedium D S E ⊆ largePrimes D S E ∧
      ∀ q ∈ signMedium D S E, 7/20 ≤ 1-primePosition D q ∧ 1-primePosition D q ≤ 2/5 := by
  constructor
  · intro q hq
    have hh := (signBox_mem hD (by norm_num : (13/20:ℝ)≤1) S E q).mp hq
    exact Finset.mem_filter.mpr ⟨hh.1,by linarith only [hh.2.1]⟩
  · intro q hq
    have hh := (signBox_mem hD (by norm_num : (13/20:ℝ)≤1) S E q).mp hq
    constructor <;> linarith only [hh.2.1,hh.2.2]

theorem signBox_large_eq {D : ℝ} (hD : 1 < D) (S E : Finset ℕ) :
    signBox D (1/2) 1 S E = largePrimes D S E := by
  ext q
  rw [signBox_mem hD le_rfl]
  simp only [largePrimes,Finset.mem_filter]
  exact ⟨fun hq => ⟨hq.1,hq.2.1⟩,
    fun hq => ⟨hq.1,hq.2,(position_retained_bounds hD S E hq.1).2⟩⟩

theorem signThin_subset_box {D : ℝ} (hD : 1 < D) (S E : Finset ℕ) (m : ℕ) (hm : 0 < m) :
    signThin D S E m ⊆ signBox D (1-3/(m:ℝ)) 1 S E := by
  intro q hq
  obtain ⟨hq,hβ⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqR,hql⟩ := Finset.mem_filter.mp hq
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have hh : 2/(m:ℝ) < 3/(m:ℝ) := div_lt_div_of_pos_right (by norm_num) hm₀
  exact (signBox_mem hD le_rfl S E q).mpr ⟨hqR,
    by linarith only [hβ,hh],(position_retained_bounds hD S E hqR).2⟩

theorem signWindow_box_eventually {ι : Type*} {F : Filter ι}
    (D h₀ B δ : ι → ℝ) (S E : ι → Finset ℕ) (θ : ι → ℕ → ℝ) (c : ι → Finset ℕ → ℝ)
    (hD : Tendsto D F atTop) (hh₀ : Tendsto h₀ F (𝓝 0))
    (hs : ∀ᶠ j in F, PrimeSignData (D j) (h₀ j) (B j) (δ j) (S j) (E j) (θ j) (c j))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in F, ∀ l r : ℝ, 1/4 ≤ l → l ≤ r → r ≤ 1 →
      |(∑ q ∈ signBox (D j) l r (S j) (E j), θ j q)-log (r/l)| < ε ∧
      |(∑ q ∈ signBox (D j) l r (S j) (E j), odds (θ j) q)-log (r/l)| < ε := by
  filter_upwards [hs,hD.eventually (eventually_gt_atTop (1:ℝ)),hh₀.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/4 by norm_num)),hD.eventually (deleted_actual_band_eventually
      (show (0:ℝ) < 1/4 by norm_num) hε)] with j hj hjD hjh₀ hBox l r hl hlr hr
  have hθ (p : ℕ) (hp : p ∈ signBox (D j) l r (S j) (E j)) :
      1/((p:ℝ)+1) ≤ θ j p ∧ θ j p ≤ 1/(p:ℝ) :=
    hj.prob p ((signBox_mem hjD hr (S j) (E j) p).mp hp).1
  exact hBox hl hlr hr hjh₀.le (S j) (E j) hj.initial hj.exceptions_prime hj.exceptions_prod (θ j) hθ

private theorem log_upper_ratio {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    log (r/l) ≤ (r-l)/l := by
  have h := log_le_sub_one_of_pos (div_pos hr hl)
  rwa [sub_div,div_self hl.ne']

private theorem log_lower_ratio {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hr : r ≤ 1) :
    r-l ≤ log (r/l) := by
  have hr₀ := hl.trans_le hlr
  have h := log_le_sub_one_of_pos (div_pos hl hr₀)
  rw [log_div hl.ne' hr₀.ne',← neg_sub,← log_div hr₀.ne' hl.ne'] at h
  have hh : r-l ≤ (r-l)/r :=
    (le_div_iff₀ hr₀).mpr (mul_le_of_le_one_right (sub_nonneg.mpr hlr) hr)
  have he : (r-l)/r = 1-l/r := by rw [sub_div,div_self hr₀.ne']
  linarith only [hh,he,h]

theorem sign_windows_small_errors {D : ℝ} (hD : 1 < D) (S E : Finset ℕ) (θ : ℕ → ℝ)
    (hθ : ∀ p ∈ retainedPrimes D S E, 1/((p:ℝ)+1) ≤ θ p ∧ θ p ≤ 1/(p:ℝ))
    (m : ℕ) (hm : 8 ≤ m)
    (hb : ∀ l r : ℝ, 1/4 ≤ l → l ≤ r → r ≤ 1 →
      |(∑ q ∈ signBox D l r S E, θ q)-log (r/l)| < min (1/40) (1/(m:ℝ))) :
    (1/40:ℝ) ≤ (∑ q ∈ signMedium D S E, θ q) ∧
      (∑ q ∈ largePrimes D S E, θ q) ≤ 2 ∧
      (∑ q ∈ signThin D S E m, θ q) ≤ 7/(m:ℝ) := by
  have hm₀ : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm' : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hmed := hb (3/5) (13/20) (by norm_num) (by norm_num) (by norm_num)
  have hL := hb (1/2) 1 (by norm_num) (by norm_num) le_rfl
  rw [signBox_large_eq hD S E] at hL
  have hll := log_upper_ratio (show (0:ℝ)<1/2 by norm_num) zero_lt_one
  norm_num at hll
  have hmed' := log_lower_ratio (show (0:ℝ)<3/5 by norm_num)
    (show (3/5:ℝ)≤13/20 by norm_num) (show (13/20:ℝ)≤1 by norm_num)
  have he : min (1/40:ℝ) (1/(m:ℝ)) ≤ 1/40 := min_le_left _ _
  refine ⟨by unfold signMedium; linarith only [(abs_lt.mp hmed).1,he,hmed'], ?_, ?_⟩
  · linarith only [(abs_lt.mp hL).2,he,hll]
  have h₃ : 3/(m:ℝ) ≤ 3/8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm'
  have hβ : 1/2 ≤ 1-3/(m:ℝ) := by linarith only [h₃]
  have hβ₀ : 0 < 1-3/(m:ℝ) := by linarith only [hβ]
  have hβ₁ : 1-3/(m:ℝ) ≤ 1 := by linarith [show (0:ℝ) ≤ 3/(m:ℝ) by positivity]
  have hb' := hb (1-3/(m:ℝ)) 1 (by linarith only [hβ]) hβ₁ le_rfl
  have hupper := log_upper_ratio hβ₀ zero_lt_one
  have hnum : 1-(1-3/(m:ℝ)) = 3/(m:ℝ) := by ring
  rw [hnum] at hupper
  have hu : log (1/(1-3/(m:ℝ))) ≤ 6/(m:ℝ) := by
    refine hupper.trans ((div_le_div_of_nonneg_left (show 0 ≤ 3/(m:ℝ) by positivity)
      (show (0:ℝ) < 1/2 by norm_num) hβ).trans (by ring_nf; exact le_rfl))
  have he' : min (1/40:ℝ) (1/(m:ℝ)) ≤ 1/(m:ℝ) := min_le_right _ _
  have hsub := signThin_subset_box hD S E m (show 0 < m by omega)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f:=θ) hsub (fun p hp _ =>
    (odds_nonneg_retained S E θ hθ p ((signBox_mem hD le_rfl S E p).mp hp).1).2)
  linarith only [hsum,(abs_lt.mp hb').2,he',hu,add_div (6:ℝ) 1 (m:ℝ)]

theorem sign_endpoint_small_weight {D u δ : ℝ} (hD : 1 < D) (hu : 0 < u)
    (hu' : u ≤ 1/16) (hδ : δ ≤ u) (S E : Finset ℕ) (θ : ℕ → ℝ)
    (hθ : ∀ p ∈ retainedPrimes D S E, 1/((p:ℝ)+1) ≤ θ p ∧ θ p ≤ 1/(p:ℝ))
    (hband : |(∑ p ∈ signBox D (1/2-2*u) (1/2) S E, odds θ p)-
      log ((1/2)/(1/2-2*u))| < u) :
    (∑ p ∈ (smallPrimes D S E).filter (fun p => 1/2-2*δ < primePosition D p), odds θ p) ≤ 9*u := by
  have hl : 1/4 ≤ 1/2-2*u := by linarith
  have hl₀ : 0 < 1/2-2*u := by linarith
  have h := log_upper_ratio hl₀ (show (0:ℝ)<1/2 by norm_num)
  have hnum : (1/2:ℝ)-(1/2-2*u) = 2*u := by ring
  rw [hnum] at h
  have hlog : log ((1/2)/(1/2-2*u)) ≤ 8*u := by
    refine h.trans ((div_le_div_of_nonneg_left (show 0 ≤ 2*u by positivity)
      (show (0:ℝ) < 1/4 by norm_num) hl).trans (by ring_nf; exact le_rfl))
  have hsub : (smallPrimes D S E).filter (fun p => 1/2-2*δ < primePosition D p) ⊆
      signBox D (1/2-2*u) (1/2) S E := by
    intro p hp
    obtain ⟨hS,hp₁⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpR,hp₂⟩ := Finset.mem_filter.mp hS
    exact (signBox_mem hD (by norm_num : (1/2:ℝ)≤1) S E p).mpr ⟨hpR,by linarith,hp₂⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f:=odds θ) hsub (fun p hp _ =>
    (odds_nonneg_retained S E θ hθ p ((signBox_mem hD (by norm_num : (1/2:ℝ)≤1) S E p).mp hp).1).1)
  linarith only [hsum,(abs_lt.mp hband).2,hlog]

#print axioms signWindow_box_eventually
#print axioms sign_windows_small_errors
#print axioms sign_endpoint_small_weight
end GreavesMertens

#print axioms GreavesMertens.log_upper_ratio

#print axioms GreavesMertens.log_lower_ratio
