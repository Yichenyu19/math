import GreavesSignPrimeWindows

/-! The actual asymptotic sign-loss estimates of R36. We choose m
fixed after the desired error, then take D and B large; this avoids
a rate comparison between a moving m and the large-atom window. -/

open Set Finset Real Filter
open scoped BigOperators Nat.Prime Topology

namespace GreavesMertens

private theorem actual_sign_family_geometry {D h₀ B δ : ℝ} {S E : Finset ℕ}
    {θ : ℕ → ℝ} {c : Finset ℕ → ℝ}
    (hD : 1 < D) (h : PrimeSignData D h₀ B δ S E θ c) :
    (∀ p ∈ smallPrimes D S E, 0 ≤ primePosition D p ∧ primePosition D p ≤ 1/2 ∧ 0 ≤ odds θ p) ∧
    (∀ q ∈ largePrimes D S E, 1/2 < primePosition D q ∧ primePosition D q ≤ 1 ∧ 0 ≤ θ q) := by
  constructor
  · intro p hp
    obtain ⟨hpR,hpS⟩ := Finset.mem_filter.mp hp
    exact ⟨(position_retained_bounds hD S E hpR).1,hpS,(odds_nonneg_retained S E θ h.prob p hpR).1⟩
  · intro q hq
    obtain ⟨hqR,hqL⟩ := Finset.mem_filter.mp hq
    exact ⟨hqL,(position_retained_bounds hD S E hqR).2,(odds_nonneg_retained S E θ h.prob q hqR).2⟩

private theorem negativeCorrectionMass_nonneg {D h₀ B δ : ℝ} {S E : Finset ℕ}
    {θ : ℕ → ℝ} {c : Finset ℕ → ℝ}
    (h : PrimeSignData D h₀ B δ S E θ c) :
    0 ≤ negativeCorrectionMass (smallPrimes D S E) (largePrimes D S E) (odds θ) θ c := by
  unfold negativeCorrectionMass
  exact Finset.sum_nonneg (fun q hq =>
    mul_nonneg ((odds_nonneg_retained S E θ h.prob q (Finset.mem_filter.mp hq).1).2)
      (Finset.sum_nonneg (fun T hT => mul_nonneg (Finset.prod_nonneg (fun p hp =>
        (odds_nonneg_retained S E θ h.prob p (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).1).1))
        (le_max_right _ _))))

private theorem positiveMultipacketMass_nonneg {D h₀ B δ : ℝ} {S E : Finset ℕ}
    {θ : ℕ → ℝ} {c : Finset ℕ → ℝ}
    (h : PrimeSignData D h₀ B δ S E θ c) :
    0 ≤ positiveMultipacketMass (smallPrimes D S E) (odds θ) c := by
  unfold positiveMultipacketMass
  exact Finset.sum_nonneg (fun T hT =>
    mul_nonneg (Finset.prod_nonneg (fun p hp => (odds_nonneg_retained S E θ h.prob p
      (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hp)).1).1))
      (le_max_right _ _))

/-- Both sign losses really tend to zero on actual retained primes
for normalized violating kernels. No a.c. decomposition or signed
positive-part operation on the limit is assumed. -/
theorem actual_greaves_sign_losses_tendsto_zero {ι : Type*} {F : Filter ι}
    (D h₀ B δ : ι → ℝ) (S E : ι → Finset ℕ) (θ : ι → ℕ → ℝ) (c : ι → Finset ℕ → ℝ)
    (hD : Tendsto D F atTop) (hh₀ : Tendsto h₀ F (𝓝 0))
    (hB : Tendsto B F atTop) (hδ : Tendsto δ F (𝓝 0)) (hδ₀ : ∀ᶠ j in F, 0 < δ j)
    (hg : ∀ᶠ j in F, PrimeSignData (D j) (h₀ j) (B j) (δ j) (S j) (E j) (θ j) (c j)) :
    Tendsto (fun j => negativeCorrectionMass (smallPrimes (D j) (S j) (E j))
      (largePrimes (D j) (S j) (E j)) (odds (θ j)) (θ j) (c j)) F (𝓝 0) ∧
    Tendsto (fun j => positiveMultipacketMass (smallPrimes (D j) (S j) (E j))
      (odds (θ j)) (c j)) F (𝓝 0) := by
  classical
  obtain ⟨K,hK₀,hK⟩ := prime_sign_absolute_tails
  have hB' : Tendsto (fun j => -B j/2) F atBot := by
    have hh := tendsto_neg_atTop_atBot.comp (hB.atTop_div_const (show (0:ℝ)<2 by norm_num))
    exact hh.congr (fun j => by simp only [Function.comp_apply,neg_div])
  have hEt : Tendsto (fun j => K*exp (-B j/2)) F (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (tendsto_exp_atBot.comp hB').const_mul K
  have h2D := hD.eventually (eventually_ge_atTop (2:ℝ))
  have h12B := hB.eventually (eventually_ge_atTop (12:ℝ))
  have hδbig := hδ.eventually (gt_mem_nhds (show (0:ℝ)<1/20 by norm_num))
  have hezero : Tendsto (fun j => 1/(D j)^(1/2:ℝ)) F (𝓝 0) := by
    have hh := ((tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp hD).inv_tendsto_atTop
    exact hh.congr (fun j => by simp only [Pi.inv_apply,Function.comp_apply,one_div])
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n,hn⟩ := exists_nat_gt ((6000:ℝ)/ε)
    let m := n+8
    have hm : 8 ≤ m := by dsimp [m]; omega
    have hm₀N : 0 < m := by omega
    have hm₀ : (0:ℝ)<m := Nat.cast_pos.mpr hm₀N
    have hnm : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show n ≤ m by dsimp [m]; omega)
    have hmε : (6000:ℝ) < (m:ℝ)*ε := (div_lt_iff₀ hε).mp (hn.trans_le hnm)
    have hmε' : 2570/(m:ℝ) < ε/2 := by
      apply (div_lt_iff₀ hm₀).mpr
      linarith only [hmε,mul_div_assoc ε (m:ℝ) 2,mul_comm ε (m:ℝ),
        show ε/2*(m:ℝ) = ε*(m:ℝ)/2 by ring]
    let e j := 1/(D j)^(1/2:ℝ)
    have hete : ∀ᶠ j in F, e j < min ((1/40:ℝ)/16) (1/(m:ℝ)^2) :=
      hezero.eventually (gt_mem_nhds (lt_min (by norm_num) (by positivity)))
    have h4B := hB.eventually (eventually_ge_atTop ((m:ℝ)*4))
    have hbox := signWindow_box_eventually D h₀ B δ S E θ c hD hh₀ hg
      (min (1/40) (1/(m:ℝ))) (lt_min (by norm_num) (by positivity))
    filter_upwards [hg,h2D,h12B,hδbig,hete,h4B,hbox,
      hEt.eventually (gt_mem_nhds (show 0<ε/2 by positivity))] with j hj hjD hjB hjδ hje hj4 hjb hjTail
    have hjD' : 1 < D j := by linarith
    let X := smallPrimes (D j) (S j) (E j)
    let Y := largePrimes (D j) (S j) (E j)
    let J := signMedium (D j) (S j) (E j)
    let Z := signThin (D j) (S j) (E j) m
    have hgeom := actual_sign_family_geometry hjD' hj
    have hJ := signMedium_properties hjD' (S j) (E j)
    have hz : Z ⊆ Y := Finset.filter_subset _ _
    have hmeas := sign_windows_small_errors hjD' (S j) (E j) (θ j) hj.prob m hm
      (fun l r hl hlr hr => (hjb l r hl hlr hr).1)
    have hL q (hq : q ∈ Y) :
        1/2 < primePosition (D j) q ∧ primePosition (D j) q ≤ 1 ∧
          0 ≤ θ j q ∧ θ j q ≤ e j := by
      exact ⟨(hgeom.2 q hq).1,(hgeom.2 q hq).2.1,(hgeom.2 q hq).2.2,
        retained_large_atom_cap hjD' (S j) (E j) (θ j) (fun p hp => (hj.prob p hp).2) q hq⟩
    have hlevel (A : Finset ℕ) (hA : A ⊆ X ∪ Y) := hj.level A
      (by simpa only [X,Y,split_primes_union] using hA)
    have hsign (A : Finset ℕ) (hA : A ⊆ X ∪ Y) := hj.allowed A
      (by simpa only [X,Y,split_primes_union] using hA)
    have hbig q (hq : q ∈ Y \ Z) : 2/(m:ℝ) < 1-primePosition (D j) q := by
      apply lt_of_not_ge
      exact fun hq' => (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1,hq'⟩)
    have he₀ : 0 ≤ e j := div_nonneg zero_le_one (rpow_nonneg (by linarith) _)
    have h := negative_correction_integrated_bound (primePosition (D j)) (odds (θ j)) (θ j) (c j)
      X Y J Z (a:=1/40) (H:=2) (z:=7/(m:ℝ)) m (by norm_num) he₀
      (hje.trans_le (min_le_left _ _)).le (by norm_num) (by positivity)
      hjB (by linarith only [hjδ]) hm₀N (by linarith only [hj4])
      (split_primes_disjoint ..) hJ.1 hz hgeom.1 hL (fun q hq => (hJ.2 q hq).1)
      hbig hmeas.1 hmeas.2.1 hmeas.2.2 hlevel hsign hj.norm_U hj.norm_C
    have ht := (hK (D j) (h₀ j) (B j) (δ j) (S j) (E j) (θ j) (c j) hjD hj).2.trans_lt hjTail
    have heM : (m:ℝ)*e j ≤ 1/(m:ℝ) := by
      refine (mul_le_mul_of_nonneg_left (hje.trans_le (min_le_right _ _)).le hm₀.le).trans ?_
      field_simp [hm₀.ne']
      rfl
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (negativeCorrectionMass_nonneg hj)]
    calc
      _ ≤ _ := h
      _ ≤ 2570/(m:ℝ) + absoluteCorrectionTail X Y (primePosition (D j)) (odds (θ j)) (θ j) (c j) (B j/2) := by
        norm_num
        have he8 : 7/(m:ℝ)+(m:ℝ)*e j ≤ 8/(m:ℝ) := by
          rw [show (8:ℝ)=7+1 by norm_num,add_div]
          exact add_le_add (le_refl (7/(m:ℝ))) heM
        have he321 := mul_le_mul_of_nonneg_right he8 (show (0:ℝ) ≤ 321 by norm_num)
        have heq : 2/(m:ℝ)+(8/(m:ℝ))*321 = 2570/(m:ℝ) := by ring
        linarith only [he321,heq]
      _ < ε := by
        have htc : absoluteCorrectionTail X Y (primePosition (D j)) (odds (θ j)) (θ j) (c j) (B j/2) < ε/2 := ht
        linarith only [htc,hmε']
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let u := min (1/16:ℝ) (ε/10000)
    have hu : 0 < u := lt_min (by norm_num) (by positivity)
    have hu' : u ≤ 1/16 := min_le_left _ _
    have huε : u ≤ ε/10000 := min_le_right _ _
    have hsmall : (1/4:ℝ) ≤ 1/2-2*u := by linarith only [hu']
    have hsm : 1/2-2*u ≤ (1/2:ℝ) := by linarith only [hu]
    have hbox := signWindow_box_eventually D h₀ B δ S E θ c hD hh₀ hg (min u (1/40))
      (lt_min hu (by norm_num))
    filter_upwards [hg,h2D,h12B,hδbig,hδ₀,hδ.eventually (gt_mem_nhds hu),hbox,
      hEt.eventually (gt_mem_nhds (show 0<ε/2 by positivity))] with j hj hjD hjB hjδ hdpos hδu hjb hjTail
    have hjD' : 1 < D j := by linarith
    let X := smallPrimes (D j) (S j) (E j)
    let Y := largePrimes (D j) (S j) (E j)
    let J := signMedium (D j) (S j) (E j)
    have hgeom := actual_sign_family_geometry hjD' hj
    have hJ := signMedium_properties hjD' (S j) (E j)
    have h₁ := (hjb (1/2-2*u) (1/2) hsmall hsm (by norm_num)).2.trans_le (min_le_left _ _)
    have hpw := sign_endpoint_small_weight hjD' hu hu' hδu.le (S j) (E j) (θ j) hj.prob h₁
    have hmid := (hjb (3/5) (13/20) (by norm_num) (by norm_num) (by norm_num)).1.trans_le (min_le_right _ _)
    have ha : (1/40:ℝ) ≤ ∑ q ∈ J, θ j q := by
      have hlog : (1/20:ℝ) ≤ log ((13/20:ℝ)/(3/5)) := by
        have hh := log_le_sub_one_of_pos (show (0:ℝ)<(3/5)/(13/20) by norm_num)
        rw [log_div (by norm_num) (by norm_num)] at hh ⊢
        norm_num at hh
        linarith only [hh]
      change (1/40:ℝ) ≤ ∑ q ∈ signBox (D j) (3/5) (13/20) (S j) (E j), θ j q
      linarith only [(abs_lt.mp hmid).1,hlog]
    have hlevel (A : Finset ℕ) (hA : A ⊆ X ∪ Y) := hj.level A
      (by simpa only [X,Y,split_primes_union] using hA)
    have hsign (A : Finset ℕ) (hA : A ⊆ X ∪ Y) := hj.allowed A
      (by simpa only [X,Y,split_primes_union] using hA)
    have h := positive_multipacket_integrated_bound (primePosition (D j)) (odds (θ j)) (θ j) (c j)
      X Y J (a:=1/40) (by norm_num) hjB hdpos hjδ.le (split_primes_disjoint ..)
      hJ.1 hgeom.1 hgeom.2 hJ.2 ha hlevel hsign hj.norm_C
    have ht := (hK (D j) (h₀ j) (B j) (δ j) (S j) (E j) (θ j) (c j) hjD hj).1.trans_lt hjTail
    have hNonneg : 0 ≤ ∑ p ∈ X.filter (fun p => 1/2-2*δ j < primePosition (D j) p), odds (θ j) p :=
      Finset.sum_nonneg fun p hp => (hgeom.1 p (Finset.mem_filter.mp hp).1).2.2
    have hW := pow_le_pow_left₀ hNonneg hpw 2
    have hu2 : u^2 ≤ u := by nlinarith only [mul_nonneg hu.le (show 0 ≤ 1-u by linarith only [hu'])]
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (positiveMultipacketMass_nonneg hj)]
    calc
      _ ≤ _ := h
      _ ≤ 3240*u + absolutePacketTail X (primePosition (D j)) (odds (θ j)) (coefficientKernel (c j)) (B j/2) := by
        norm_num
        nlinarith only [hW,hu2]
      _ < ε := by
        have htc : absolutePacketTail X (primePosition (D j)) (odds (θ j)) (coefficientKernel (c j)) (B j/2) < ε/2 := ht
        linarith only [htc,huε,hε]

#print axioms actual_greaves_sign_losses_tendsto_zero

end GreavesMertens

#print axioms GreavesMertens.actual_sign_family_geometry

#print axioms GreavesMertens.negativeCorrectionMass_nonneg

#print axioms GreavesMertens.positiveMultipacketMass_nonneg
