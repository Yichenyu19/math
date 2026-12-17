import GreavesReciprocalMix
import GreavesPrimeBands
import GreavesResampling

/-! The original R37 free band is a fixed positive logarithmic-width interval,
not a dyadic interval; this supplies an absolute lower reserve normalizer. -/
noncomputable section
open Finset Filter
open scoped BigOperators
open GreavesMertens GreavesResampling GreavesReserves

namespace GreavesBulk

def wideFreeBand (X : ℕ) (t : ℝ) : Finset ℕ :=
  primeBand ((X : ℝ)^(1-t/2)) ((X : ℝ)^(1-t/3))

theorem mem_wideFreeBand {X p : ℕ} {t : ℝ} :
    p ∈ wideFreeBand X t ↔ p.Prime ∧
      (X : ℝ)^(1-t/2) < (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ)^(1-t/3) := by
  unfold wideFreeBand
  rw [mem_primeBand (by positivity) (by positivity)]
  tauto

private def rwgt (p : ℕ) : ℝ := 1/(p : ℝ)

private theorem reciprocalPacket_eq_product (s : Finset ℕ) :
    reciprocalPacket s = ∏ p ∈ s, rwgt p := by
  unfold reciprocalPacket rwgt
  simp only [one_div, Nat.cast_prod, Finset.prod_inv_distrib]

theorem normalizer_powersetCard_eq_elementary (S : Finset ℕ) (k : ℕ) :
    normalizer (S.powersetCard k) = elementary rwgt S k := by
  unfold normalizer elementary
  exact Finset.sum_congr rfl fun s _ => reciprocalPacket_eq_product s

private theorem incidence_ge_first (S : Finset ℕ) (K : ℕ) (p : ℕ)
    (h₀ : 0 < normalizer (S.powersetCard K)) (h₁ : 0 < normalizer (S.powersetCard (K+1))) :
    hitMass rwgt S {p} K / (2*normalizer (S.powersetCard K)) ≤
      incidenceMass (S.powersetCard K ∪ S.powersetCard (K+1))
        (reciprocalMix (S.powersetCard K) (S.powersetCard (K+1))) p := by
  classical
  let F₀ := S.powersetCard K
  let F₁ := S.powersetCard (K+1)
  have hD : Disjoint F₀ F₁ := Finset.disjoint_left.mpr (fun s h₀ h₁ => by
    have a := (mem_powersetCard.mp h₀).2
    have b := (mem_powersetCard.mp h₁).2
    omega)
  unfold incidenceMass hitMass
  change (∑ T ∈ F₀.filter ({p} ⊆ ·), ∏ q ∈ T, rwgt q) / (2*normalizer F₀) ≤ _
  rw [Finset.sum_div]
  simp only [Finset.singleton_subset_iff]
  calc
    _ = ∑ T ∈ F₀.filter (p ∈ ·), reciprocalMix F₀ F₁ T := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [reciprocalMix, ite_eq_left (mem_filter.mp hs).1, reciprocalPacket_eq_product]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro T hT
        exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hT).1,(mem_filter.mp hT).2⟩
      · intro T _ _
        have hr : 0 ≤ reciprocalPacket T := one_div_nonneg.mpr (Nat.cast_nonneg _)
        unfold reciprocalMix
        split
        · exact div_nonneg hr (by positivity)
        · split
          · exact div_nonneg hr (by positivity)
          · rfl

/-- For each fixed K≥1, all widths and constants are uniform in X and p.
The exact family sizes and normalization give E[#free] = K+1/2, and the
actual inclusion of every free p has mass at least bmin/p. -/
theorem wide_free_reserve_budget (t : ℝ) (K : ℕ) (ht : 0 < t) (htmax : t < 1)
    (hK : 0 < K) :
    ∃ z bmin C : ℝ, 0 < z ∧ 0 < bmin ∧ 0 < C ∧
    ∀ᶠ X : ℕ in atTop,
      let S := wideFreeBand X t
      let F₀ := S.powersetCard K
      let F₁ := S.powersetCard (K+1)
      z ≤ normalizer F₀ ∧ z ≤ normalizer F₁ ∧
        (∑ p ∈ S, (1 : ℝ)/(p : ℝ)) ≤ C ∧
        (∑ s ∈ F₀ ∪ F₁, reciprocalMix F₀ F₁ s) = 1 ∧
        (∑ p ∈ S, incidenceMass (F₀ ∪ F₁) (reciprocalMix F₀ F₁) p) = (K : ℝ) + 1/2 ∧
        ∀ p ∈ S, bmin/(p : ℝ) ≤ incidenceMass (F₀ ∪ F₁) (reciprocalMix F₀ F₁) p := by
  let a : ℝ := 1-t/2
  let b : ℝ := 1-t/3
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a,b]; linarith
  have hb := ha.trans hab
  have hgap := sub_pos.mpr hab
  let L := (b-a)/(2*b)
  let C := 2*(b-a)/a
  have hL : 0 < L := by dsimp [L]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  let e : ℝ := L / (2*((K : ℝ)+2))
  have he : 0 < e := by dsimp [e]; positivity
  let q (j : ℕ) := (L/2)^j/(Nat.factorial j : ℝ)
  have hq (j : ℕ) : 0 < q j := by dsimp [q]; positivity
  let Q := C^K/(Nat.factorial K : ℝ)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let bmin := q (K-1)/(2*Q)
  refine ⟨min (q K) (q (K+1)),bmin,C,lt_min (hq _) (hq _),by dsimp [bmin]; positivity,hC,?_⟩
  have hBand := tendsto_natCast_atTop_atTop.eventually (reciprocal_power_band_eventually ha hab)
  have hCut : ∀ᶠ X : ℕ in atTop, 1/e ≤ (X : ℝ)^a :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop ha).eventually (eventually_ge_atTop _))
  filter_upwards [hBand,hCut] with X hBand hCut
  let S := wideFreeBand X t
  let F₀ := S.powersetCard K
  let F₁ := S.powersetCard (K+1)
  have htot₀ : L ≤ ∑ p ∈ S, rwgt p := hBand.1
  have htot₁ : (∑ p ∈ S, rwgt p) ≤ C := hBand.2
  have hpos (p : ℕ) (hp : p ∈ S) : (0 : ℝ) < p := by
    exact_mod_cast (mem_wideFreeBand.mp hp).1.pos
  have hw₀ (p : ℕ) (_hp : p ∈ S) : 0 ≤ rwgt p := by dsimp [rwgt]; positivity
  have hw₁ (p : ℕ) (hp : p ∈ S) : rwgt p ≤ e := by
    apply (div_le_iff₀ (hpos p hp)).mpr
    have h := hCut.trans (mem_wideFreeBand.mp hp).2.1.le
    have hh := (div_le_iff₀ he).mp h
    simpa [mul_comm] using hh
  have hqlo (j : ℕ) (A : Finset ℕ) (hAS : A ⊆ S) (hc : A.card ≤ 1)
      (hj : j ≤ K+1) : q j ≤ elementary rwgt (S \ A) j := by
    have hcap : (↑(1+j : ℕ) : ℝ) ≤ (K : ℝ)+2 := by
      exact_mod_cast (show 1+j ≤ K+2 by omega)
    have htE : (↑(1+j : ℕ) : ℝ)*e ≤ L/2 := calc
      _ ≤ ((K : ℝ)+2)*e := mul_le_mul_of_nonneg_right hcap he.le
      _ = _ := by dsimp [e]; field_simp
    have hb' : L/2 ≤ (∑ p ∈ S, rwgt p) - (↑(1+j : ℕ) : ℝ)*e := by linarith
    have hh := (elementary_uniform_after_deletion rwgt S A 1 j hAS hc he.le hw₀ hw₁
      ((show 0 ≤ L/2 by positivity).trans hb')).1
    apply (div_le_iff₀ (show (0 : ℝ) < (Nat.factorial j : ℝ) by positivity)).mpr
    rw [mul_comm]
    exact (pow_le_pow_left₀ (by positivity) hb' _).trans hh
  have hz₀ : q K ≤ normalizer F₀ := by
    rw [normalizer_powersetCard_eq_elementary]
    simpa using hqlo K ∅ (empty_subset S) (by simp) (by omega)
  have hz₁ : q (K+1) ≤ normalizer F₁ := by
    rw [normalizer_powersetCard_eq_elementary]
    simpa using hqlo (K+1) ∅ (empty_subset S) (by simp) (by omega)
  have hz' (j : ℕ) : 0 < q j := hq j
  have hQ₀ : normalizer F₀ ≤ Q := by
    rw [normalizer_powersetCard_eq_elementary]
    apply (le_div_iff₀ (show (0 : ℝ) < (Nat.factorial K : ℝ) by positivity)).mpr
    rw [mul_comm]
    exact (elementary_factorial_upper rwgt S K hw₀).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg hw₀) htot₁ _)
  obtain ⟨hNorm,hDegree⟩ := reciprocal_mix_normalization S F₀ F₁ K
    (fun s hs => (mem_powersetCard.mp hs).2) (fun s hs => (mem_powersetCard.mp hs).2)
    (fun s hs => (mem_powersetCard.mp hs).1) (fun s hs => (mem_powersetCard.mp hs).1)
    ((hz' _).trans_le hz₀) ((hz' _).trans_le hz₁)
  refine ⟨(min_le_left _ _).trans hz₀,(min_le_right _ _).trans hz₁,htot₁,hNorm,hDegree,?_⟩
  intro p hp
  have hh := incidence_ge_first S K p ((hz' _).trans_le hz₀) ((hz' _).trans_le hz₁)
  have heq : hitMass rwgt S {p} K = rwgt p * elementary rwgt (S \ {p}) (K-1) := by
    have hs : ({p} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hp
    rw [hitMass_eq rwgt hs (by simpa using (Nat.succ_le_of_lt hK))]
    simp
  have hnum : rwgt p * q (K-1) ≤ hitMass rwgt S {p} K := by
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hqlo (K-1) {p} (singleton_subset_iff.mpr hp)
      (by simp) (by omega)) (hw₀ p hp)
  calc
    _ = (rwgt p * q (K-1)) / (2*Q) := by dsimp [bmin,rwgt]; ring
    _ ≤ hitMass rwgt S {p} K / (2*Q) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ hitMass rwgt S {p} K / (2*normalizer F₀) :=
      div_le_div_of_nonneg_left ((mul_nonneg (hw₀ p hp) (hq _).le).trans hnum)
        (mul_pos (by norm_num) ((hz' _).trans_le hz₀)) (mul_le_mul_of_nonneg_left hQ₀ (by norm_num))
    _ ≤ _ := hh

#print axioms mem_wideFreeBand
#print axioms normalizer_powersetCard_eq_elementary
#print axioms wide_free_reserve_budget


/-- Choose the uniform withdrawal constant ρ before any sieve thickness,
translation, class, or actual law. The only analytic law input here is
the original pointwise lower bound with its fixed positive c. -/
theorem wide_free_constant_withdrawal (t : ℝ) (K : ℕ) (c : ℝ)
    (ht : 0 < t) (htmax : t < 1) (hK : 0 < K) (hc : 0 < c) :
    ∃ ρ bmin C : ℝ, 0 < ρ ∧ 0 < bmin ∧ 0 < C ∧
    ∀ᶠ X : ℕ in atTop,
      let S := wideFreeBand X t
      let F₀ := S.powersetCard K
      let F₁ := S.powersetCard (K+1)
      let F := F₀ ∪ F₁
      let w := reciprocalMix F₀ F₁
      (∑ p ∈ S, (1 : ℝ)/(p : ℝ)) ≤ C ∧
      (∑ s ∈ F, w s) = 1 ∧
      (∑ p ∈ S, incidenceMass F w p) = (K : ℝ)+1/2 ∧
      (∀ p ∈ S, bmin/(p : ℝ) ≤ incidenceMass F w p) ∧
      ∀ (supp lows : Finset ℕ) (π : ℕ → ℝ),
        (∀ l ∈ lows, 0 < l) →
        (∀ n ∉ supp, π n = 0) →
        (∀ l ∈ lows, ∀ s ∈ F, c/(packetColumn l s : ℝ) ≤ π (packetColumn l s)) →
        (∀ s ∈ F, 0 ≤ w s) ∧
        (∀ l ∈ lows, ∀ s ∈ F, packetColumn l s ∈ supp) ∧
        ∀ l ∈ lows, ∀ s ∈ F, (ρ/(l : ℝ))*w s ≤ π (packetColumn l s) := by
  obtain ⟨z,bmin,C,hz,hb,hC,hEv⟩ := wide_free_reserve_budget t K ht htmax hK
  refine ⟨c*z,bmin,C,mul_pos hc hz,hb,hC,?_⟩
  filter_upwards [hEv] with X hX
  rcases hX with ⟨hz₀,hz₁,hRec,hNorm,hSum,hDeg⟩
  refine ⟨hRec,hNorm,hSum,hDeg,?_⟩
  intro supp lows π hL hπzero hπlo
  let S := wideFreeBand X t
  let F₀ := S.powersetCard K
  let F₁ := S.powersetCard (K+1)
  exact reciprocal_mix_supported_and_dominated supp lows S F₀ F₁
    (c*z) c z π (mul_nonneg hc.le hz.le) hc hz (by nlinarith [mul_pos hc hz])
    hz₀ hz₁ hL (fun p hp => (mem_wideFreeBand.mp hp).1.pos)
    (fun s hs => (mem_union.mp hs).elim (fun h => (mem_powersetCard.mp h).1)
      (fun h => (mem_powersetCard.mp h).1)) hπzero hπlo

#print axioms wide_free_constant_withdrawal

end GreavesBulk

#print axioms GreavesBulk.reciprocalPacket_eq_product

#print axioms GreavesBulk.incidence_ge_first
