import GreavesActualSmoothedPacketLaw

/-! Actual clipping, logarithmic redraw, and all-moduli construction from
the precise finite reciprocal-probability statement of R36, with all
parameter choices made in the original order. -/
noncomputable section
namespace GreavesResampling
open Filter Finset GreavesPacketLaw GreavesFinite GreavesBridge
open scoped BigOperators
set_option maxHeartbeats 2800000

/-- The asserted finite R36 law, including the larger-cutoff clause.
The deletion bound and strictly allowed size/height set are unchanged. -/
def R36FiniteReciprocalPacketAssertion (τ B₀ δ α : ℝ) : Prop :=
  ∀ B : ℝ, B₀ ≤ B → UniformDeletedReciprocalPacketLawNat τ B δ α

/-- The downstream input now follows from the precise finite statement
of R36, not from a separately assumed smoothed packet law. -/
theorem R37_analytic_laws_of_R36_finite_packet (τ B₀ δ α : ℝ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 2/3) (hδ : 0 < δ) (hδ1 : δ < 1/20) (hα : 0 < α)
    (h : R36FiniteReciprocalPacketAssertion τ B₀ δ α) :
    R37AnalyticPacketLaws τ (δ/4) := by
  intro t ht htτ
  let K : ℕ := ⌈10/t⌉₊
  let B : ℝ := max B₀ ((K : ℝ)+4)
  have hBbase : (K : ℝ)+4 ≤ B := le_max_right _ _
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hBbase
  let c : ℝ := min (1/8) (δ/(16*(B+1)))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc8 : c ≤ 1/8 := min_le_left _ _
  have hcsmall : c*(16*(B+1)) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right (1/8 : ℝ) (δ/(16*(B+1))))
  have hcδ : 2*c*B+c ≤ δ/2 := by
    nlinarith only [hcsmall,hc,hB,mul_nonneg hc.le hB.le]
  have hK : 10 ≤ (K : ℝ)*t := (div_le_iff₀ ht).mp (Nat.le_ceil (10/t))
  let M : ℕ := ⌈((1+2*c)*B)/t⌉₊
  let N : ℕ := ⌈(M : ℝ)/c⌉₊+1
  let A : ℕ := ⌈(1+2*c)*B+c⌉₊
  have hN : 0 < N := by unfold N; omega
  let ξ := (1-t)/(N : ℝ)
  have ht1 : t ≤ 2/3 := htτ.trans hτ1
  have hξ₀ : 0 ≤ ξ := by dsimp [ξ]; exact div_nonneg (by linarith) (by positivity)
  have hcm : (M : ℝ) ≤ c*(N : ℝ) := by
    have hNM : (M : ℝ)/c ≤ N :=
      (Nat.le_ceil _).trans (by unfold N; exact_mod_cast Nat.le_succ _)
    have hh := (div_le_iff₀ hc).mp hNM
    simpa [mul_comm] using hh
  have hξ : ξ*(M : ℝ) ≤ c := by
    unfold ξ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
    calc
      _ ≤ 1*(M : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by simpa using hcm
  have hBM : ((1+2*c)*B)/t ≤ M := Nat.le_ceil _
  have hBhi : B ≤ (1+2*c)*B := by nlinarith only [mul_nonneg hc.le hB.le]
  have hMR : ((K : ℝ)+2)/t ≤ M :=
    (div_le_div_of_nonneg_right (show (K : ℝ)+2 ≤ (1+2*c)*B by linarith) ht.le).trans hBM
  obtain ⟨b,hb,hb1,hMass⟩ := eventually_actualBin_mass_lower t N ht (by linarith) hN
  obtain ⟨ρ,hρ,hClip⟩ := eventually_clipped_R37_law_nat_of_law ht htτ (by linarith) hα
    (h B (le_max_left _ _))
  let Cπ : ℕ := ⌈2*(((M : ℝ)+1)^M/b^M)^N⌉₊
  refine ⟨ρ,1,Cπ,2^M,A,hρ,?_⟩
  intro ε hε
  obtain ⟨e,he,hE⟩ := uniform_gamma_good M N b (1-min (1/2:ℝ) (ε/4)) hb
    (by have := lt_min (by norm_num : (0:ℝ) < 1/2) (show 0 < ε/4 by positivity); linarith)
  have hELarge :
      ∀ᶠ X : ℕ in atTop, (1 : ℝ)/(X : ℝ)^t ≤ e := by
    have hExp : ∀ᶠ X : ℕ in atTop, 1/e ≤ (X : ℝ)^t :=
      ((tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
        (eventually_ge_atTop (1/e))
    filter_upwards [hExp] with X hX
    have hpos : 0 < (X : ℝ)^t := (one_div_pos.mpr he).trans_le hX
    have hh := one_div_le_one_div_of_le (one_div_pos.mpr he) hX
    rwa [one_div_one_div] at hh
  have hG := hE e he.le le_rfl
  filter_upwards [eventually_gt_atTop (1:ℕ),hClip c hc (hc8.trans (by norm_num)),hMass,hELarge]
    with X hX hClipX hMassX hELarge
  obtain ⟨hlo,hhi,hd,ν,hν⟩ := hClipX
  let D : ℕ := ⌈(X : ℝ)^(1+c)⌉₊
  let Λ : ℝ := Real.log (D : ℝ)/Real.log (X : ℝ)
  have hΛ : 1 ≤ Λ := by change 1+c ≤ Λ at hlo; linarith
  have hΛhi : Λ ≤ 1+2*c := hhi
  have hD : (D : ℝ) = (X : ℝ)^Λ := hd
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hdX : (X : ℝ) ≤ D := by
    rw [hD]
    simpa using Real.rpow_le_rpow_of_exponent_le hx.le hΛ
  have hMB : Λ*B ≤ (1+2*c)*B := mul_le_mul_of_nonneg_right hΛhi hB.le
  apply certified_from_clipped_redraw X hX t (D : ℝ) Λ B δ ρ ht ht1 hD hΛ hρ.le
    N M K A Cπ hN hK
    (Nat.ceil_mono (div_le_div_of_nonneg_right hMB ht.le))
    hMR ε b e (δ/4) hε hb hb1 he.le hELarge (hMassX D hdX) hG.1 hG.2
    (hξ.trans (show c ≤ Λ-1 by change 1+c ≤ Λ at hlo; linarith))
    (Nat.le_ceil _) _ _ _ _ ν hν
  · exact (add_le_add hMB hξ).trans (Nat.le_ceil _)
  · have hh := sub_le_sub_right hΛhi 1
    have hh' := mul_le_mul_of_nonneg_right hh hB.le
    nlinarith only [hh',hξ,hcδ]
  · linarith only [hBbase,hξ,hc8]
  · linarith only [hδ1,hξ,hc8]

theorem R37_main_of_R36_finite_packet (τ B₀ δ α : ℝ)
    (hτ : 0 < τ) (hδ : 0 < δ) (hδ1 : δ < 1/20) (hα : 0 < α)
    (hgap : τ+δ/4 ≤ 1/2) (h : R36FiniteReciprocalPacketAssertion τ B₀ δ α) :
    R37MainClaim :=
  R37_main_of_analytic_packet_laws τ (δ/4) hτ (by positivity) hgap
    (R37_analytic_laws_of_R36_finite_packet τ B₀ δ α hτ (by linarith) hδ hδ1 hα h)

theorem R37_not_zero_defect_of_R36_finite_packet (τ B₀ δ α : ℝ)
    (hτ : 0 < τ) (hδ : 0 < δ) (hδ1 : δ < 1/20) (hα : 0 < α)
    (hgap : τ+δ/4 ≤ 1/2) (h : R36FiniteReciprocalPacketAssertion τ B₀ δ α) :
    ¬ ZeroDefect ∧ ¬ ZeroDefectShort :=
  R37_not_zero_defect_of_analytic_packet_laws τ (δ/4) hτ (by positivity) hgap
    (R37_analytic_laws_of_R36_finite_packet τ B₀ δ α hτ (by linarith) hδ hδ1 hα h)

theorem margin_mono_cutoff_and_threshold {τ τ' B B' δ α : ℝ}
    (hτ : τ' ≤ τ) (hB : B ≤ B') (h : UniformDeletedReciprocalMarginNat τ B δ α) :
    UniformDeletedReciprocalMarginNat τ' B' δ α := by
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with D hD hd E hE a hA
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hDel : E ⊆ Nat.primesLE ⌊(D : ℝ)^τ⌋₊ := by
    intro p hp
    obtain ⟨hSize,hPrime⟩ := Nat.mem_primesLE.mp (hE hp)
    exact Nat.mem_primesLE.mpr ⟨hSize.trans (Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le hd' hτ)),hPrime⟩
  apply hD E hDel a
  intro T hT
  have hTT : packetSize (logSize (D : ℝ)) T < B ∧
      1+δ < (T.card : ℝ)-packetSize (logSize (D : ℝ)) T := (mem_filter.mp hT).2
  exact hA T (mem_filter.mpr ⟨mem_univ _,hTT.1.trans_le hB,hTT.2⟩)

/-- The only analytic assumption below is the R36 signed dual margin
on genuine primes, in its reciprocal, small-prime-deletions-only case. -/
theorem R37_from_R36_signed_margin (τ B₀ δ α : ℝ)
    (hτ : 0 < τ) (hδ : 0 < δ) (hδ1 : δ < 1/20) (hα : 0 < α) (hα1 : α < 1)
    (h : UniformDeletedReciprocalMarginNat τ B₀ δ α) :
    R37MainClaim ∧ (¬ ZeroDefect ∧ ¬ ZeroDefectShort) := by
  let t := min τ (1/4)
  have ht : 0 < t := lt_min hτ (by norm_num)
  have htτ : t ≤ τ := min_le_left _ _
  have ht4 : t ≤ 1/4 := min_le_right _ _
  have hgap : t+δ/4 ≤ 1/2 := by linarith
  have hl : R36FiniteReciprocalPacketAssertion t B₀ δ α := fun B hB =>
    (margin_mono_cutoff_and_threshold htτ hB h).to_law hα hα1
  exact ⟨R37_main_of_R36_finite_packet t B₀ δ α ht hδ hδ1 hα hgap hl,
    R37_not_zero_defect_of_R36_finite_packet t B₀ δ α ht hδ hδ1 hα hgap hl⟩

end GreavesResampling
#print axioms GreavesResampling.R37_analytic_laws_of_R36_finite_packet
#print axioms GreavesResampling.R37_main_of_R36_finite_packet
#print axioms GreavesResampling.R37_not_zero_defect_of_R36_finite_packet
#print axioms GreavesResampling.R37_from_R36_signed_margin
