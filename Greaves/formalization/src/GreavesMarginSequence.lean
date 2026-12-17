import GreavesMarginNormalize

/-! A failure of the exact R36 margin produces one simultaneous sequence
with the true primes, boundary scales, and normalized sign data. -/
noncomputable section
namespace GreavesMertens
open Finset Filter GreavesPacketLaw
open scoped BigOperators Topology
set_option maxHeartbeats 2000000

def R36ReciprocalMarginClaim : Prop :=
  ∃ h B δ α : ℝ, 0 < h ∧ 0 < δ ∧ δ < 1/20 ∧ 0 < α ∧ α < 1 ∧
    UniformDeletedReciprocalMarginNat h B δ α

def defectCutoff (j : ℕ) : ℝ := (j : ℝ)+20

def defectVanishing (j : ℕ) : ℝ := 1/((j : ℝ)+100)

theorem defectVanishing_bounds (j : ℕ) : 0 < defectVanishing j ∧ defectVanishing j < 1/20 := by
  have h : 0 ≤ (j : ℝ) := by positivity
  unfold defectVanishing
  exact ⟨by positivity,(div_lt_iff₀ (by positivity : 0 < (j:ℝ)+100)).mpr (by linarith)⟩

theorem tendsto_defectCutoff : Tendsto defectCutoff atTop atTop :=
  (tendsto_atTop_mono (fun j => by unfold defectCutoff; linarith)
    (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem tendsto_defectVanishing : Tendsto defectVanishing atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (j : ℝ)+100) atTop atTop :=
    tendsto_atTop_mono (fun j => by linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
  exact h.inv_tendsto_atTop.congr (fun j => by simp [one_div,defectVanishing])

theorem choose_failed_margin_at_least (h B δ α : ℝ)
    (hFail : ¬ UniformDeletedReciprocalMarginNat h B δ α) (M : ℕ) :
    ∃ (D : ℕ) (S : Finset ℕ), M ≤ D ∧ S ⊆ Nat.primesLE ⌊(D : ℝ)^h⌋₊ ∧
      ¬ SignedPacketMargin (logSize (D : ℝ) : ↥(Nat.primesLE D \ S) → ℝ) recipAtom B δ α := by
  unfold UniformDeletedReciprocalMarginNat at hFail
  obtain ⟨D,hD,hBad⟩ := frequently_atTop.mp (not_eventually.mp hFail) M
  push Not at hBad
  obtain ⟨S,hS,hmargin⟩ := hBad
  exact ⟨D,S,hD,hS,hmargin⟩

/-- Exact general finite R36 strict margin, with both deletion budgets
and the full interval of perturbed prime probabilities. -/
def UniformGeneralMarginNat (h B δ α : ℝ) : Prop :=
  ∀ᶠ D : ℕ in atTop, ∀ (S E : Finset ℕ),
    S ⊆ Nat.primesLE ⌊(D : ℝ)^h⌋₊ → E ⊆ Nat.primesLE D →
    (∏ p ∈ E, (p : ℝ)) ≤ (D : ℝ)^(4:ℝ) →
    ∀ θ : ℕ → ℝ,
      (∀ p ∈ Nat.primesLE D \ (S ∪ E), 1/((p : ℝ)+1) ≤ θ p ∧ θ p ≤ 1/(p : ℝ)) →
      SignedPacketMargin (logSize (D : ℝ) : ↥(Nat.primesLE D \ (S ∪ E)) → ℝ)
        (fun p : ↥(Nat.primesLE D \ (S ∪ E)) => θ p.val) B δ α

def R36GeneralMarginClaim : Prop :=
  ∃ h B δ α : ℝ, 0 < h ∧ 0 < δ ∧ δ < 1/20 ∧ 0 < α ∧ α < 1 ∧
    UniformGeneralMarginNat h B δ α

theorem choose_failed_general_margin_at_least (h B δ α : ℝ)
    (hFail : ¬ UniformGeneralMarginNat h B δ α) (M : ℕ) :
    ∃ (D : ℕ) (S E : Finset ℕ) (θ : ℕ → ℝ), M ≤ D ∧ S ⊆ Nat.primesLE ⌊(D : ℝ)^h⌋₊ ∧
      E ⊆ Nat.primesLE D ∧ (∏ p ∈ E, (p : ℝ)) ≤ (D : ℝ)^(4:ℝ) ∧
      (∀ p ∈ Nat.primesLE D \ (S ∪ E), 1/((p : ℝ)+1) ≤ θ p ∧ θ p ≤ 1/(p : ℝ)) ∧
      ¬ SignedPacketMargin (logSize (D : ℝ) : ↥(Nat.primesLE D \ (S ∪ E)) → ℝ)
        (fun p : ↥(Nat.primesLE D \ (S ∪ E)) => θ p.val) B δ α := by
  unfold UniformGeneralMarginNat at hFail
  obtain ⟨D,hD,hBad⟩ := frequently_atTop.mp (not_eventually.mp hFail) M
  push Not at hBad
  obtain ⟨S,E,hS,hE,hProd,θ,hProb,hmargin⟩ := hBad
  exact ⟨D,S,E,θ,hD,hS,hE,hProd,hProb,hmargin⟩

structure ActualR36DefectSequence where
  D : ℕ → ℕ
  deleted : ℕ → Finset ℕ
  exceptions : ℕ → Finset ℕ
  probabilities : ℕ → ℕ → ℝ
  coefficients : ℕ → Finset ℕ → ℝ
  D_large : ∀ j, 2 ≤ D j
  D_tendsto : Tendsto (fun j => (D j : ℝ)) atTop atTop
  cutoff_log : ∀ j, defectCutoff j ≤ Real.log (D j : ℝ)
  normalized : ∀ j, NormalizedGeneralDefect (D j) (defectVanishing j) (defectCutoff j)
    (defectVanishing j) (defectVanishing j) (deleted j) (exceptions j) (probabilities j) (coefficients j)

theorem assemble_actual_defect_sequence
    (hS : ∀ j : ℕ, ∃ (D : ℕ) (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ),
      max (j+2) ⌈Real.exp (defectCutoff j)⌉₊ ≤ D ∧
      NormalizedGeneralDefect D (defectVanishing j) (defectCutoff j)
        (defectVanishing j) (defectVanishing j) S E θ c) :
    Nonempty ActualR36DefectSequence := by
  choose D S E θ c hD hnorm using hS
  have hBig (j : ℕ) : j+2 ≤ D j := (le_max_left _ _).trans (hD j)
  refine ⟨⟨D,S,E,θ,c,fun j => (by have := hBig j; omega),?_,?_,hnorm⟩⟩
  · apply tendsto_atTop_mono (fun j => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    exact_mod_cast (show j ≤ D j by have := hBig j; omega)
  · intro j
    have hA : Real.exp (defectCutoff j) ≤ (D j : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right (j+2) ⌈Real.exp (defectCutoff j)⌉₊).trans (hD j))
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hA

theorem actual_defect_sequence_of_not_R36_general_margin (hFail : ¬ R36GeneralMarginClaim) :
    Nonempty ActualR36DefectSequence := by
  apply assemble_actual_defect_sequence
  intro j
  obtain ⟨hp,hl⟩ := defectVanishing_bounds j
  have h : ¬ UniformGeneralMarginNat (defectVanishing j) (defectCutoff j)
      (defectVanishing j) (defectVanishing j) := fun hh =>
    hFail ⟨_,_,_,_,hp,hp,hl,hp,hl.trans (by norm_num),hh⟩
  obtain ⟨D,S,E,θ,hD,hS,hE,hProd,hProb,hBad⟩ := choose_failed_general_margin_at_least _ _ _ _ h
    (max (j+2) ⌈Real.exp (defectCutoff j)⌉₊)
  have hD' : 1 < D := by have := (le_max_left (j+2) ⌈Real.exp (defectCutoff j)⌉₊).trans hD; omega
  obtain ⟨c,hc⟩ := normalize_failed_general_margin hD' _ _ _ _ hp.le S E hS hE hProd θ hProb hBad
  exact ⟨D,S,E,θ,c,hD,hc⟩

theorem actual_defect_sequence_of_not_R36_margin (hFail : ¬ R36ReciprocalMarginClaim) :
    Nonempty ActualR36DefectSequence := by
  apply assemble_actual_defect_sequence
  intro j
  obtain ⟨hp,hl⟩ := defectVanishing_bounds j
  have h : ¬ UniformDeletedReciprocalMarginNat (defectVanishing j) (defectCutoff j)
      (defectVanishing j) (defectVanishing j) := fun hh =>
    hFail ⟨_,_,_,_,hp,hp,hl,hp,hl.trans (by norm_num),hh⟩
  obtain ⟨D,S,hD,hS,hBad⟩ := choose_failed_margin_at_least _ _ _ _ h
    (max (j+2) ⌈Real.exp (defectCutoff j)⌉₊)
  have hD' : 1 < D := by have := (le_max_left (j+2) ⌈Real.exp (defectCutoff j)⌉₊).trans hD; omega
  obtain ⟨c,hc⟩ := normalize_failed_reciprocal_margin hD' _ _ _ _ hp.le S hS hBad
  exact ⟨D,S,∅,reciprocalNat,c,hD,hc⟩

theorem ActualR36DefectSequence.singleton_nontrivial (s : ActualR36DefectSequence) :
    ∀ ε > 0, ∀ᶠ j in atTop,
      1/2-ε ≤ emptySingletonPositiveMass (smallPrimes (s.D j) (s.deleted j) (s.exceptions j))
        (odds (s.probabilities j)) (s.coefficients j) :=
  greaves_prelimit_positive_nontrivial (fun j => (s.D j : ℝ)) defectVanishing defectCutoff
    defectVanishing defectVanishing s.deleted s.exceptions s.probabilities s.coefficients
    s.D_tendsto tendsto_defectVanishing tendsto_defectCutoff tendsto_defectVanishing
      (Eventually.of_forall fun j => (defectVanishing_bounds j).1) tendsto_defectVanishing
      (Eventually.of_forall fun j => (s.normalized j).1)
      (Eventually.of_forall fun j => (s.normalized j).2.1)
      (Eventually.of_forall fun j => (s.normalized j).2.2)


/-- The R36 finite packet proposition, with its arbitrary larger B
clause and pointwise mass on every allowed T. -/
def R36GeneralFiniteLawClaim : Prop :=
  ∃ h B δ α : ℝ, 0 < h ∧ 0 < δ ∧ δ < 1/20 ∧ 0 < α ∧ α < 1 ∧
    ∀ B' : ℝ, B ≤ B' →
      ∀ᶠ D : ℕ in atTop, ∀ S E : Finset ℕ,
        S ⊆ Nat.primesLE ⌊(D : ℝ)^h⌋₊ → E ⊆ Nat.primesLE D →
        (∏ p ∈ E,(p : ℝ)) ≤ (D : ℝ)^(4:ℝ) →
        ∀ θ : ℕ → ℝ,
          (∀ p ∈ Nat.primesLE D \ (S ∪ E), 1/((p : ℝ)+1) ≤ θ p ∧ θ p ≤ 1/(p : ℝ)) →
          ∃ q, PacketLaw (logSize (D : ℝ) : ↥(Nat.primesLE D \ (S ∪ E)) → ℝ)
            (fun p : ↥(Nat.primesLE D \ (S ∪ E)) => θ p.val) B' δ α q

theorem R36GeneralMarginClaim.to_finite_law (h : R36GeneralMarginClaim) : R36GeneralFiniteLawClaim := by
  obtain ⟨τ,B,δ,α,hτ,hδ,hδ1,hα,hα1,h⟩ := h
  refine ⟨τ,B,δ,α,hτ,hδ,hδ1,hα,hα1,fun B' hB => ?_⟩
  filter_upwards [h] with D hD S E hS hE hProd θ hProb
  let Q := Nat.primesLE D \ (S ∪ E)
  have hP (p : ↥Q) : p.val.Prime := Nat.prime_of_mem_primesLE (mem_sdiff.mp p.property).1
  have hθ0 (p : ↥Q) : 0 ≤ θ p.val := (by positivity : 0 ≤ 1/((p.val : ℝ)+1)).trans (hProb p.val p.property).1
  have hθ1 (p : ↥Q) : θ p.val ≤ 1 := (hProb p.val p.property).2.trans (reciprocalNat_lt_one (hP p)).le
  exact packetLaw_of_signed_margin (logSize (D : ℝ)) (fun p : ↥Q => θ p.val) B' δ α hθ0 hθ1 hα.le hα1
    ((hD S E hS hE hProd θ hProb).mono_size hB)

end GreavesMertens
#print axioms GreavesMertens.choose_failed_general_margin_at_least
#print axioms GreavesMertens.actual_defect_sequence_of_not_R36_general_margin
#print axioms GreavesMertens.actual_defect_sequence_of_not_R36_margin
#print axioms GreavesMertens.ActualR36DefectSequence.singleton_nontrivial
#print axioms GreavesMertens.R36GeneralMarginClaim.to_finite_law
