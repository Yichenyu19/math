import GreavesMertensFirst

/-!
# Sharp enough coarse reciprocal-prime bands without a PNT

The Mertens first estimate, not a separate prime supply assumption,
controls every real endpoint band.
-/

open Finset Real Filter
open scoped BigOperators Nat.Prime Topology

namespace GreavesMertens

/-- The primes in (x,y]. -/
noncomputable def primeBand (x y : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊

/-- Reciprocal prime mass in (x,y]. -/
noncomputable def bandMass (x y : ℝ) : ℝ :=
  ∑ p ∈ primeBand x y, 1 / (p : ℝ)

theorem mem_primeBand {p : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p ∈ primeBand x y ↔ x < p ∧ (p : ℝ) ≤ y ∧ p.Prime := by
  unfold primeBand
  rw [Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,Nat.le_floor_iff hx,Nat.le_floor_iff hy]
  rw [← not_le]
  tauto

/-- Exact finite difference for the log-weighted sum. -/
theorem logPrimeSum_sub_eq_band {x y : ℝ} (hxy : x ≤ y) :
    logPrimeSum y - logPrimeSum x = ∑ p ∈ primeBand x y, log (p : ℝ) / (p : ℝ) := by
  have hs : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊y⌋₊ := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h₁.trans (Nat.floor_le_floor hxy),h₂⟩
  have h := Finset.sum_sdiff (f := fun p : ℕ => log (p : ℝ) / (p : ℝ)) hs
  unfold logPrimeSum primeBand
  linarith only [h]

/-- Explicit short-band and positive-width lower estimates, uniform in
all real endpoints y≥x≥2. -/
theorem reciprocal_band_bounds {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (log y - log x - 2*mertensConstant) / log y ≤ bandMass x y ∧
      bandMass x y ≤ (log y - log x + 2*mertensConstant) / log x := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hxlog : 0 < log x := log_pos (h2.trans_le hx)
  have hylog : 0 < log y := log_pos ((h2.trans_le hx).trans_le hxy)
  have hleft : log x * bandMass x y ≤ logPrimeSum y-logPrimeSum x := by
    unfold bandMass
    rw [logPrimeSum_sub_eq_band hxy,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hh := (mem_primeBand hx0 hy0).mp hp
    have hlt : log x ≤ log (p : ℝ) := log_le_log (by linarith) hh.1.le
    calc
      _ = log x / (p : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hlt (Nat.cast_nonneg p)
  have hright : logPrimeSum y-logPrimeSum x ≤ log y * bandMass x y := by
    unfold bandMass
    rw [logPrimeSum_sub_eq_band hxy,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hh := (mem_primeBand hx0 hy0).mp hp
    have hlt : log (p : ℝ) ≤ log y := log_le_log (Nat.cast_pos.mpr hh.2.2.pos) hh.2.1
    calc
      _ ≤ log y / (p : ℝ) := div_le_div_of_nonneg_right hlt (Nat.cast_nonneg p)
      _ = _ := by ring
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp (mertens_first hx)
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp (mertens_first (hx.trans hxy))
  constructor
  · apply (div_le_iff₀ hylog).mpr
    linarith only [hright,hx₂,hy₁,mul_comm (log y) (bandMass x y)]
  · apply (le_div_iff₀ hxlog).mpr
    linarith only [hleft,hx₁,hy₂,mul_comm (log x) (bandMass x y)]

/-- The exact logarithmic width bound needed for rough products:
after clamping at X^t, a band of width ≤ ε log X costs at most
ε/t+O_t(1/log X). -/
theorem reciprocal_band_from_log_width
    {X x y t ε : ℝ} (hX : 1 < X) (ht : 0 < t) (hε : 0 ≤ ε)
    (hx₂ : 2 ≤ x) (hx : X^t ≤ x) (hxy : x ≤ y) (hw : log y - log x ≤ ε*log X) :
    bandMass x y ≤ ε/t + 2*mertensConstant/(t*log X) := by
  have hxpos : 0 < x := by linarith
  have hXlog : 0 < log X := log_pos hX
  have hxlog : 0 < log x := log_pos (by linarith)
  have hL : t*log X ≤ log x := by
    exact (log_rpow (zero_lt_one.trans hX) t).symm.trans_le
      (log_le_log (rpow_pos_of_pos (zero_lt_one.trans hX) _) hx)
  have hC : 0 ≤ mertensConstant := by unfold mertensConstant; positivity
  calc
    _ ≤ (log y - log x + 2*mertensConstant) / log x := (reciprocal_band_bounds hx₂ hxy).2
    _ ≤ (ε*log X + 2*mertensConstant) / log x :=
      div_le_div_of_nonneg_right (add_le_add hw le_rfl) hxlog.le
    _ ≤ (ε*log X + 2*mertensConstant) / (t*log X) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos ht hXlog) hL
    _ = _ := by field_simp [ht.ne',hXlog.ne']

/-- Fixed positive-width log-bins carry positive uniformly bounded
reciprocal mass, with the upper bound linear in the log-width. -/
theorem reciprocal_power_band {X α β : ℝ} (hX : 1 < X) (hα : 0 < α)
    (hαβ : α < β) (h₂ : 2 ≤ X^α) :
    (β-α)/β - 2*mertensConstant/(β*log X) ≤ bandMass (X^α) (X^β) ∧
      bandMass (X^α) (X^β) ≤ (β-α)/α + 2*mertensConstant/(α*log X) := by
  have hX₀ : 0 < X := zero_lt_one.trans hX
  have hlog : 0 < log X := log_pos hX
  have hβ : 0 < β := hα.trans hαβ
  have h := reciprocal_band_bounds h₂ (rpow_lt_rpow_of_exponent_lt hX hαβ).le
  rw [log_rpow hX₀,log_rpow hX₀] at h
  have h₁ : (β * log X - α * log X - 2 * mertensConstant) / (β * log X) =
      (β - α) / β - 2 * mertensConstant / (β * log X) := by
    field_simp [hβ.ne', hlog.ne']
  have h₂' : (β * log X - α * log X + 2 * mertensConstant) / (α * log X) =
      (β - α) / α + 2 * mertensConstant / (α * log X) := by
    field_simp [hα.ne', hlog.ne']
  rwa [h₁,h₂'] at h

theorem reciprocal_power_band_eventually {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∀ᶠ X : ℝ in atTop, (β-α)/(2*β) ≤ bandMass (X^α) (X^β) ∧
      bandMass (X^α) (X^β) ≤ 2*(β-α)/α := by
  have hβ : 0 < β := hα.trans hαβ
  have hgap : 0 < β-α := sub_pos.mpr hαβ
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop hα).eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (4*mertensConstant/(β-α))]
    with X hX h₂ hlarge
  have hlog : 0 < log X := log_pos hX
  have hmul := (div_le_iff₀ hgap).mp hlarge
  have he₁ : 2*mertensConstant/(β*log X) ≤ (β-α)/(2*β) := by
    apply (div_le_iff₀ (mul_pos hβ hlog)).mpr
    have he : (β-α)/(2*β) * (β*log X) = (β-α)*log X/2 := by field_simp
    rw [he]
    nlinarith only [hmul]
  have he₂ : 2*mertensConstant/(α*log X) ≤ (β-α)/α := by
    apply (div_le_iff₀ (mul_pos hα hlog)).mpr
    have he : (β-α)/α * (α*log X) = (β-α)*log X := by field_simp
    rw [he]
    nlinarith only [hmul, mul_pos hlog hgap]
  obtain ⟨hl,hu⟩ := reciprocal_power_band hX hα hαβ h₂
  constructor
  · have hhalf : (β-α)/(2*β) + (β-α)/(2*β) = (β-α)/β := by field_simp; ring
    linarith only [hl,he₁,hhalf]
  · rw [mul_div_assoc]
    linarith only [hu,he₂]

#print axioms logPrimeSum_sub_eq_band
#print axioms reciprocal_band_bounds
#print axioms reciprocal_band_from_log_width
#print axioms reciprocal_power_band
#print axioms reciprocal_power_band_eventually

end GreavesMertens

