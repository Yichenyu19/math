import CP20.OddTop

/-!
# Uniqueness on the full unit disc, and the *function* obstruction

Equality is tested pointwise, without prescribing equality of coefficients.
-/
noncomputable section
open Filter Topology IsUltrametricDist
namespace CP20.Wild
variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {f a : ℕ → K} {w : K} {n : ℕ}

theorem vanish_unique (hw : 0 < ‖w‖) (hw' : ‖w‖ < 1)
    (h : ∀ x : K, ‖x‖ ≤ 1 → HasSum (fun j => f j*x^j) 0) : f = 0 := by
  classical
  have ht : Tendsto f atTop (𝓝 0) := by
    simpa using (h 1 (norm_one.le)).summable.tendsto_atTop_zero
  obtain ⟨M,hM⟩ := ht.norm.bddAbove_range
  have hb (j : ℕ) : ‖f j‖ ≤ M := hM (Set.mem_range_self _)
  by_contra he
  obtain ⟨k,hk⟩ := Function.ne_iff.mp he
  have hex : ∃ n : ℕ, f n ≠ 0 := ⟨k,hk⟩
  let n := Nat.find hex
  have hn : 0 < ‖f n‖ := norm_pos_iff.mpr (Nat.find_spec hex)
  have hp := hn.trans_le (hb n)
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (div_pos hn hp) hw'
  let z := w^r
  have hz : 0 < ‖z‖ := by rw [show z = w^r from rfl,norm_pow];exact pow_pos hw _
  have hz' : ‖z‖ ≤ 1 := by
    rw [show z = w^r from rfl,norm_pow];exact pow_le_one₀ hw.le hw'.le
  have hz'' : M*‖z‖ < ‖f n‖ := by
    rw [show z = w^r from rfl,norm_pow,mul_comm]
    exact (lt_div_iff₀ hp).mp hr
  have hsmall (j : ℕ) (hj : j ≠ n) : ‖f j*z^j‖ ≤ M*‖z‖^(n+1) := by
    rcases lt_or_gt_of_ne hj with hj|hj
    · have hf : f j = 0 := not_ne_iff.mp (Nat.find_min hex hj)
      rw [hf,zero_mul,norm_zero]
      exact mul_nonneg hp.le (pow_nonneg hz.le _)
    rw [norm_mul,norm_pow]
    exact mul_le_mul (hb _) (pow_le_pow_of_le_one hz.le hz' hj)
      (pow_nonneg hz.le _) hp.le
  have hh := Disc.norm_hasSum_off (h z hz') (mul_nonneg hp.le (pow_nonneg hz.le _)) n hsmall
  rw [zero_sub,norm_neg,norm_mul,norm_pow,pow_succ',← mul_assoc] at hh
  exact hz''.not_ge ((mul_le_mul_iff_left₀ (pow_pos hz _)).mp hh)

variable [CharP K 2]

theorem artin_function_obstruction (hw : 0 < ‖w‖) (hw' : ‖w‖ < 1) (ht : OddTop a n) :
    ¬∃ f : ℕ → K, ∀ x : K, ‖x‖ ≤ 1 → ∃ y : K,
      HasSum (fun j => f j*x^j) y ∧ HasSum (fun j => a j*x^j) (y^2+y) := by
  rintro ⟨f,hf⟩
  obtain ⟨u,hu,_⟩ := hf 1 norm_one.le
  have hd : Tendsto f atTop (𝓝 0) := by simpa using hu.summable.tendsto_atTop_zero
  apply odd_obstruction ht hd
  apply sub_eq_zero.mp
  apply vanish_unique hw hw'
  intro x hx
  obtain ⟨y,hy,ha⟩ := hf x hx
  simpa only [Pi.sub_apply,sub_mul,sub_self] using (artin_sum hy).sub ha

end CP20.Wild
