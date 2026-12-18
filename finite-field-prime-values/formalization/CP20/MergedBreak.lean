import CP20.BreakRadii

/-!
# The closed merged-disc threshold, including equality
-/
noncomputable section
namespace CP20.Wild

theorem merged_break {g d w : ℝ} (hg : 0 < g) (hd : 0 ≤ d) (hw : g^2 = w) :
    (d/g)^3 < g ↔ d < w ^ (2/3:ℝ) := by
  have hw' : 0 < w := hw ▸ pow_pos hg 2
  have he : (w ^ (2/3:ℝ))^3 = w^2 := by
    rw [← Real.rpow_mul_natCast hw'.le]
    norm_num
  rw [div_pow,div_lt_iff₀ (pow_pos hg _),← pow_lt_pow_iff_left₀ hd
    (Real.rpow_pos_of_pos hw' (2/3:ℝ)).le (by decide : 3 ≠ 0),he,← hw]
  ring_nf

theorem merged_at_break {g d : ℝ} (hg : 0 < g) (hg' : g < 1) (hd : 0 ≤ d)
    (he : (d/g)^3 = g) : d/g < 1 := by
  rw [← pow_lt_pow_iff_left₀ (div_nonneg hd hg.le) zero_le_one (by decide : 3 ≠ 0),he,one_pow]
  exact hg'

end CP20.Wild
