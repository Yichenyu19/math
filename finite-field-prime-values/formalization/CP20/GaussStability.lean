import CP20.GaussDivision

/-!
# Stability of closed-disc preparation and its linearized equation
-/
noncomputable section
open IsUltrametricDist PowerSeries Finset
namespace CP20.Tate
variable {K : Type} [NormedField K] {W U L R W₁ U₁ : PowerSeries K}
variable {d : ℕ} {b η : ℝ}

def Low (A : PowerSeries K) (d : ℕ) : Prop := ∀ n, d ≤ n → coeff n A = 0

theorem Distinguished.diff (h : Distinguished W d) (h₁ : Distinguished W₁ d) :
    Low (W-W₁) d := by
  intro n hn
  rw [map_sub]
  rcases eq_or_lt_of_le hn with he|he
  · rw [← he,h.top,h₁.top,sub_self]
  rw [h.high _ he,h₁.high _ he,sub_zero]

theorem Low.maximum (h : Low L d) : ∃ n : ℕ, Cap L ‖coeff n L‖ := by
  obtain ⟨n,_,hn⟩ := (range (d+1)).exists_max_image (fun i => ‖coeff i L‖)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  refine ⟨n,fun j => ?_⟩
  by_cases hj : j < d+1
  · exact hn j (Finset.mem_range.mpr hj)
  rw [h _ (by omega),norm_zero]
  exact norm_nonneg _

variable [IsUltrametricDist K]

theorem linear_split (hw : Distinguished W d) (hl : Low L d) (hr : Fades R)
    {a : K} (ha : ‖a‖ = 1) (hb : 0 ≤ b) (hc : Cap (L*C a+W*R) b) :
    Cap L b ∧ Cap R b := by
  have hR : Cap R b := by
    apply hw.divide_all hr hb
    intro n hn
    have hh := hc n
    rwa [map_add,coeff_mul_C,hl n hn,zero_mul,zero_add] at hh
  have hL := hc.sub (hw.bounded.mul hR)
  rw [add_sub_cancel_right,one_mul,max_self] at hL
  refine ⟨fun i => ?_,hR⟩
  have hh := hL i
  rwa [coeff_mul_C,norm_mul,ha,mul_one] at hh

theorem linear_stability (h : Prepared W₁ U d η) (hw : Distinguished W d)
    (hl : Low L d) (hr : Fades R) (hb : 0 ≤ b) (hc : Cap (L*U+W*R) b) :
    Cap L b ∧ Cap R b := by
  obtain ⟨n,hn⟩ := hl.maximum
  have ht := hc.sub (hn.mul h.constant)
  rw [show L*U+W*R-L*(U-C (constantCoeff U)) = L*C (constantCoeff U)+W*R by ring] at ht
  have hp := linear_split hw hl hr h.unit (hb.trans (le_max_left _ _)) ht
  have h1 : ‖coeff n L‖ ≤ b := by
    by_contra! hh
    exact (hp.1 n).not_gt (max_lt hh (mul_lt_of_lt_one_right (hb.trans_lt hh) h.small))
  have hh : ‖coeff n L‖*η ≤ b :=
    (mul_le_of_le_one_right (norm_nonneg _) h.small.le).trans h1
  rw [max_eq_left hh] at hp
  exact hp

theorem Prepared.stable (h : Prepared W U d η) (h₁ : Prepared W₁ U₁ d η)
    (hc : Cap (W₁*U₁-W*U) b) : Cap (W₁-W) b ∧ Cap (U₁-U) b := by
  apply linear_stability h h₁.monic (h₁.monic.diff h.monic) (h₁.vanish.sub h.vanish) hc.nonneg
  rwa [show (W₁-W)*U+W₁*(U₁-U) = W₁*U₁-W*U by ring]

omit [IsUltrametricDist K] in
theorem cap_eq (h : Cap (W-U) 0) : W = U := by
  ext i
  have hh := h i
  rw [map_sub] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

theorem Prepared.unique (h : Prepared W U d η) (h₁ : Prepared W₁ U₁ d η)
    (hc : W₁*U₁ = W*U) : W₁ = W ∧ U₁ = U := by
  have hh := h.stable h₁ (b:=0) (by rw [hc,sub_self];exact Cap.zero le_rfl)
  exact ⟨cap_eq hh.1,cap_eq hh.2⟩

theorem Prepared.variation (h : Prepared W U d η) (h₁ : Prepared W₁ U₁ d η)
    (hc : Cap (W₁*U₁-W*U) b) :
    Cap (W₁*U₁-W*U-((W₁-W)*U+W*(U₁-U))) (b^2) := by
  obtain ⟨h1,h2⟩ := h.stable h₁ hc
  rw [show W₁*U₁-W*U-((W₁-W)*U+W*(U₁-U)) = (W₁-W)*(U₁-U) by ring,sq]
  exact h1.mul h2

end CP20.Tate
