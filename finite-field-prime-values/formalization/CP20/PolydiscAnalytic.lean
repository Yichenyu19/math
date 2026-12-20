import CP20.PolydiscSeries

/-!
# The closed polydisc, Gauss norm, and uniqueness of the multivariate expansion
-/
noncomputable section
open Finset Filter Topology IsUltrametricDist
namespace CP20.Tate
variable {K σ : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharP K 2]
variable {f : (σ → integers K) → K} {F G : MvPowerSeries σ K} {b : ℝ}

theorem Represents.gauss (hf : Represents F f) (h : ∀ x, ‖f x‖ ≤ b) (m : σ →₀ ℕ) :
    ‖F m‖ ≤ b := by
  by_contra! hn
  obtain ⟨ε,hε,hε'⟩ := exists_between hn
  have h0 := (norm_nonneg _).trans (h (fun _ => 0))
  exact hε'.not_ge (hf.tracks.bound (fun x => (h x).trans hε.le) (h0.trans_lt hε) m)

theorem Represents.unique (h : Represents F f) (h' : Represents G f) : F = G := by
  funext m
  by_contra hn
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨P,hp₁,hp₂⟩ := h.tracks _ (half_pos hp)
  obtain ⟨Q,hq₁,hq₂⟩ := h'.tracks _ (half_pos hp)
  exact (half_lt_self hp).not_ge (((hp₂ m).trans
    (polydisc_near hp₁ hq₁ m)).trans (hq₂ m).symm)

variable [CompleteSpace K]

theorem PolyApprox.analytic (h : PolyApprox id f) : IntegralAnalytic f := by
  obtain ⟨a,ha⟩ := h.tracks
  exact ⟨a,ha.bound h.bound zero_lt_one,(restricted_iff _).mpr ha.vanish,ha.sum⟩

theorem analytic_iff : IntegralAnalytic f ↔ PolyApprox id f := by
  constructor
  · rintro ⟨F,hF⟩
    exact hF.polynomials
  exact PolyApprox.analytic

omit [CompleteSpace K] in
theorem IntegralAnalytic.unique (h : IntegralAnalytic f) : ∃! F, Represents F f := by
  obtain ⟨F,hF⟩ := h
  exact ⟨F,hF,fun _ hG => hG.unique hF⟩

end CP20.Tate
