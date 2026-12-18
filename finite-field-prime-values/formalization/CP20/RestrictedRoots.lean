import CP20.DiscLifting

/-!
# Exact root count for the entire restricted series
-/
noncomputable section
open scoped Classical
open Filter Topology
namespace CP20.Disc
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K 2]
variable {a : ℕ → K} {c : K} {d : ℕ} {η : ℝ}

theorem restricted_roots [CompleteSpace K] [IsAlgClosed K] (h : Restricted a c d η) :
    ∃ S : Finset K, RootsData S a c d η ∧ ∀ z, z ∈ S ↔ DiscZero a c z := by
  have hp := norm_pos_iff.mpr h.nonzero
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h.vanish (‖c‖/2*‖c‖)
    (mul_pos (half_pos hp) hp)
  let M := max N (d+1)
  let V := fun x : K => ∑ k ∈ Finset.range M, a k*x^(4*k)
  have he (x : K) (hx : ‖x‖ ≤ 1) : ‖series a x - V x‖ ≤ ‖c‖/2*‖c‖ := by
    refine series_close h hx (mul_nonneg (half_pos hp).le hp.le) (fun k hk => ?_)
    simpa only [dist_zero_right] using (hN k ((le_max_left _ _).trans hk)).le
  obtain ⟨T,ht,hv⟩ := truncation_roots h (show d < M from Nat.succ_le_iff.mp (le_max_right _ _))
  obtain ⟨S,hs,hs'⟩ := lift_finite (U:=series a) (V:=V) (fun _ _ => series_lipschitz h)
    (fun _ _ => poly_lipschitz h M) h.nonzero h.cle he T hv
  have hh (z : K) : z ∈ S ↔ DiscZero a c z := by
    rw [hs',DiscZero]
    refine and_congr_right (fun hz => ?_)
    have hu := series_sum h hz
    exact ⟨fun he' => he' ▸ hu,fun h' => hu.unique h'⟩
  refine ⟨S,⟨hs.trans ht,h.degree,h.even,h.unit,h.integral,h.tail,h.nonneg,h.small,
    h.nonzero,h.cle,fun z hz => ((hh z).mp hz).1,fun z hz => ((hh z).mp hz).2⟩,hh⟩

end CP20.Disc
