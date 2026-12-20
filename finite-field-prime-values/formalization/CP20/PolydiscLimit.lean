import CP20.PolydiscNorm

/-!
# Uniform limits of integral polynomials have Gauss-convergent coefficients
-/
noncomputable section
open Finset Filter Topology IsUltrametricDist
namespace CP20.Tate
variable {K σ : Type} [NormedField K] [IsUltrametricDist K] {b : ℝ}
variable {f : (σ → integers K) → K} {a : (σ →₀ ℕ) → K}

def Tracks (f : (σ → integers K) → K) (a : (σ →₀ ℕ) → K) : Prop :=
  ∀ ε > (0:ℝ), ∃ P : MvPolynomial σ K,
    (∀ x, Near ε (f x) (MvPolynomial.eval (liftPoint x) P)) ∧
    (∀ m, Near ε (a m) (P.coeff m))

theorem Tracks.vanish (h : Tracks f a) : Tendsto a cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P,_,hp⟩ := h _ (half_pos hε)
  rw [eventually_cofinite]
  apply P.support.finite_toSet.subset
  intro m hm
  by_contra hn
  have hh := hp m
  rw [Near,MvPolynomial.notMem_support_iff.mp hn] at hh
  exact hm (by rw [dist_eq_norm];exact hh.trans_lt (half_lt_self hε))

theorem Tracks.sum (h : Tracks f a) (x : σ → integers K) :
    HasSum (fun m => a m*monValue (liftPoint x) m) (f x) := by
  classical
  change Tendsto (fun s : Finset (σ →₀ ℕ) => ∑ m ∈ s, a m*monValue (liftPoint x) m)
    atTop (𝓝 (f x))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P,hp,hq⟩ := h _ (half_pos hε)
  refine ⟨P.support,?_⟩
  intro s hs
  rw [dist_eq_norm]
  have hh : Near (ε/2) (∑ m ∈ s, a m*monValue (liftPoint x) m)
      (MvPolynomial.eval (liftPoint x) P) := by
    rw [Near,eval_extended _ _ s hs,← Finset.sum_sub_distrib]
    apply norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le
    intro m _
    exact (hq m).unit_right (mon_bound x m)
  exact lt_of_le_of_lt (hh.trans (hp x).symm) (half_lt_self hε)

variable [IsAlgClosed K] [CharP K 2]

theorem Tracks.bound (h : Tracks f a) (hf : ∀ x, ‖f x‖ ≤ b) (hb : 0 < b) (m : σ →₀ ℕ) :
    ‖a m‖ ≤ b := by
  obtain ⟨P,hp,hq⟩ := h b hb
  rw [← sub_add_cancel (a m) (P.coeff m)]
  refine (norm_add_le_max _ _).trans (max_le (hq m) (polydisc_bound ?_ m))
  intro x
  rw [← sub_add_cancel (MvPolynomial.eval (liftPoint x) P) (f x)]
  exact (norm_add_le_max _ _).trans (max_le (hp x).symm (hf x))

variable [CompleteSpace K]

theorem PolyApprox.tracks (h : PolyApprox id f) : ∃ a, Tracks f a := by
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose P hp using fun i => h.realize (hu i)
  have hh (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ i ≥ N,
      ∀ x, Near ε (f x) (MvPolynomial.eval (liftPoint x) (P i)) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
    exact ⟨N,fun i hi x => le_trans (hp i x) (hN _ hi).le⟩
  have hc (m : σ →₀ ℕ) : CauchySeq (fun i => (P i).coeff m) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := hh _ (half_pos hε)
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (polydisc_near (hN i hi) (hN j hj) m) (half_lt_self hε)
  choose a ha using fun m => cauchySeq_tendsto_of_complete (hc m)
  refine ⟨a,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hh ε hε
  refine ⟨P N,hN N le_rfl,?_⟩
  intro m
  apply le_of_tendsto ((ha m).sub tendsto_const_nhds).norm
  filter_upwards [eventually_ge_atTop N] with i hi
  exact polydisc_near (hN i hi) (hN N le_rfl) m

end CP20.Tate
