import CP20.PolydiscLimit

/-!
# Actual multivariate restricted series, with evaluation at every closed polydisc point
-/
noncomputable section
open Finset Filter Topology IsUltrametricDist
namespace CP20.Tate
variable {K σ : Type} [NormedField K] [IsUltrametricDist K] {b : ℝ}
variable {f : (σ → integers K) → K} {F : MvPowerSeries σ K}

structure Represents (F : MvPowerSeries σ K) (f : (σ → integers K) → K) : Prop where
  integral : ∀ m, ‖F m‖ ≤ 1
  restricted : MvPowerSeries.IsRestricted (fun _ => 1) F
  values : ∀ x, HasSum (fun m => F m * monValue (liftPoint x) m) (f x)

def IntegralAnalytic (f : (σ → integers K) → K) := ∃ F, Represents F f

omit [IsUltrametricDist K] in
theorem restricted_iff (F : MvPowerSeries σ K) :
    MvPowerSeries.IsRestricted (fun _ => 1) F ↔ Tendsto F cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero (f:=F)]
  simp only [MvPowerSeries.IsRestricted,MvPowerSeries.coeff_apply,Finsupp.prod,
    one_pow,Finset.prod_const_one,mul_one]

theorem Represents.tail (h : Represents F f) (hb : 0 < b) :
    ∃ S : Finset (σ →₀ ℕ), ∀ m ∉ S, ‖F m‖ ≤ b := by
  classical
  have ht := (restricted_iff _).mp h.restricted
  have hu := eventually_cofinite.mp (Metric.tendsto_nhds.mp ht b hb)
  refine ⟨hu.toFinset,?_⟩
  intro m hm
  rw [Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_not,dist_zero_right] at hm
  exact hm.le

theorem Represents.approx (h : Represents F f) {S : Finset (σ →₀ ℕ)}
    (hb : 0 ≤ b) (hs : ∀ m ∉ S, ‖F m‖ ≤ b) (x : σ → integers K) :
    Near b (f x) (∑ m ∈ S, F m * monValue (liftPoint x) m) := by
  classical
  have ht := h.values x
  change Tendsto (fun s : Finset (σ →₀ ℕ) => ∑ m ∈ s, F m*monValue (liftPoint x) m)
    atTop (𝓝 (f x)) at ht
  apply le_of_tendsto (ht.sub tendsto_const_nhds).norm
  filter_upwards [eventually_ge_atTop S] with s hS
  rw [← Finset.sum_sdiff_eq_sub hS]
  apply norm_sum_le_of_forall_le_of_nonneg hb
  intro m hm
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mon_bound _ _)).trans (hs _ (mem_sdiff.mp hm).2)

theorem Represents.tracks (h : Represents F f) : Tracks f F := by
  classical
  intro ε hε
  obtain ⟨S,hS⟩ := h.tail hε
  refine ⟨∑ m ∈ S, MvPolynomial.monomial m (F m),?_,?_⟩
  · intro x
    simp only [map_sum,MvPolynomial.eval_monomial]
    exact h.approx hε.le hS x
  intro m
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' S m (fun x => F x)]
  split
  · exact Near.refl hε.le _
  next hn => rw [Near,sub_zero];exact hS _ hn

theorem Represents.polynomials (h : Represents F f) : PolyApprox id f := by
  let c : (σ →₀ ℕ) → integers K := fun m => ⟨F m,h.integral m⟩
  intro ε hε
  obtain ⟨S,hS⟩ := h.tail hε
  refine ⟨∑ m ∈ S, MvPolynomial.monomial m (c m),?_⟩
  intro x
  rw [evalIntegral,RingHom.comp_apply,MvPolynomial.map_eval,map_sum,map_sum]
  simp only [MvPolynomial.map_monomial,MvPolynomial.eval_monomial]
  exact h.approx hε.le hS x

end CP20.Tate
