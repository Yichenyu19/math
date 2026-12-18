import CP20.FinitePreparation

/-!
# Uniform completeness of the coefficient estimates
-/
noncomputable section
open IsUltrametricDist PowerSeries Filter Topology Finset
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] {W U A : PowerSeries K}
variable {w u : ℕ → PowerSeries K} {d : ℕ} {η b : ℝ}

def GaussCauchy (u : ℕ → PowerSeries K) : Prop :=
  ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, Cap (u i-u j) ε

def GaussLimit (u : ℕ → PowerSeries K) (A : PowerSeries K) : Prop :=
  ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ i ≥ N, Cap (u i-A) ε

theorem GaussLimit.point (hu : GaussLimit u A) (n : ℕ) :
    Tendsto (fun i => coeff n (u i)) atTop (𝓝 (coeff n A)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := hu (ε/2) (half_pos hε)
  refine ⟨N,fun i hi => ?_⟩
  have h := hN i hi n
  rw [map_sub] at h
  rw [dist_eq_norm]
  exact h.trans_lt (half_lt_self hε)

theorem GaussCauchy.exists_limit [CompleteSpace K] (hu : GaussCauchy u) :
    ∃ A, GaussLimit u A := by
  have h1 (n : ℕ) : CauchySeq (fun i => coeff n (u i)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := hu (ε/2) (half_pos hε)
    refine ⟨N,fun i hi j hj => ?_⟩
    have h := hN i hi j hj n
    rw [map_sub] at h
    rw [dist_eq_norm]
    exact h.trans_lt (half_lt_self hε)
  choose a ha using fun n => cauchySeq_tendsto_of_complete (h1 n)
  refine ⟨PowerSeries.mk a,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hu ε hε
  refine ⟨N,fun i hi n => ?_⟩
  rw [map_sub,coeff_mk]
  apply le_of_tendsto ((tendsto_const_nhds.sub (ha n)).norm)
  filter_upwards [eventually_ge_atTop N] with j hj
  simpa only [map_sub] using hN i hi j hj n

theorem GaussLimit.fades (h : GaussLimit u A) (hu : ∀ i, Fades (u i)) : Fades A := by
  rw [Fades,Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := h (ε/3) (by linarith)
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp (hu N) (ε/3) (by linarith)
  refine ⟨M,fun i hi => ?_⟩
  have h0 := hN N le_rfl i
  rw [map_sub,← dist_eq_norm,dist_comm] at h0
  exact (dist_triangle _ (coeff i (u N)) _).trans_lt
    (by linarith [hM i hi])

theorem GaussLimit.cap (h : GaussLimit u A) (hu : ∀ i, Cap (u i) b) : Cap A b :=
  fun n => le_of_tendsto' (h.point n).norm (fun i => hu i n)

theorem GaussLimit.fixed (h : GaussLimit u A) {n : ℕ} {x : K}
    (hu : ∀ i, coeff n (u i) = x) : coeff n A = x :=
  tendsto_nhds_unique (h.point n) (tendsto_const_nhds.congr' (Eventually.of_forall
    (fun i => (hu i).symm)))

theorem GaussLimit.coeff_product (hw : GaussLimit w W) (hu : GaussLimit u U) (n : ℕ) :
    Tendsto (fun i => coeff n (w i*u i)) atTop (𝓝 (coeff n (W*U))) := by
  simp only [coeff_mul]
  exact tendsto_finsetSum _ (fun p _ => (hw.point p.1).mul (hu.point p.2))

theorem Prepared.limit (hw : GaussLimit w W) (hu : GaussLimit u U)
    (h : ∀ n, Prepared (w n) (u n) d η) : Prepared W U d η where
  monic := ⟨hw.cap (fun i => (h i).monic.bounded),
    hw.fixed (fun i => (h i).monic.top),
    fun n hn => hw.fixed (fun i => (h i).monic.high n hn)⟩
  unit := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    apply tendsto_nhds_unique (hu.point 0).norm
    apply tendsto_const_nhds.congr'
    filter_upwards with i
    rw [coeff_zero_eq_constantCoeff_apply,(h i).unit]
  tail := fun n hn => le_of_tendsto' (hu.point n).norm (fun i => (h i).tail _ hn)
  vanish := hu.fades (fun i => (h i).vanish)
  nonneg := (h 0).nonneg
  small := (h 0).small

def approximants (A : PowerSeries K) (d n : ℕ) : PowerSeries K := trunc (d+n+1) A

theorem Fades.truncated (ha : Fades A) (d : ℕ) : GaussLimit (approximants A d) A := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha.norm.eventually_lt_const
    (show ‖(0:K)‖ < ε by rwa [norm_zero]))
  refine ⟨N,fun i hi j => ?_⟩
  rw [map_sub,approximants,Polynomial.coeff_coe,coeff_trunc]
  split
  · rw [sub_self,norm_zero]
    exact hε.le
  rw [zero_sub,norm_neg]
  exact (hN j (by omega)).le

variable [IsUltrametricDist K]

theorem GaussLimit.cauchy (h : GaussLimit u U) : GaussCauchy u := by
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun i hi j hj => ?_⟩
  have h0 := (hN i hi).sub (hN j hj)
  rwa [sub_sub_sub_cancel_right,max_self] at h0

theorem Shape.prepare [CompleteSpace K] [IsAlgClosed K] (h : Shape A d η) :
    ∃ W U : PowerSeries K, Prepared W U d η ∧ A = W*U := by
  choose w u hp he using fun n => polynomial_preparation
    (h.truncated (show d < d+n+1 by omega))
  have hl := h.vanish.truncated d
  have h1 (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, Cap (w i-w j) ε ∧ Cap (u i-u j) ε := by
    obtain ⟨N,hN⟩ := hl.cauchy ε hε
    refine ⟨N,fun i hi j hj => (hp j).stable (hp i) ?_⟩
    rw [← he i,← he j]
    exact hN i hi j hj
  have hw : GaussCauchy w := by
    intro ε hε
    obtain ⟨N,hN⟩ := h1 ε hε
    exact ⟨N,fun i hi j hj => (hN i hi j hj).1⟩
  have hu : GaussCauchy u := by
    intro ε hε
    obtain ⟨N,hN⟩ := h1 ε hε
    exact ⟨N,fun i hi j hj => (hN i hi j hj).2⟩
  obtain ⟨W,hW⟩ := hw.exists_limit
  obtain ⟨U,hU⟩ := hu.exists_limit
  refine ⟨W,U,Prepared.limit hW hU hp,?_⟩
  ext n
  apply tendsto_nhds_unique (hl.point n)
  apply (hW.coeff_product hU n).congr'
  filter_upwards with i
  rw [approximants,he i]

end CP20.Tate
