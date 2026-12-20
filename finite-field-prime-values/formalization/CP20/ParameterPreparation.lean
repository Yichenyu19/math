import CP20.ParameterStep

/-!
# Uniform polynomial preparation in an arbitrary closed integral family
-/
noncomputable section
open PowerSeries IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
variable {K T : Type} [NormedField K] {A : T → PowerSeries K}
variable {η ρ δ : ℝ} {d : ℕ} {c : K}

theorem UniformTail.truncate (h : UniformTail A) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ x, Cap ((trunc N (A x):PowerSeries K)-A x) δ := by
  obtain ⟨N,hN⟩ := h δ hδ
  refine ⟨N,?_⟩
  intro x n
  rw [map_sub,Polynomial.coeff_coe,coeff_trunc]
  split
  · rw [sub_self,norm_zero];exact hδ.le
  next hn => rw [zero_sub,norm_neg];exact hN _ _ (not_lt.mp hn)

theorem low_truncate (P : PowerSeries K) (N : ℕ) : Low (trunc N P : PowerSeries K) N := by
  intro j hj
  rw [Polynomial.coeff_coe,coeff_trunc,ite_eq_right hj.not_gt]

theorem X_distinguished (K : Type) [NormedField K] (d : ℕ) :
    Distinguished ((X:PowerSeries K)^d) d where
  bounded := by intro n;rw [coeff_X_pow];split <;> simp
  top := by rw [coeff_X_pow,ite_eq_left rfl]
  high := by intro n hn;rw [coeff_X_pow,ite_eq_right hn.ne']

namespace UniformRing
variable [IsUltrametricDist K] {R : UniformRing T K}

theorem Series.iterate (ha : R.Series A) (p : ∀ x, Factor (A x) d η)
    (hf : UniformTail A) (hc : ‖c‖ = 1) (ht : ∀ x, Near η (coeff d (A x)) c)
    (hρ₀ : 0 < ρ) (hρ : η ≤ ρ) (hρ₁ : ρ < 1) (n : ℕ) :
    ∃ V : T → PowerSeries K, R.Series V ∧ ∀ x, Distinguished (V x) d ∧
      Cap (V x - ((p x).poly:PowerSeries K)) (ρ^n) := by
  induction n with
  | zero =>
    refine ⟨_,R.X_series d,?_⟩
    intro x
    have h := X_distinguished K d
    refine ⟨h,?_⟩
    simpa only [max_self,pow_zero] using h.bounded.sub (p x).prepared.monic.bounded
  | succ n ih =>
    obtain ⟨V,hv,hm⟩ := ih
    obtain ⟨N,hN⟩ := hf.truncate (pow_pos hρ₀ (n+1))
    obtain ⟨L,hl,hq⟩ := remainder hv (fun x => (hm x).1) (ha.trunc N)
      (fun x => low_truncate (A x) N)
    have hi : ‖c⁻¹‖ ≤ 1 := by rw [norm_inv,hc,inv_one]
    refine ⟨_,hv.add ((C_series (R.constant _ hi)).mul hl),?_⟩
    intro x
    obtain ⟨hL,Q,hQ,hP⟩ := hq x
    have hp := (p x).prepared
    have htop := ht x
    have htr := hN x
    have hw := (p x).equation
    rw [hw] at htop
    have hh := restore_step hp hc (hp.unit_close htop) (hm x).1 hL hQ hP (hm x).2
      (δ:=ρ^(n+1)) (by rw [← hw];exact htr)
    have he : ρ^n*η ≤ ρ^(n+1) := by
      rw [pow_succ];exact mul_le_mul_of_nonneg_left hρ (pow_nonneg hρ₀.le _)
    rw [max_eq_left he] at hh
    exact ⟨step_monic hp (hm x).1 hL hh (pow_le_one₀ hρ₀.le hρ₁.le),hh⟩

theorem Series.prepared (ha : R.Series A) (p : ∀ x, Factor (A x) d η)
    (hf : UniformTail A) (hc : ‖c‖ = 1) (ht : ∀ x, Near η (coeff d (A x)) c)
    (hη₀ : 0 ≤ η) (hη : η < 1) :
    R.Series (fun x => ((p x).poly:PowerSeries K)) := by
  obtain ⟨ρ,h1,h2⟩ := exists_between hη
  intro j
  apply R.limit
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε h2
  obtain ⟨V,hv,hm⟩ := ha.iterate p hf hc ht (hη₀.trans_lt h1) h1.le h2 n
  refine ⟨_,hv j,?_⟩
  intro x
  have hh := ((hm x).2.flip j).trans hn.le
  rwa [map_sub] at hh

end UniformRing
end CP20.Tate
