import CP20.PowerCoefficients

/-!
# Uniform comparison of the two root multisets, in every moment
-/
noncomputable section
open PowerSeries
namespace CP20.Tate
open CP20.Wild (rev revProd rev_factor)
open CP20.Roots (ps)
variable {K : Type} [NormedField K] {A : PowerSeries K} {c : K}
variable {d n m : ℕ} {η u v : ℝ} {l t : List K}

structure MomentPair (l t : List K) (u v : ℝ) (m : ℕ) : Prop where
  first : ∀ j, ‖ps l j‖ ≤ u
  low : ∀ j, j < m → ‖ps l j‖ ≤ u*v
  second : ∀ j, ‖doublePower l j-ps t j‖ ≤ u^2
  improved : ∀ j, j < m → ‖doublePower l j-ps t j‖ ≤ u^2*v

variable [IsAlgClosed K]

theorem Factor.reciprocal (p : Factor A d η) :
    rev d p.poly = revProd p.poly.roots.toList := by
  have h := rev_factor (F:=p.poly) (Multiset.coe_toList _)
  rwa [p.degree,p.monic.leadingCoeff,map_one,one_mul] at h

variable [IsUltrametricDist K] [CharP K 2]

theorem guarded_moments (h : Guard u v m (revProd l) (twice (revProd t)))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : l.length = 2*t.length) :
    MomentPair l t u v m := by
  have hg (j : ℕ) (hj : 0 < j) : Guard u v m (powerProduct l j j)
      (powerProduct t j (2*j)) := by
    rw [← orbit_powers hj,← orbit_even_powers hj]
    exact h.orbit hu hv _ (fun _ hz => norm_unity hj hz)
  have h0 : ps l 0 = 0 := by
    rw [ps_zero,hl,(CharP.cast_eq_zero_iff K 2 _).mpr (dvd_mul_right _ _)]
  have h1 : doublePower l 0-ps t 0 = 0 := by rw [double_zero l hl,ps_zero,sub_self]
  have h2 (j : ℕ) (hj : 0 < j) : Atom u v m j (ps l j) 0 := by
    have hh := hg j hj j
    rwa [power_first l _ hj,power_lt t j hj (by omega)] at hh
  have h3 (j : ℕ) (hj : 0 < j) : Atom u v m (2*j) (doublePower l j) (ps t j) := by
    have hh := hg j hj (2*j)
    rwa [power_second l _ hj,power_first t j (by omega)] at hh
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    by_cases hj : 0 < j
    · simpa only [sub_zero] using (h2 j hj).all
    rw [show j = 0 by omega,h0,norm_zero];exact hu
  · intro j h'
    by_cases hj : 0 < j
    · simpa only [sub_zero] using (h2 j hj).low h'
    rw [show j = 0 by omega,h0,norm_zero];exact mul_nonneg hu hv
  · intro j
    by_cases hj : 0 < j
    · exact (h3 j hj).even (dvd_mul_right _ _)
    rw [show j = 0 by omega,h1,norm_zero];exact sq_nonneg _
  intro j h'
  by_cases hj : 0 < j
  · exact (h3 j hj).improved (dvd_mul_right _ _) (by omega)
  rw [show j = 0 by omega,h1,norm_zero];exact mul_nonneg (sq_nonneg _) hv

theorem Factor.pair_moments (p : Factor A d η) (g : Factor (wild A c) (2*d) η)
    (hd : 0 < d) (hc : ‖c‖ ≤ 1) :
    MomentPair g.poly.roots.toList p.poly.roots.toList ‖c‖ η (2*d-1) := by
  have h := p.guard g hd hc
  rw [p.reciprocal,g.reciprocal] at h
  apply guarded_moments h (norm_nonneg _) p.prepared.nonneg
  rw [Multiset.length_toList,Multiset.length_toList,IsAlgClosed.card_roots_eq_natDegree,
    IsAlgClosed.card_roots_eq_natDegree,g.degree,p.degree]

end CP20.Tate
