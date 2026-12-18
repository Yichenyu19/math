import CP20.ParameterPreparation

/-!
# Polynomial traces preserve the ring of parameter functions
-/
noncomputable section
open PowerSeries IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate.UniformRing
open CP20.Wild
variable {K T : Type} [NormedField K] {R : UniformRing T K}
variable {G : T → K[X]} {d n : ℕ} {η : ℝ} {A : T → PowerSeries K}

theorem Series.rev (hg : R.Series (fun x => (G x : PowerSeries K)))
    (hn : ∀ x, (G x).natDegree ≤ n) :
    R.Series (fun x => Wild.rev n (G x)) := by
  intro j
  rcases le_or_gt j n with h|h
  · simp only [rev_coeff _ h,← Polynomial.coeff_coe]
    exact hg _
  have hz (x) : coeff j (Wild.rev n (G x)) = 0 := by
    rw [Wild.rev,Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (Polynomial.natDegree_reflect_le.trans_lt (max_lt h ((hn x).trans_lt h)))
  simp only [hz];exact R.zero

variable [IsUltrametricDist K]

theorem Series.euler (ha : R.Series A) : R.Series (fun x => Wild.euler (A x)) := by
  intro n
  simp only [euler_coeff]
  exact R.mul (ha _) (R.constant _ (norm_natCast_le_one K _))

variable [IsAlgClosed K] [CharP K 2]

theorem polynomial_trace (p : ∀ x, Factor (A x) d η)
    (hw : R.Series (fun x => ((p x).poly : PowerSeries K)))
    (hd : 0 < d) (he : 2 ∣ d) (hg : R.Series (fun x => (G x : PowerSeries K)))
    (hn : ∀ x, (G x).natDegree ≤ n) :
    R.Mem (fun x => evalSum (discRoots (A x) d) (G x)) := by
  have hr := hw.rev (fun x => (p x).degree.le)
  have hi := hr.inv (fun x => (rev_const (p x).degree).trans (p x).monic.leadingCoeff)
  have hm := ((hg.rev hn).mul (hr.euler.mul hi)) n
  have hh (x) := trace_at_infinity (p x).disc_roots (p x).degree hd he (hn x)
  simp only [hh]
  exact hm

end CP20.Tate.UniformRing
