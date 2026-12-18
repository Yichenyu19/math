import CP20.SingleSplits

/-!
# Analytic families of singletons, with fixed leading residue
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
variable {K T ι : Type} [NormedField K] {R : UniformRing T K}
variable {A : T → ℕ → PowerSeries K} {Y : PowerSeries K} {g : K} {m : ℕ}

variable [IsUltrametricDist K]

theorem single_analytic (h : ∀ k ≤ m, R.Series (fun x => A x k))
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hg : ‖g‖ < 1) :
    R.Series (fun x => singleSeries (g^2) (A x) m Y) := by
  have hq := contraction_square hg
  have hB := bounded_X (K:=K)
  have hu := R.fixed ((hy.inverse_odd hc).rescale_jet hq).value
  have hv := R.fixed (hy.even_series.rescale_jet hq).value
  have hz := R.fixed (Cap.zero zero_le_one)
  have hs : R.Series (fun x => commonSeries (g^2) (A x) Polynomial.X m) :=
    UniformRing.Series.finsum (a:=fun k x => rescale (g^2) (A x k)*((Polynomial.X:Polynomial K):PowerSeries K)^k)
      (s:=range (m+1)) (fun k hk => ((h k (Nat.le_of_lt_succ (mem_range.mp hk))).rescaled hq.le).mul
        ((R.fixed hB).pow k))
  simp only [singleSeries,map_one,one_mul,sheetDirection]
  simpa only [zero_sub,sheetUnit,sheetPsi] using (hs.mul hu).add (hz.sub (hv.mul hu))

theorem single_tail (hA : ∀ x, ∀ k ≤ m, Cap (A x k) 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hg : ‖g‖ < 1) :
    UniformTail (fun x => singleSeries (g^2) (A x) m Y) := by
  have hq := contraction_square hg
  have hB := bounded_X (K:=K)
  have hu := (hy.inverse_odd hc).rescale_jet hq
  have hv := hy.even_series.rescale_jet hq
  have hf : Fades (C 1 * sheetDirection (g^2) Y) := by
    rw [map_one,one_mul,sheetDirection,← zero_sub]
    exact (fades_zero K).sub (hv.fades.mul hu.fades)
  have hs : UniformTail (fun x => commonSeries (g^2) (A x) Polynomial.X m) := by
    refine UniformTail.sum (s:=range (m+1))
      (f:=fun k x => rescale (g^2) (A x k)*((Polynomial.X:Polynomial K):PowerSeries K)^k) ?_
    intro k hk
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    have hp : Fades (((Polynomial.X:Polynomial K):PowerSeries K)^k) := by
      rw [← Polynomial.coe_pow];exact fades_poly _
    exact (uniform_rescale (fun x => hA x k hk') hq).mul (hp.uniform_const _)
      (fun x => ((hA x k hk').rescale_jet hq).value)
      (fun _ => by simpa only [one_pow] using hB.pow k)
  exact (hs.mul (hu.fades.uniform_const _)
    (fun x => (common_jet (B:=Polynomial.X) hq (hA x) hB).value) (fun _ => hu.value)).add (hf.uniform_const _)

end CP20.Tate
