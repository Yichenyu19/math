import CP20.ScaledAnalytic
import CP20.UniformTail

/-!
# Families of merged series with arbitrary integral analytic coefficient functions
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
variable {K T ι : Type} [NormedField K] {R : UniformRing T K}
variable {A : T → ℕ → PowerSeries K} {Y : PowerSeries K} {g δ : K} {m : ℕ}

theorem UniformRing.fixed (R : UniformRing T K) {P : PowerSeries K} (hp : Cap P 1) :
    R.Series (fun _ => P) := fun n => R.constant _ (hp n)

theorem UniformRing.Series.finsum {s : Finset ι} {a : ι → T → PowerSeries K}
    (h : ∀ i ∈ s, R.Series (a i)) : R.Series (fun x => ∑ i ∈ s, a i x) := by
  intro n
  simp only [map_sum]
  exact R.sum (u:=fun i x => coeff n (a i x)) s (fun i hi => h i hi n)

variable [IsUltrametricDist K]

theorem merged_analytic (h : ∀ k ≤ m, R.Series (fun x => A x k))
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hg : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1) :
    R.Series (fun x => mergedSeries (g^2) δ (A x) m Y) := by
  have hq := contraction_square hg
  have hB := centre_bounded hδ
  have hu := R.fixed ((hy.inverse_odd hc).rescale_jet hq).value
  have hv := R.fixed (hy.even_series.rescale_jet hq).value
  have hz := R.fixed (Cap.zero zero_le_one)
  have hs : R.Series (fun x => commonSeries (g^2) (A x) (twoCentre δ) m) :=
    UniformRing.Series.finsum (a:=fun k x => rescale (g^2) (A x k)*(twoCentre δ:PowerSeries K)^k)
      (s:=range (m+1)) (fun k hk => ((h k (Nat.le_of_lt_succ (mem_range.mp hk))).rescaled hq.le).mul
        ((R.fixed hB).pow k))
  simp only [mergedSeries,map_one,one_mul,sheetDirection]
  simpa only [zero_sub,sheetUnit,sheetPsi] using (hs.mul hu).add (hz.sub (hv.mul hu))

theorem merged_tail (hA : ∀ x, ∀ k ≤ m, Cap (A x k) 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hg : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1) :
    UniformTail (fun x => mergedSeries (g^2) δ (A x) m Y) := by
  have hq := contraction_square hg
  have hB := centre_bounded hδ
  have hu := (hy.inverse_odd hc).rescale_jet hq
  have hv := hy.even_series.rescale_jet hq
  have hf : Fades (C 1 * sheetDirection (g^2) Y) := by
    rw [map_one,one_mul,sheetDirection,← zero_sub]
    exact (fades_zero K).sub (hv.fades.mul hu.fades)
  have hs : UniformTail (fun x => commonSeries (g^2) (A x) (twoCentre δ) m) := by
    refine UniformTail.sum (s:=range (m+1))
      (f:=fun k x => rescale (g^2) (A x k)*(twoCentre δ:PowerSeries K)^k) ?_
    intro k hk
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    have hp : Fades ((twoCentre δ:PowerSeries K)^k) := by
      rw [← Polynomial.coe_pow];exact fades_poly _
    exact (uniform_rescale (fun x => hA x k hk') hq).mul (hp.uniform_const _)
      (fun x => ((hA x k hk').rescale_jet hq).value)
      (fun _ => by simpa only [one_pow] using hB.pow k)
  exact (hs.mul (hu.fades.uniform_const _)
    (fun x => (common_jet hq (hA x) hB).value) (fun _ => hu.value)).add (hf.uniform_const _)

end CP20.Tate
