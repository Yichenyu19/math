import CP20.SeparatedNecessary

/-!
# Analytic dependence of the actual separated series on free coefficients
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
variable {K T : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {R : UniformRing T K} {A : T → ℕ → PowerSeries K}
variable {Y : PowerSeries K} {g τ : K} {m : ℕ}

theorem separated_analytic (h : ∀ k ≤ m, R.Series (fun x => A x k))
    (hb : ∀ x, ∀ k ≤ m, Cap (A x k) 1) (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1)
    (hg : ‖g‖ < 1) (ht : ‖τ‖ < 1) :
    R.Series (fun x => separatedSeries g τ (A x) m Y) := by
  have hq := contraction_square hg
  have hU := R.fixed (warped_cap (hy.inverse_odd hc) hg ht)
  have hP := R.fixed (warped_cap hy.even_series hg ht)
  have hE := R.fixed (((Cap.C g).mul (chartE_cap ht)).mono ((mul_le_of_le_one_right (norm_nonneg _) ht.le).trans hg.le))
  have hw (k) (hk : k ≤ m) : R.Series (fun x => warped g τ (A x k)) :=
    (h k hk).inside (fun x => hb x k hk) (chartW_cap ht g) hq
  have hs : R.Series (fun x => warpCommon g τ (A x) m) :=
    UniformRing.Series.finsum (a:=fun k x => warped g τ (A x k)*X^k)
      (s:=range (m+1)) (fun k hk => (hw k (Nat.le_of_lt_succ (mem_range.mp hk))).mul
        (R.X_series k))
  exact ((hs.sub hP).mul hU).add hE

theorem separated_tail (hb : ∀ x, ∀ k ≤ m, Cap (A x k) 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hg : ‖g‖ < 1) (ht : ‖τ‖ < 1) :
    UniformTail (fun x => separatedSeries g τ (A x) m Y) := by
  have hq := contraction_square hg
  have hU := warped_fades (hy.inverse_odd hc) hg ht
  have hP := warped_fades hy.even_series hg ht
  have hE := chartCorrection_fades g ht
  have hs : UniformTail (fun x => warpCommon g τ (A x) m) := by
    refine UniformTail.sum (s:=range (m+1)) (f:=fun k x => warped g τ (A x k)*X^k) ?_
    intro k hk
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    exact (inside_tail (fun x => hb x k hk') (chartW_cap ht g) hq (chartW_fades ht g)).mul
      ((X_fades.pow k).uniform_const _) (fun x => warped_cap (hb x k hk') hg ht)
      (fun _ => (X_distinguished _ k).bounded)
  have h1 : UniformTail (fun x => warpCommon g τ (A x) m - warped g τ (sheetEven Y)) := by
    simpa only [zero_add,sub_eq_add_neg] using hs.add (((fades_zero K).sub hP).uniform_const _)
  exact (h1.mul (hU.uniform_const _)
    (fun x => (warpCommon_cap hg ht (hb x)).minus (warped_cap hy.even_series hg ht))
    (fun _ => warped_cap (hy.inverse_odd hc) hg ht)).add (hE.uniform_const _)

end CP20.Tate
