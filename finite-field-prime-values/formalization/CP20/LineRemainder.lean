import CP20.LineTaylor

/-!
# Extracting the extra powers of a small parameter from pointwise error bounds
-/
noncomputable section
open PowerSeries Finset Filter Topology IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2] {A : PowerSeries K} {Q : K[X]}
variable {f : K → K} {x : K} {b : ℝ}

theorem LineSeries.compare (h : LineSeries A f)
    (he : ∀ y, ‖y‖ ≤ 1 → Near b (f y) (Q.eval y)) :
    Cap (A-(Q:PowerSeries K)) b := by
  have hb := (norm_nonneg _).trans (he 0 (by simp))
  intro n
  by_contra! hn
  obtain ⟨δ,hδ,hδ'⟩ := exists_between hn
  obtain ⟨N,hN⟩ := h.vanish.truncated 0 δ (hb.trans_lt hδ)
  let P := trunc (0+N+1) A
  have hp : Cap ((P:PowerSeries K)-A) δ := hN N le_rfl
  have ht : Cap ((P-Q:K[X]):PowerSeries K) δ := by
    apply gauss_bound
    intro y hy
    have hh := (fades_poly P).near h.vanish hp hy
    rw [value_poly _ hy,show value A y = f y from (h.sums y hy).tsum_eq] at hh
    rw [Polynomial.eval_sub]
    exact hh.trans (le_trans (he _ hy) hδ.le)
  rw [Polynomial.coe_sub] at ht
  exact hδ'.not_ge (hp.flip.chain ht n)

theorem LineSeries.affine (h : LineSeries A f) (hx : ‖x‖ ≤ 1) {a c : K}
    (he : ∀ y, ‖y‖ ≤ 1 → Near b (f y) (a+c*y)) :
    ‖f x - f 0 - x*coeff 1 A‖ ≤ b*‖x‖^2 := by
  have ht := h.compare (Q:=Polynomial.C a + Polynomial.C c*Polynomial.X)
    (by intro y hy;simpa using he y hy)
  apply h.second hx
  intro n hn
  have hh := ht n
  rwa [map_sub,Polynomial.coe_add,Polynomial.coe_C,Polynomial.coe_mul,Polynomial.coe_C,
    Polynomial.coe_X,map_add,coeff_C,ite_eq_right (by omega),linear_coeff,
    ite_eq_right (by omega),zero_add,sub_zero] at hh

theorem LineSeries.constant (h : LineSeries A f) (hx : ‖x‖ ≤ 1) {a : K}
    (he : ∀ y, ‖y‖ ≤ 1 → Near b (f y) a) : ‖f x - f 0‖ ≤ b*‖x‖ := by
  have ht := h.compare (Q:=Polynomial.C a) (by intro y hy;simpa using he y hy)
  apply h.first hx
  intro n hn
  have hh := ht n
  rwa [map_sub,Polynomial.coe_C,coeff_C,ite_eq_right (by omega),sub_zero] at hh

end CP20.Tate
