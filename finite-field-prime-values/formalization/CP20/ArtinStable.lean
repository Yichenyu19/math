import CP20.MergeSmall
import CP20.DiscArtinTest

/-!
# A uniform functional odd-degree test, stable under lower-norm errors
-/
noncomputable section
open PowerSeries IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2] {A : PowerSeries K} {Q : K[X]} {r : ℝ} {n : ℕ}

theorem Fades.uniform (h : Fades A) (he : ∀ x, ‖x‖ ≤ 1 → ‖value A x‖ ≤ r) :
    Cap A r := by
  have hr := (norm_nonneg _).trans (he 0 (by simp))
  intro j
  by_contra! hn
  obtain ⟨δ,hδ,hδ'⟩ := exists_between hn
  obtain ⟨N,hN⟩ := h.truncated 0 δ (hr.trans_lt hδ)
  let P := trunc (0+N+1) A
  have hp : Cap ((P:PowerSeries K)-A) δ := hN N le_rfl
  have hq : Cap (P:PowerSeries K) δ := by
    apply gauss_bound
    intro x hx
    have hh := (fades_poly P).near h hp hx
    rw [value_poly _ hx] at hh
    exact hh.bound le_rfl ((he x hx).trans hδ.le)
  have ht := hp.flip.plus hq
  rw [sub_add_cancel] at ht
  exact hδ'.not_ge (ht j)

theorem stable_odd_test (ho : ¬2 ∣ n) (hc : 1 ≤ ‖Q.coeff n‖)
    (hr : r < ‖Q.coeff n‖) (ht : ∀ j, n < j → ‖Q.coeff j‖ < ‖Q.coeff n‖) :
    ¬∃ A : PowerSeries K, Fades A ∧
      ∀ x, ‖x‖ ≤ 1 → ‖value A x ^ 2 + value A x - Q.eval x‖ ≤ r := by
  rintro ⟨A,hA,h⟩
  let B := A*A+A
  have hb : Fades B := (hA.mul hA).add hA
  have hv (x) (hx : ‖x‖ ≤ 1) : value B x = value A x ^ 2 + value A x := by
    rw [show B = A*A+A by rfl,(hA.mul hA).add_value hA hx,hA.mul_value hA hx,sq]
  have hd : Cap (B-(Q:PowerSeries K)) r := by
    apply (hb.sub (fades_poly Q)).uniform
    intro x hx
    rw [hb.sub_value (fades_poly Q) hx,hv x hx,value_poly _ hx];exact h x hx
  have hdiff (j) : ‖coeff j B - Q.coeff j‖ ≤ r := by
    rw [← Polynomial.coeff_coe,← map_sub];exact hd j
  have he : ‖coeff n B‖ = ‖Q.coeff n‖ := by
    have hh := (hdiff n).trans_lt hr
    rw [← sub_add_cancel (coeff n B) (Q.coeff n),norm_add_eq_max_of_norm_ne_norm hh.ne,
      max_eq_right hh.le]
  have htop : OddTop (fun j => coeff j B) n := by
    refine ⟨ho,by rwa [he],?_⟩
    intro j hj
    rw [he,← sub_add_cancel (coeff j B) (Q.coeff j)]
    exact (norm_add_le_max _ _).trans_lt (max_lt ((hdiff j).trans_lt hr) (ht j hj))
  obtain ⟨w,hw,hw'⟩ := NormedField.exists_norm_lt_one K
  apply artin_function_obstruction hw hw' htop
  exact ⟨fun j => coeff j A,fun x hx =>
    ⟨_,hA.sum hx,by rw [← hv x hx];exact hb.sum hx⟩⟩

theorem odd_monomial_test {c : K} (ho : ¬2 ∣ n) (hc : 1 ≤ ‖c‖)
    (hr : r < ‖c‖) :
    ¬∃ A : PowerSeries K, Fades A ∧
      ∀ x, ‖x‖ ≤ 1 → ‖value A x ^ 2 + value A x - c*x^n‖ ≤ r := by
  have ht (j) (hj : n < j) : ‖(Polynomial.C c*Polynomial.X^n).coeff j‖ <
      ‖(Polynomial.C c*Polynomial.X^n).coeff n‖ := by
    rw [Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X_pow,
      ite_eq_right hj.ne',ite_eq_left rfl,norm_zero]
    exact zero_lt_one.trans_le hc
  simpa only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    using stable_odd_test ho (by simpa only [Polynomial.coeff_C_mul_X_pow,ite_true] using hc)
      (by simpa only [Polynomial.coeff_C_mul_X_pow,ite_true] using hr) ht

end CP20.Tate
