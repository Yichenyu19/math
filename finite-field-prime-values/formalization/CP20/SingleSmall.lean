import CP20.SingleCluster

/-!
# Uniform bounds on all complementary terms in the separated formula
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2] {F L : K[X]} {m : ℕ}

theorem bounded_shifted (h : PeakLevel F m) (he : 2 ∣ m) (hd : L.natDegree ≤ m)
    (hL : Cap (L:PowerSeries K) 1) :
    ‖Tzero (rev m F) m‖ ≤ 1 ∧ ‖dotP F (Polynomial.X*L)‖ ≤ 1 ∧
      ‖dotS F (Polynomial.X*L)‖ ≤ 1 := by
  have hd' : (Polynomial.X*L).natDegree ≤ m+1 :=
    Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X];omega)
  have hb (y : K) (hy : ‖y‖ ≤ 1) :
      ‖dotP F (Polynomial.X*L) + y*dotS F (Polynomial.X*L)‖ ≤ 1 := by
    rw [← h.direction he hy hd']
    apply (h.fiber hy).shape.response_bound (fades_poly _)
    rw [Polynomial.coe_mul];exact bounded_X.unit_mul hL
  have h0 := hb 0 (by simp)
  have h1 := hb 1 norm_one.le
  simp only [zero_mul,add_zero] at h0
  simp only [one_mul] at h1
  refine ⟨?_,h0,?_⟩
  · have hz : ‖(0:K)‖ ≤ 1 := by simp
    have hv := (h.fiber hz).shape.response_bound (fades_poly _) bounded_X
    rw [(h.fiber hz).disc_response,Polynomial.derivative_sub,Polynomial.derivative_C,sub_zero] at hv
    simp only [Polynomial.eval_X] at hv
    rw [← level_Tzero h.degree h.positive he 0];exact hv
  rw [← add_sub_cancel_left (dotP F (Polynomial.X*L)) (dotS F (Polynomial.X*L))]
  exact (minus_bound _ _).trans (max_le h1 h0)

theorem single_rest (h : PeakLevel F m) (he : 2 ∣ m) (hd : L.natDegree ≤ m)
    (hL : Cap (L:PowerSeries K) 1) {d v w : K} (hu : ‖d‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖singleRest F L m d v w‖ ≤ 1 := by
  obtain ⟨hs,hp,hs'⟩ := bounded_shifted h he hd hL
  exact (norm_add_le_max _ _).trans (max_le
    ((norm_add_le_max _ _).trans (max_le (unit_product (disc_square hu) hp)
      (unit_product hv hs'))) (unit_product hw hs))

variable {Y : ι → PowerSeries K} {H : Finset ι} {A : ℕ → PowerSeries K}

theorem single_principal (hA : ∀ k ≤ m, Cap (A k) 1) (ht : ‖coeff 0 (A m)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 2 ∣ m) (g : K) :
    Near 1 (singleStatistic A Y H m g)
      (leadingPart (headPoly A 0 m) m g (D (J Y 1) H) (V (J Y 0) (J Y 1) H)) := by
  have hf := head_peak hA ht hm
  have hc' (i) (hi : i ∈ H) : J Y 1 i ≠ 0 :=
    norm_ne_zero_iff.mp ((hc i hi).trans_ne one_ne_zero)
  obtain ⟨hd,hv⟩ := bounded_moments hy hc
  rw [Near,singleStatistic,singleMain,V_second hc',add_sub_cancel_left]
  exact single_rest hf he (head_degree A 1 m) (head_integral hA 1) hd (hv 0) (hv 2)

end CP20.Tate
