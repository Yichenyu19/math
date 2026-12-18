import CP20.GaussCap

/-!
# Monic high-part division in the closed-disc algebra
-/
noncomputable section
open IsUltrametricDist PowerSeries Filter Topology Finset
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] {W U A : PowerSeries K} {d j t : ℕ} {b η : ℝ}

structure Distinguished (W : PowerSeries K) (d : ℕ) : Prop where
  bounded : Cap W 1
  top : coeff d W = 1
  high : ∀ i, d < i → coeff i W = 0

structure Prepared (W U : PowerSeries K) (d : ℕ) (η : ℝ) : Prop where
  monic : Distinguished W d
  unit : ‖constantCoeff U‖ = 1
  tail : ∀ i, 0 < i → ‖coeff i U‖ ≤ η
  vanish : Fades U
  small : η < 1
  nonneg : 0 ≤ η

theorem Prepared.bounded (h : Prepared W U d η) : Cap U 1 := by
  intro i
  cases i with
  | zero => rw [coeff_zero_eq_constantCoeff_apply,h.unit]
  | succ i => exact (h.tail _ (by omega)).trans h.small.le

theorem Prepared.constant (h : Prepared W U d η) :
    Cap (U-C (constantCoeff U)) η := by
  intro i
  rw [map_sub,coeff_C]
  split
  · subst i
    rw [coeff_zero_eq_constantCoeff_apply,sub_self,norm_zero]
    exact h.nonneg
  rw [sub_zero]
  exact h.tail _ (by omega)

theorem last_large (hu : Fades U) (hb : 0 < b) (hj : b < ‖coeff j U‖) :
    ∃ n ≥ j, b < ‖coeff n U‖ ∧ ∀ i, n < i → ‖coeff i U‖ ≤ b := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.norm.eventually_lt_const
    (show ‖(0:K)‖ < b by rwa [norm_zero]))
  let p := fun n => b < ‖coeff n U‖
  have h0 : j ≤ N := le_of_not_ge fun h => hj.not_ge (hN j h).le
  let n := Nat.findGreatest p N
  exact ⟨n,Nat.le_findGreatest (P:=p) h0 hj,Nat.findGreatest_spec (P:=p) h0 hj,
    fun i hi => by
      rcases le_total i N with h|h
      · exact le_of_not_gt (Nat.findGreatest_is_greatest (P:=p) hi h)
      exact (hN i h).le⟩

variable [IsUltrametricDist K]

theorem Distinguished.tail_estimate (h : Distinguished W d) (hb : 0 ≤ b)
    (hu : ∀ i, j < i → ‖coeff i U‖ ≤ b) :
    ‖coeff (d+j) (W*U) - coeff j U‖ ≤ b := by
  have hm : (d,j) ∈ antidiagonal (d+j) := mem_antidiagonal.mpr rfl
  rw [coeff_mul,← sum_erase_add _ _ hm,h.top,one_mul,add_sub_cancel_right]
  apply norm_sum_le_of_forall_le_of_nonneg hb
  rintro ⟨i,k⟩ hik
  obtain ⟨hne,hij⟩ := mem_erase.mp hik
  have he : i+k = d+j := mem_antidiagonal.mp hij
  by_cases hi : d < i
  · rw [h.high i hi,zero_mul,norm_zero]
    exact hb
  have hk : j < k := by
    by_contra! h
    exact hne (Prod.ext (by dsimp;omega) (by dsimp;omega))
  rw [norm_mul]
  exact (mul_le_mul (h.bounded i) (hu k hk) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem Distinguished.divide (h : Distinguished W d) (hu : Fades U) (hb : 0 ≤ b)
    (hh : ∀ n, d+t ≤ n → ‖coeff n (W*U)‖ ≤ b) :
    ∀ j, t ≤ j → ‖coeff j U‖ ≤ b := by
  intro j hj
  by_contra! hn
  obtain ⟨c,hc,hc'⟩ := exists_between hn
  obtain ⟨n,hj',hn',hi⟩ := last_large hu (hb.trans_lt hc) hc'
  have ht := h.tail_estimate (hb.trans hc.le) hi
  have hw := minus_bound (coeff (d+n) (W*U)) (coeff (d+n) (W*U)-coeff n U)
  rw [sub_sub_cancel] at hw
  exact hn'.not_ge (hw.trans (max_le ((hh _ (by omega)).trans hc.le) ht))

theorem Distinguished.divide_all (h : Distinguished W d) (hu : Fades U) (hb : 0 ≤ b)
    (hh : ∀ n, d ≤ n → ‖coeff n (W*U)‖ ≤ b) : Cap U b :=
  fun j => h.divide (t:=0) hu hb hh j (Nat.zero_le _)

end CP20.Tate
