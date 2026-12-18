import CP20.GaussStability

/-!
# Gauss preparation for a polynomial, with multiplicity

The finite step uses a product of *all* roots in the unit disc,
including repetitions. The unit tail is controlled by monic division.
-/
noncomputable section
open IsUltrametricDist PowerSeries Filter Topology Finset
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] {W U A : PowerSeries K} {d : ℕ} {η : ℝ}

structure Shape (A : PowerSeries K) (d : ℕ) (η : ℝ) : Prop where
  bounded : Cap A 1
  top : ‖coeff d A‖ = 1
  high : ∀ i, d < i → ‖coeff i A‖ ≤ η
  vanish : Fades A
  small : η < 1
  nonneg : 0 ≤ η

theorem Shape.truncated (h : Shape A d η) {N : ℕ} (hn : d < N) :
    Shape (↑(trunc N A) : PowerSeries K) d η where
  bounded := cap_of_trunc h.bounded N
  top := by rw [coeff_coe_trunc_of_lt hn,h.top]
  high := by
    intro i hi
    rw [Polynomial.coeff_coe,coeff_trunc]
    split
    · exact h.high _ hi
    rw [norm_zero]
    exact h.nonneg
  vanish := fades_poly _
  small := h.small
  nonneg := h.nonneg

theorem Shape.peak {P : K[X]} (h : Shape (P : PowerSeries K) d η) :
    Disc.Peak P d 1 :=
  ⟨zero_lt_one,by simpa only [Polynomial.coeff_coe] using h.top,
    fun i => by simpa only [Polynomial.coeff_coe] using h.bounded i,
    fun i hi => by simpa only [Polynomial.coeff_coe] using (h.high _ hi).trans_lt h.small⟩

variable [IsUltrametricDist K]

theorem prepare_from_factor (h : Shape (W*U) d η) (hw : Distinguished W d)
    (hu : Fades U) : Prepared W U d η := by
  have ht : ∀ n, 0 < n → ‖coeff n U‖ ≤ η :=
    hw.divide (t:=1) hu h.nonneg (fun i hi => h.high _ hi)
  have hh := hw.tail_estimate h.nonneg ht
  rw [Nat.add_zero,coeff_zero_eq_constantCoeff_apply] at hh
  have hh' : ‖coeff d (W*U)-constantCoeff U‖ < ‖coeff d (W*U)‖ :=
    (hh.trans_lt h.small).trans_eq h.top.symm
  have he := norm_add_eq_max_of_norm_ne_norm (show ‖coeff d (W*U)‖ ≠
      ‖-(coeff d (W*U)-constantCoeff U)‖ by rw [norm_neg];exact hh'.ne')
  rw [← sub_eq_add_neg,sub_sub_cancel,norm_neg,max_eq_left hh'.le,h.top] at he
  exact ⟨hw,he,ht,hu,h.small,h.nonneg⟩

theorem roots_factor (l : List K) (h : ∀ x ∈ l, ‖x‖ ≤ 1) :
    Distinguished (((l.map fun x => Polynomial.X-Polynomial.C x).prod : K[X]) :
      PowerSeries K) l.length := by
  have hh : (l.map fun x => Polynomial.X-Polynomial.C x).prod.Monic ∧
      (l.map fun x => Polynomial.X-Polynomial.C x).prod.natDegree = l.length := by
    clear h
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons,List.prod_cons]
      refine ⟨(Polynomial.monic_X_sub_C x).mul ih.1,?_⟩
      rw [(Polynomial.monic_X_sub_C x).natDegree_mul ih.1,
        Polynomial.natDegree_X_sub_C,ih.2,List.length_cons,add_comm]
  refine ⟨?_,?_,?_⟩
  · clear hh
    induction l with
    | nil => rw [List.map_nil,List.prod_nil,Polynomial.coe_one];exact Cap.one
    | cons x l ih =>
      have hp : Cap (X : PowerSeries K) 1 := by
        intro i
        rw [coeff_X]
        split <;> simp
      have hc := hp.sub ((Cap.C x).mono (h x (by simp)))
      rw [max_self] at hc
      rw [List.map_cons,List.prod_cons,Polynomial.coe_mul,Polynomial.coe_sub,
        Polynomial.coe_C,Polynomial.coe_X]
      simpa using hc.mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
  · rw [Polynomial.coeff_coe,← hh.2,hh.1.coeff_natDegree]
  intro i hi
  rw [Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (hh.2.trans_lt hi)

theorem polynomial_preparation [IsAlgClosed K] {P : K[X]}
    (h : Shape (P : PowerSeries K) d η) :
    ∃ W U : PowerSeries K, Prepared W U d η ∧ (P : PowerSeries K) = W*U := by
  let l := P.roots.toList
  let t := l.filter (fun z => decide (‖z‖ ≤ 1))
  let F := (t.map fun x => Polynomial.X-Polynomial.C x).prod
  have hn : P ≠ 0 := by
    intro he
    have hh := h.top
    simp [he] at hh
  have hl : (↑l : Multiset K) = P.roots := Multiset.coe_toList _
  have he := Roots.list_factor hl
  obtain ⟨M,hM⟩ := Disc.peak_product l
  have hcard : t.length = d := by
    have hh := hM.scale (Polynomial.leadingCoeff_ne_zero.mpr hn)
    rw [← he] at hh
    exact hh.unique h.peak
  have ht : Distinguished (F : PowerSeries K) d := by
    rw [← hcard]
    exact roots_factor t (fun _ h' => of_decide_eq_true (List.mem_filter.mp h').2)
  have hd : F ∣ P := by
    rw [he]
    exact dvd_mul_of_dvd_right (List.Sublist.prod_dvd_prod
      (List.Sublist.map _ List.filter_sublist)) _
  obtain ⟨Q,hQ⟩ := hd
  have h' : (P : PowerSeries K) = F* (Q : PowerSeries K) := by
    rw [hQ,Polynomial.coe_mul]
  rw [h'] at h
  exact ⟨F,Q,prepare_from_factor h ht (fades_poly _),h'⟩

end CP20.Tate
