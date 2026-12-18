import CP20.DividedMoments

/-!
# Counting the unit-disc roots of a polynomial

The largest index attaining the Gauss norm increases by one for an
inside root and does not change for an outside root. The proof uses
coefficient inequalities only.
-/
noncomputable section
open scoped Classical
open Polynomial IsUltrametricDist
namespace CP20.Disc
variable {K : Type} [NormedField K] {P Q : K[X]} {d e : ℕ} {M N : ℝ}

structure Peak (P : K[X]) (d : ℕ) (M : ℝ) : Prop where
  pos : 0 < M
  attain : ‖P.coeff d‖ = M
  bound : ∀ i, ‖P.coeff i‖ ≤ M
  after : ∀ i, d < i → ‖P.coeff i‖ < M

theorem Peak.unique (hp : Peak P d M) (hq : Peak P e N) : d = e := by
  rcases lt_trichotomy d e with h|h|h
  · exact False.elim ((hp.after _ h).not_ge (hp.attain.symm.le.trans
      ((hq.bound _).trans hq.attain.symm.le)))
  · exact h
  exact False.elim ((hq.after _ h).not_ge (hq.attain.symm.le.trans
    ((hp.bound _).trans hp.attain.symm.le)))

theorem Peak.shift (h : Peak P d M) : Peak (X*P) (d+1) M where
  pos := h.pos
  attain := by rw [coeff_X_mul,h.attain]
  bound := by
    intro i
    cases i with
    | zero => simpa using h.pos.le
    | succ i => rw [coeff_X_mul];exact h.bound _
  after := by
    intro i hi
    cases i with
    | zero => omega
    | succ i => rw [coeff_X_mul];exact h.after _ (by omega)

theorem Peak.scale (h : Peak P d M) {x : K} (hx : x ≠ 0) :
    Peak (C x*P) d (‖x‖*M) where
  pos := mul_pos (norm_pos_iff.mpr hx) h.pos
  attain := by rw [coeff_C_mul,norm_mul,h.attain]
  bound := fun i => by
    rw [coeff_C_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (h.bound i) (norm_nonneg _)
  after := fun i hi => by
    rw [coeff_C_mul,norm_mul]
    exact mul_lt_mul_of_pos_left (h.after i hi) (norm_pos_iff.mpr hx)

variable [IsUltrametricDist K]

theorem Peak.add (hp : Peak P d M) (hQ : ∀ i, ‖Q.coeff i‖ ≤ M)
    (hQ' : ∀ i, d ≤ i → ‖Q.coeff i‖ < M) : Peak (P+Q) d M where
  pos := hp.pos
  attain := by
    have he := (hQ' d le_rfl).trans_eq hp.attain.symm
    rw [coeff_add,norm_add_eq_max_of_norm_ne_norm he.ne',max_eq_left he.le,hp.attain]
  bound := fun i => by
    rw [coeff_add]
    exact (norm_add_le_max _ _).trans (max_le (hp.bound i) (hQ i))
  after := fun i hi => by
    rw [coeff_add]
    exact (norm_add_le_max _ _).trans_lt (max_lt (hp.after i hi) (hQ' i hi.le))

theorem Peak.inside (h : Peak P d M) {x : K} (hx : ‖x‖ ≤ 1) :
    Peak ((X-C x)*P) (d+1) M := by
  rw [sub_eq_add_neg,← map_neg,add_mul]
  apply h.shift.add
  · intro i
    rw [coeff_C_mul,norm_mul,norm_neg]
    exact (mul_le_mul hx (h.bound i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  intro i hi
  rw [coeff_C_mul,norm_mul,norm_neg]
  exact ((mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_eq (one_mul _)).trans_lt
    (h.after i hi)

theorem Peak.outside (h : Peak P d M) {x : K} (hx : 1 < ‖x‖) :
    Peak ((X-C x)*P) d (‖x‖*M) := by
  have he : M < ‖x‖*M := lt_mul_of_one_lt_left h.pos hx
  have hn : -x ≠ 0 := neg_ne_zero.mpr (norm_pos_iff.mp (zero_lt_one.trans hx))
  have hh := h.scale hn
  rw [norm_neg] at hh
  rw [sub_eq_add_neg,← map_neg,add_mul,add_comm]
  exact hh.add (fun i => (h.shift.bound i).trans he.le) (fun i _ => (h.shift.bound i).trans_lt he)

theorem peak_product (l : List K) :
    ∃ M : ℝ, Peak (l.map (fun x => X-C x)).prod
      (l.filter (fun z => decide (‖z‖ ≤ 1))).length M := by
  induction l with
  | nil =>
    refine ⟨1,?_⟩
    simp only [List.map_nil,List.prod_nil,List.filter_nil,List.length_nil]
    refine ⟨zero_lt_one,by simp,?_,?_⟩
    · intro i
      rw [coeff_one]
      split <;> simp
    intro i hi
    rw [coeff_one,ite_eq_right (by omega),norm_zero]
    exact zero_lt_one
  | cons x l ih =>
    obtain ⟨M,hm⟩ := ih
    rw [List.map_cons,List.prod_cons,List.filter_cons]
    by_cases hx : ‖x‖ ≤ 1
    · rw [ite_eq_left (decide_eq_true hx),List.length_cons]
      exact ⟨M,hm.inside hx⟩
    rw [ite_eq_right (by simpa using hx)]
    exact ⟨_,hm.outside (lt_of_not_ge hx)⟩

theorem polynomial_count [IsAlgClosed K] (hp : Peak P d M) (hs : P.Separable) :
    ∃ S : Finset K, S.card = d ∧ ∀ z, z ∈ S ↔ ‖z‖ ≤ 1 ∧ P.IsRoot z := by
  let l := P.roots.toList
  have hl : (↑l : Multiset K) = P.roots := Multiset.coe_toList _
  have hd : l.Nodup := Multiset.coe_nodup.mp (hl.symm ▸ nodup_roots hs)
  let t := l.filter (fun z => decide (‖z‖ ≤ 1))
  obtain ⟨N,hn⟩ := peak_product l
  have hh : Peak P t.length (‖P.leadingCoeff‖ * N) := by
    have he := hn.scale (leadingCoeff_ne_zero.mpr hs.ne_zero)
    rw [← Roots.list_factor hl] at he
    exact he
  refine ⟨t.toFinset,(List.toFinset_card_of_nodup (hd.filter _)).trans (hh.unique hp),?_⟩
  intro z
  simp only [t,l,List.mem_toFinset,List.mem_filter,Multiset.mem_toList,mem_roots hs.ne_zero,
    decide_eq_true_eq,and_comm]

end CP20.Disc
