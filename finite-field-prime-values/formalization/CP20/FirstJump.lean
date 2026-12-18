import CP20.WildLine

/-!
# First odd test: the actual sheetwise trace sums vanish up to the jump,
# and a legal coefficient family detects the jump
-/
noncomputable section
open Finset PowerSeries
open scoped Polynomial
namespace CP20.Wild
variable {K ι : Type} [Field K] {a : K} {m i j r n u s : ℕ}
variable {H : Finset ι} {y c : ι → K} {F : K[X]} {Y : ι → PowerSeries K}

def sheetTrace (F : K[X]) (j : ℕ) (y c : ι → K) (H : Finset ι) :=
  ∑ b ∈ H, (((F-Polynomial.C (y b)).roots.toList.map
    (fun z => z^(2^j)*(Polynomial.derivative F).eval z)).sum)/c b

variable [CharP K 2] [IsAlgClosed K]

theorem sheet_trace (hf : F.natDegree = m) (hp : 0 < m) (he : 2 ∣ m)
    (hj : 0 < j) (hr : 2^j+(m-1) < 2*m*r) :
    sheetTrace F j y c H = ∑ k ∈ range r, M y c H k * Tcoeff (rev m F) m j k := by
  rw [sheetTrace,← weighted_sheets]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [T_trace (y:=y b) (Multiset.coe_toList _) hf hp he hj hr]

theorem trace_prejump (hf : F.natDegree = m) (hp : 0 < m) (he : 2 ∣ m)
    (hi : First y c H i) (hj : j < jump m i) : sheetTrace F j y c H = 0 := by
  by_cases hz : j = 0
  · subst j
    have h0 := hi.lower 0 hi.pos
    rw [M_zero] at h0
    unfold sheetTrace
    have ht (b : ι) := Tzero_trace (y:=y b) (Multiset.coe_toList _) hf hp he
    simp only [pow_zero,pow_one,ht,div_eq_mul_inv,← Finset.mul_sum]
    rw [show ∑ b ∈ H, (c b)⁻¹ = 0 from h0,mul_zero]
  have hr : 2^j+(m-1) < 2*m*(2^j+m) := by
    have ht := Nat.le_mul_of_pos_left (2^j+m) (show 0 < 2*m by omega)
    omega
  rw [sheet_trace hf hp he (Nat.pos_of_ne_zero hz) hr,← weighted_sheets,
    earlier_vanish hi hp hj]

theorem first_line (ha : a ≠ 0) (hp : 0 < m) (he : 2 ∣ m)
    (hi : First y c H i) (his : i < s) (hu : 2^u ∣ m) (hs : 10^5*s^2 < 2^u) :
    ∃ F p : K[X], Allowed F a m ∧ p ≠ 0 ∧ (∀ n, 2 ∣ n → p.coeff n = 0) ∧
      ∀ x : K, Allowed (F.scaleRoots x) a m ∧
        sheetTrace (F.scaleRoots x) (jump m i) y c H = p.eval x := by
  let j := jump m i
  let r := 2^j+m
  obtain ⟨F,hF,hT⟩ := jump_nonzero ha hp he hi.pos his hu hs
  have hj := jump_pos hp hi.pos
  have hr : 2^j+(m-1) < 2*m*r := by
    have ht := Nat.le_mul_of_pos_left r (show 0 < 2*m by omega)
    unfold r at *
    omega
  have hi' : i < r := by
    have h1 := weight_jump hp hi.pos
    by_contra! h
    have h2 := Nat.mul_le_mul_left (2*m) h
    unfold j at hr
    omega
  refine ⟨F,traceLine (rev m F) m j y c H r,hF,?_,fun _ h => line_odd he hp hj h,
    fun x => ⟨hF.scale x,?_⟩⟩
  · intro h
    have ht := line_detect hi hp he hi' hT
    rw [show traceLine (rev m F) m (jump m i) y c H r = _ from h,Polynomial.coeff_zero] at ht
    contradiction
  rw [sheet_trace (hF.scale x).degree hp he hj hr,rev_scale hF.degree,
    line_eval (rev_ne hF.degree hp)]

theorem paper_first_jump (ha : a ≠ 0) (hp : 0 < m) (he : 2 ∣ m)
    (hy : Set.InjOn (J Y 0) H) (hc : ∀ b ∈ H, J Y 1 b ≠ 0)
    (hh : H.Nonempty) (hv : Vseries Y H = 0) (his : H.card ≤ s)
    (hu : 2^u ∣ m) (hs : 10^5*s^2 < 2^u) :
    ∃ i, First (J Y 0) (J Y 1) H i ∧
      (∀ F : K[X], F.natDegree = m → ∀ j, j < jump m i →
        sheetTrace F j (J Y 0) (J Y 1) H = 0) ∧
      ∃ F p : K[X], Allowed F a m ∧ p ≠ 0 ∧ (∀ n, 2 ∣ n → p.coeff n = 0) ∧
        ∀ x : K, Allowed (F.scaleRoots x) a m ∧
          sheetTrace (F.scaleRoots x) (jump m i) (J Y 0) (J Y 1) H = p.eval x := by
  obtain ⟨i,hi,_⟩ := sheet_first hy hc hh hv
  exact ⟨i,hi,fun _ hF j hj => trace_prejump hF hp he hi hj,
    first_line ha hp he hi (hi.lt.trans_le his) hu hs⟩

end CP20.Wild
