import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The bounded-column rounding step in R37, rounding.tex, Section 5.
Input: a finite Boolean matrix. Output: genuine natural-number multiplicities. -/

noncomputable section

namespace GreavesRounding

open Finset
open scoped BigOperators Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private def row (A : ι → κ → Bool) (r : ι) (x : κ → ℝ) : ℝ :=
  ∑ c, if A r c then x c else 0

private def rowCount (A : ι → κ → Bool) (r : ι) (S : Finset κ) : ℕ :=
  ∑ c ∈ S, if A r c then 1 else 0

omit [Fintype κ] in
private lemma heavy_lt_active (A : ι → κ → Bool) (L : ℕ)
    (hcol : ∀ c, ((univ : Finset ι).filter fun r => A r c).card ≤ L)
    (S : Finset κ) (hS : S.Nonempty) :
    ((univ : Finset ι).filter fun r => L < rowCount A r S).card < S.card := by
  classical
  let H : Finset ι := univ.filter fun r => L < rowCount A r S
  change H.card < S.card
  have h₁ : H.card * (L + 1) ≤ ∑ r ∈ H, rowCount A r S := by
    calc
      H.card * (L + 1) = ∑ _r ∈ H, (L + 1) := by simp
      _ ≤ _ := sum_le_sum fun r hr =>
        Nat.succ_le_of_lt (Finset.mem_filter.mp hr).2
  have h₂ : (∑ r ∈ H, rowCount A r S) ≤ S.card * L := by
    calc
      (∑ r ∈ H, rowCount A r S) ≤ ∑ r : ι, rowCount A r S :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = ∑ c ∈ S, ((univ : Finset ι).filter fun r => A r c).card := by
        unfold rowCount
        rw [sum_comm]
        apply sum_congr rfl
        intro c _
        rw [card_eq_sum_ones, sum_filter]
      _ ≤ ∑ _c ∈ S, L := sum_le_sum fun c _ => hcol c
      _ = _ := by simp
  by_contra! hn
  have hh : S.card * (L + 1) ≤ H.card * (L + 1) := Nat.mul_le_mul_right _ hn
  have hh' := hh.trans (h₁.trans h₂)
  rw [Nat.mul_add, Nat.mul_one] at hh'
  have := Finset.card_pos.mpr hS
  omega

/-- A nontrivial null vector of the heavy-row system, extended by zero
on all columns outside the chosen active set. -/
private lemma null_direction (A : ι → κ → Bool) (H : Finset ι) (S : Finset κ)
    (hHS : H.card < S.card) :
    ∃ v : κ → ℝ, (∃ c ∈ S, v c ≠ 0) ∧ (∀ c ∉ S, v c = 0) ∧
      ∀ r ∈ H, row A r v = 0 := by
  classical
  let B : Matrix (↥H) (↥S) ℝ := fun r c => if A r.val c.val then 1 else 0
  let F := B.mulVecLin
  have hN : ¬ Function.Injective F := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at h
    omega
  have hN' : ∃ a b : ↥S → ℝ, F a = F b ∧ a ≠ b := by
    by_contra! h
    exact hN h
  obtain ⟨a, b, hab, hne⟩ := hN'
  let d := a - b
  have hdN : d ≠ 0 := sub_ne_zero.mpr hne
  have hdF : F d = 0 := by simp [d, hab]
  let v : κ → ℝ := fun c => if hc : c ∈ S then d ⟨c, hc⟩ else 0
  refine ⟨v, ?_, ?_, ?_⟩
  · have hd' : ∃ c : ↥S, d c ≠ 0 := by
      by_contra! hh
      exact hdN (funext hh)
    obtain ⟨c, hc⟩ := hd'
    exact ⟨c.val, c.property, by simpa [v, c.property] using hc⟩
  · intro c hc
    simp [v, hc]
  · intro r hr
    have hz := congrFun hdF (⟨r, hr⟩ : ↥H)
    change (∑ c : ↥S, B ⟨r, hr⟩ c * d c) = 0 at hz
    unfold row
    rw [← Finset.sum_subset (s₁ := S) (s₂ := univ) (subset_univ _) (by
      intro c _ hc
      simp [v, hc])]
    rw [← Finset.sum_attach]
    change (∑ c : ↥S, if A r c.val then v c.val else 0) = 0
    convert hz using 1
    apply sum_congr rfl
    intro c _
    cases hh : A r c.val <;> simp [B, v, c.property, hh]

private def active (x : κ → ℝ) : Finset κ :=
  univ.filter fun c => 0 < x c ∧ x c < 1

private lemma mem_active (x : κ → ℝ) (c : κ) :
    c ∈ active x ↔ 0 < x c ∧ x c < 1 := by
  simp [active]

private lemma move_to_boundary (x v : κ → ℝ) (hx : ∀ c, 0 ≤ x c ∧ x c ≤ 1)
    (hv : ∀ c ∉ active x, v c = 0) (hne : ∃ c ∈ active x, v c ≠ 0) :
    ∃ t : ℝ, (∀ c, 0 ≤ x c + t * v c ∧ x c + t * v c ≤ 1) ∧
      (∀ c ∉ active x, x c + t * v c = x c) ∧
      (active fun c => x c + t * v c).card < (active x).card := by
  classical
  let Q := (active x).filter fun c => v c ≠ 0
  let bound : κ → ℝ := fun c => if 0 < v c then (1 - x c) / v c else x c / (-v c)
  have hQ : Q.Nonempty := by
    obtain ⟨c, hc, hv⟩ := hne
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, hv⟩⟩
  obtain ⟨b, hb, hmin⟩ := Q.exists_min_image bound hQ
  let t := bound b
  have hb' := Finset.mem_filter.mp hb
  have hbx := (mem_active x b).mp hb'.1
  have ht : 0 < t := by
    change 0 < bound b
    by_cases h : 0 < v b
    · simp [bound, h, div_pos (sub_pos.mpr hbx.2) h]
    · have hm : 0 < -(v b) := by
        rcases lt_trichotomy (v b) 0 with hh | hh | hh
        · exact neg_pos.mpr hh
        · exact False.elim (hb'.2 hh)
        · exact False.elim (h hh)
      simp [bound, h, div_pos hbx.1 hm]
  let y := fun c => x c + t * v c
  have hy : ∀ c, 0 ≤ y c ∧ y c ≤ 1 := by
    intro c
    by_cases hz : v c = 0
    · simpa [y, hz] using hx c
    have hc : c ∈ active x := by
      by_contra hnc
      exact hz (hv c hnc)
    have htc : t ≤ bound c := hmin c (Finset.mem_filter.mpr ⟨hc, hz⟩)
    by_cases h : 0 < v c
    · have hbound : t * v c ≤ 1 - x c := (le_div_iff₀ h).mp (by simpa [bound, h] using htc)
      have hn : 0 ≤ t * v c := mul_nonneg ht.le h.le
      exact ⟨by dsimp [y]; linarith [(hx c).1], by dsimp [y]; linarith⟩
    · have hn : 0 < -(v c) := by
        rcases lt_trichotomy (v c) 0 with hh | hh | hh
        · exact neg_pos.mpr hh
        · exact False.elim (hz hh)
        · exact False.elim (h hh)
      have hbound : t * (-v c) ≤ x c := (le_div_iff₀ hn).mp (by simpa [bound, h] using htc)
      have hm : 0 ≤ t * (-v c) := mul_nonneg ht.le hn.le
      rw [mul_neg] at hbound hm
      exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith [(hx c).2]⟩
  have hfixed : ∀ c ∉ active x, y c = x c := by
    intro c hc
    simp [y, hv c hc]
  have hsub : active y ⊆ active x := by
    intro c hc
    by_contra hnc
    exact hnc ((mem_active x c).mpr (by simpa [hfixed c hnc] using (mem_active y c).mp hc))
  have hnb : b ∉ active y := by
    intro he
    have hyb := (mem_active y b).mp he
    by_cases h : 0 < v b
    · have hstep : t * v b = 1 - x b := by
        dsimp [t, bound]
        rw [ite_eq_left h, div_mul_cancel₀ _ h.ne']
      dsimp [y] at hyb
      linarith [hyb.2]
    · have hn : 0 < -(v b) := by
        rcases lt_trichotomy (v b) 0 with hh | hh | hh
        · exact neg_pos.mpr hh
        · exact False.elim (hb'.2 hh)
        · exact False.elim (h hh)
      have hstep : t * (-v b) = x b := by
        dsimp [t, bound]
        rw [ite_eq_right h, div_mul_cancel₀ _ hn.ne']
      rw [mul_neg] at hstep
      dsimp [y] at hyb
      linarith [hyb.1]
  have hs : active y ⊂ active x := Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun h => hnb (h.symm ▸ hb'.1)⟩
  exact ⟨t, hy, hfixed, card_lt_card hs⟩

omit [Fintype ι] in
/-- On a light row the change is bounded without further linear constraints:
only the active entries can vary and each varies by at most one. -/
private lemma light_row (A : ι → κ → Bool) (r : ι) (x y : κ → ℝ)
    (hx : ∀ c, 0 ≤ x c ∧ x c ≤ 1) (hy : ∀ c, 0 ≤ y c ∧ y c ≤ 1)
    (hfixed : ∀ c ∉ active x, y c = x c) :
    |row A r y - row A r x| ≤ (rowCount A r (active x) : ℝ) := by
  classical
  have hsum : row A r y - row A r x =
      ∑ c ∈ active x, if A r c then y c - x c else 0 := by
    unfold row
    rw [← sum_sub_distrib]
    rw [← sum_subset (s₁ := active x) (s₂ := univ) (subset_univ _) (by
      intro c _ hc
      simp [hfixed c hc])]
    apply sum_congr rfl
    intro c _
    cases hh : A r c <;> simp
  rw [hsum]
  calc
    _ ≤ ∑ c ∈ active x, |if A r c then y c - x c else 0| := abs_sum_le_sum_abs ..
    _ ≤ ∑ c ∈ active x, if A r c then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro c _
      cases hh : A r c
      · simp
      · simp only [ite_true, abs_le]
        constructor <;> linarith [(hx c).1, (hx c).2, (hy c).1, (hy c).2]
    _ = _ := by
      unfold rowCount
      push_cast
      apply sum_congr rfl
      intro c _
      cases h : A r c <;> simp

private theorem cube_round (A : ι → κ → Bool) (L : ℕ)
    (hcol : ∀ c, ((univ : Finset ι).filter fun r => A r c).card ≤ L)
    (x : κ → ℝ) (hx : ∀ c, 0 ≤ x c ∧ x c ≤ 1) :
    ∃ y : κ → ℝ, (∀ c, y c = 0 ∨ y c = 1) ∧
      (∀ c ∉ active x, y c = x c) ∧
      ∀ r, |row A r y - row A r x| ≤ (L : ℝ) := by
  classical
  generalize he : (active x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hS : (active x).Nonempty
    · let H := (univ : Finset ι).filter fun r => L < rowCount A r (active x)
      obtain ⟨v, vne, vzero, vrow⟩ := null_direction A H (active x)
        (heavy_lt_active A L hcol (active x) hS)
      obtain ⟨t, hz, hzfixed, hsmall⟩ := move_to_boundary x v hx vzero vne
      let z : κ → ℝ := fun c => x c + t * v c
      have hsmaller : (active z).card < n := he ▸ hsmall
      obtain ⟨y, hy, hyfixed, hyr⟩ := ih (active z).card hsmaller z hz rfl
      have hfixed : ∀ c ∉ active x, y c = x c := by
        intro c hc
        have hcz : c ∉ active z := by
          intro hcz
          have hf : z c = x c := hzfixed c hc
          exact hc ((mem_active x c).mpr (by simpa [hf] using (mem_active z c).mp hcz))
        exact (hyfixed c hcz).trans (hzfixed c hc)
      refine ⟨y, hy, hfixed, ?_⟩
      intro r
      by_cases hH : r ∈ H
      · have hzrow : row A r z = row A r x + t * row A r v := by
          classical
          unfold row
          rw [mul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intro c _
          cases hh : A r c <;> simp [z]
        rw [vrow r hH, mul_zero, add_zero] at hzrow
        simpa only [hzrow] using hyr r
      · have hrow : rowCount A r (active x) ≤ L := by simpa [H] using hH
        have hy' : ∀ c, 0 ≤ y c ∧ y c ≤ 1 := by
          intro c
          rcases hy c with hh|hh <;> simp [hh]
        exact (light_row A r x y hx hy' hfixed).trans (by exact_mod_cast hrow)
    · refine ⟨x, ?_, fun _ _ => rfl, fun _ => by simp⟩
      intro c
      have hnc : c ∉ active x := fun h => hS ⟨c, h⟩
      have hnot := mt (mem_active x c).mpr hnc
      rcases hx c with ⟨hl, hu⟩
      rcases eq_or_lt_of_le hl with h | h
      · exact Or.inl h.symm
      · exact Or.inr (le_antisymm hu (le_of_not_gt fun hh => hnot ⟨h, hh⟩))

/-- R37 bounded-column rounding. Every row sum is preserved to within L,
even when rows describing distinct reconstruction classes and long divisors
are rounded in one joint system. -/
theorem bounded_column_rounding (A : ι → κ → Bool) (L : ℕ)
    (hcol : ∀ c, ((univ : Finset ι).filter fun r => A r c).card ≤ L)
    (multiplicity : κ → ℝ) (hn : ∀ c, 0 ≤ multiplicity c) :
    ∃ rounded : κ → ℕ, ∀ r,
      |(∑ c, if A r c then (rounded c : ℝ) else 0) -
        (∑ c, if A r c then multiplicity c else 0)| ≤ (L : ℝ) := by
  classical
  let f : κ → ℕ := fun c => ⌊multiplicity c⌋₊
  let x : κ → ℝ := fun c => multiplicity c - f c
  have hx : ∀ c, 0 ≤ x c ∧ x c ≤ 1 := by
    intro c
    have h₁ := Nat.floor_le (hn c)
    have h₂ := Nat.lt_floor_add_one (multiplicity c)
    exact ⟨sub_nonneg.mpr h₁, by dsimp [x, f]; linarith⟩
  obtain ⟨y, hy, _, herr⟩ := cube_round A L hcol x hx
  let b : κ → ℕ := fun c => if y c = 1 then 1 else 0
  have hb (c : κ) : (b c : ℝ) = y c := by
    rcases hy c with h|h <;> simp [b, h]
  refine ⟨fun c => f c + b c, ?_⟩
  intro r
  have h₁ : (∑ c, if A r c then ((f c + b c : ℕ) : ℝ) else 0) =
      (∑ c, if A r c then (f c : ℝ) else 0) + row A r y := by
    rw [row, ← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    cases hh : A r c <;> simp [hb]
  have h₂ : (∑ c, if A r c then multiplicity c else 0) =
      (∑ c, if A r c then (f c : ℝ) else 0) + row A r x := by
    rw [row, ← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    cases hh : A r c <;> simp [x]
  rw [h₁, h₂]
  convert herr r using 2; ring

#print axioms bounded_column_rounding

/-- A single simultaneous rounding for per-class short counts and joint
long counts. The column bound is derived from the number of divisors of
the column's positive rough part, not assumed separately for this matrix.
This is the exact row indexing of the bulk rounding in R37. -/
theorem joint_divisor_rounding {υ : Type*} [Fintype υ] [DecidableEq υ]
    (group : κ → υ) (value : κ → ℕ) (X L : ℕ)
    (hpos : ∀ c, 0 < value c) (hdiv : ∀ c, (value c).divisors.card ≤ L)
    (w : κ → ℝ) (hw : ∀ c, 0 ≤ w c) :
    ∃ u : κ → ℕ,
      (∀ g d, 0 < d → d ≤ X →
        |(∑ c, if group c = g ∧ d ∣ value c then (u c : ℝ) else 0) -
          (∑ c, if group c = g ∧ d ∣ value c then w c else 0)| ≤ (L : ℝ)) ∧
      (∀ d, X < d →
        |(∑ c, if d ∣ value c then (u c : ℝ) else 0) -
          (∑ c, if d ∣ value c then w c else 0)| ≤ (L : ℝ)) := by
  classical
  let M : ℕ := ∑ c, value c
  have hM (c : κ) : value c ≤ M := single_le_sum (fun a _ => Nat.zero_le (value a)) (mem_univ c)
  let R := (υ × Fin (X + 1)) ⊕ Fin (M + 1)
  let dval : R → ℕ := Sum.elim (fun gd => gd.2.val) Fin.val
  let entry : R → κ → Prop := fun r c => match r with
    | .inl gd => group c = gd.1 ∧ 0 < gd.2.val ∧ gd.2.val ∣ value c
    | .inr d => X < d.val ∧ d.val ∣ value c
  let A : R → κ → Bool := fun r c => decide (entry r c)
  have hcol (c : κ) : ((univ : Finset R).filter fun r => A r c).card ≤ L := by
    refine (Finset.card_le_card_of_injOn dval ?_ ?_).trans (hdiv c)
    · intro r hr
      have hm : entry r c := of_decide_eq_true (Finset.mem_filter.mp hr).2
      apply Nat.mem_divisors.mpr
      refine ⟨?_, (hpos c).ne'⟩
      cases r with
      | inl p => exact hm.2.2
      | inr q => exact hm.2
    · intro a ha b hb hab
      have hma : entry a c := of_decide_eq_true (Finset.mem_filter.mp ha).2
      have hmb : entry b c := of_decide_eq_true (Finset.mem_filter.mp hb).2
      cases a with
      | inl p =>
        cases b with
        | inl q =>
          exact congrArg Sum.inl (Prod.ext (hma.1.symm.trans hmb.1) (Fin.ext hab))
        | inr q =>
          have hp := p.2.isLt
          have hq : X < q.val := hmb.1
          change p.2.val = q.val at hab
          omega
      | inr p =>
        cases b with
        | inl q =>
          have hp : X < p.val := hma.1
          have hq := q.2.isLt
          change p.val = q.2.val at hab
          omega
        | inr q => exact congrArg Sum.inr (Fin.ext hab)
  obtain ⟨u, hu⟩ := bounded_column_rounding A L hcol w hw
  refine ⟨u, ?_, ?_⟩
  · intro g d hd hX
    let r : R := .inl (g, ⟨d, Nat.lt_succ_of_le hX⟩)
    have he (c : κ) : entry r c ↔ (group c = g ∧ d ∣ value c) := by
      change (group c = g ∧ 0 < d ∧ d ∣ value c) ↔ _
      simp [hd]
    simpa only [A, decide_eq_true_eq, he] using hu r
  · intro d hX
    by_cases hm : d ≤ M
    · simpa [A, entry, hX] using hu (.inr ⟨d, Nat.lt_succ_of_le hm⟩)
    · have hnone (c : κ) : ¬d ∣ value c :=
        fun hc => hm ((Nat.le_of_dvd (hpos c) hc).trans (hM c))
      simp [hnone]

#print axioms joint_divisor_rounding

end GreavesRounding

#print axioms GreavesRounding.heavy_lt_active

#print axioms GreavesRounding.null_direction

#print axioms GreavesRounding.mem_active

#print axioms GreavesRounding.move_to_boundary

#print axioms GreavesRounding.light_row

#print axioms GreavesRounding.cube_round
