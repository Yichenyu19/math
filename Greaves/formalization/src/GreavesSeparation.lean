import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

/-!
# Finite moment feasibility and lower reserves

This file formalizes the finite-dimensional part of R36's separation
argument, without postulating a probability distribution solving the moments.
The analytic uniform margin for the sieve kernels is a separate theorem.
-/

open scoped BigOperators
open Set

namespace GreavesSeparation

variable {I S : Type*} [Fintype I] [Fintype S]

/-- Pairing of test coefficients with a vector of moments. -/
def test (a x : I → ℝ) : ℝ := ∑ i, a i * x i

/-- The total-weight-one, exact-moment laws supported on the state type. -/
def ExactLaw (f : S → I → ℝ) (m : I → ℝ) (p : S → ℝ) : Prop :=
  (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧ ∀ i, ∑ s, p s * f s i = m i

/-- Every functional on the finite coordinate space has a coefficient vector. -/
theorem dual_apply_eq_test [DecidableEq I] (L : (I → ℝ) →L[ℝ] ℝ) (x : I → ℝ) :
    L x = test (fun i => L (Pi.single i 1)) x := by
  classical
  calc
    L x = L (∑ i, x i • Pi.single i (1 : ℝ)) := congrArg L (pi_eq_sum_univ' x)
    _ = test (fun i => L (Pi.single i 1)) x := by
      rw [map_sum]
      unfold test
      simp only [map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i hi
      exact mul_comm _ _

/-- The support-function criterion implies convex-hull membership. Taking an
existential maximizing state is equivalent to the max inequality for
finite nonempty S; it also correctly makes the condition false if S is
empty, even when I is empty. -/
theorem mem_convexHull_of_testwise
    (f : S → I → ℝ) (m : I → ℝ)
    (h : ∀ a : I → ℝ, ∃ s : S, test a m ≤ test a (f s)) :
    m ∈ convexHull ℝ (Set.range f) := by
  classical
  by_contra hnot
  have hclosed : IsClosed (convexHull ℝ (Set.range f)) :=
    (Set.finite_range f).isClosed_convexHull ℝ
  obtain ⟨L, u, hsep, hm⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hclosed hnot
  obtain ⟨s, hs⟩ := h (fun i => L (Pi.single i 1))
  rw [← dual_apply_eq_test L m, ← dual_apply_eq_test L (f s)] at hs
  have hfst := hsep (f s) (subset_convexHull ℝ _ (Set.mem_range_self s))
  exact (not_le_of_gt hfst) (hm.le.trans hs)

/-- An exact finitely supported probability law (over the given state type)
is constructed from the support-function condition. The weight extension
by zero neither injectivizes f nor assumes its columns are distinct. -/
theorem exactLaw_of_testwise
    (f : S → I → ℝ) (m : I → ℝ)
    (h : ∀ a : I → ℝ, ∃ s : S, test a m ≤ test a (f s)) :
    ∃ p : S → ℝ, ExactLaw f m p := by
  classical
  have hm := mem_convexHull_of_testwise f m h
  rw [convexHull_range_eq_exists_affineCombination] at hm
  obtain ⟨t, w, hw₀, hw, hcomb⟩ := hm
  let p : S → ℝ := fun s => if s ∈ t then w s else 0
  have hp₀ : ∀ s : S, 0 ≤ p s := by
    intro s
    by_cases hs : s ∈ t <;> simp [p, hs, hw₀]
  have hp₁ : ∑ s, p s = 1 := calc
    _ = ∑ s ∈ t, p s := (Finset.sum_subset t.subset_univ (by simp +contextual [p])).symm
    _ = 1 := by simpa [p] using hw
  have hcomb' : (∑ s ∈ t, w s • f s) = m := by
    rwa [affineCombination_eq_centerMass hw, Finset.centerMass_eq_of_sum_1 _ _ hw] at hcomb
  refine ⟨p, hp₀, hp₁, fun i => ?_⟩
  calc
    _ = ∑ s ∈ t, p s * f s i := (Finset.sum_subset t.subset_univ (by simp +contextual [p])).symm
    _ = ∑ s ∈ t, w s * f s i := by
      apply Finset.sum_congr rfl
      intro s hs
      simp [p, hs]
    _ = m i := by
      have hi := congrFun hcomb' i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi

/-- The target for the residual probability law, after fixing the required
reserves. Its denominator is positive under the hypothesis of the theorem. -/
noncomputable def residualTarget (f : S → I → ℝ) (m : I → ℝ) (r : S → ℝ) (i : I) : ℝ :=
  (m i - ∑ s, r s * f s i) / (1 - ∑ s, r s)

/-- A finite exact-moment law with each p_s ≥ r_s, obtained by solving the
residual convex-hull problem and adding the reserves back. -/
theorem exactLaw_with_reserve
    (f : S → I → ℝ) (m : I → ℝ) (r : S → ℝ)
    (hr₀ : ∀ s : S, 0 ≤ r s) (hr₁ : ∑ s, r s < 1)
    (h : ∀ a : I → ℝ, ∃ s : S, test a (residualTarget f m r) ≤ test a (f s)) :
    ∃ p : S → ℝ, ExactLaw f m p ∧ ∀ s : S, r s ≤ p s := by
  obtain ⟨q, hq₀, hq₁, hqmom⟩ := exactLaw_of_testwise f (residualTarget f m r) h
  let l : ℝ := 1 - ∑ s, r s
  have hl : 0 < l := sub_pos.mpr hr₁
  let p : S → ℝ := fun s => r s + l * q s
  have hreserve (s : S) : r s ≤ p s := le_add_of_nonneg_right (mul_nonneg hl.le (hq₀ s))
  refine ⟨p, ⟨fun s => (hr₀ s).trans (hreserve s), ?_, ?_⟩, hreserve⟩
  · simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, hq₁, mul_one, l]
    ring
  · intro i
    change ∑ s, (r s + l*q s) * f s i = _
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hqmom]
    change (∑ s, r s * f s i) + l * ((m i - ∑ s, r s * f s i) / l) = m i
    rw [mul_div_cancel₀ _ hl.ne']
    ring

#print axioms dual_apply_eq_test
#print axioms mem_convexHull_of_testwise
#print axioms exactLaw_of_testwise
#print axioms exactLaw_with_reserve

omit [Fintype S] in
theorem test_mean (t : Finset S) (q : S → ℝ) (f : S → I → ℝ) (a : I → ℝ) :
    test a (fun i => ∑ s ∈ t, q s * f s i) = ∑ s ∈ t, q s * test a (f s) := by
  unfold test
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem test_residualTarget (f : S → I → ℝ) (m : I → ℝ) (r : S → ℝ) (a : I → ℝ) :
    test a (residualTarget f m r) =
      (test a m - ∑ s, r s * test a (f s)) / (1 - ∑ s, r s) := by
  let l : ℝ := 1 - ∑ s, r s
  change (∑ i, a i * ((m i - ∑ s, r s * f s i) / l)) = _
  calc
    _ = (∑ i, a i * (m i - ∑ s, r s * f s i)) / l := by
      simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← test_mean]
      rfl

theorem test_shift [DecidableEq I] (a x : I → ℝ) (i₀ : I) (k : ℝ) :
    test (fun i => a i - if i = i₀ then k else 0) x = test a x - k * x i₀ := by
  unfold test
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul]

/-- The exact signed-margin implication used in R36 prime.tex. The ambient
law q need not be supported on the allowed states. The constant test at
i₀ is the empty packet and has value one in every ambient state. -/
theorem exactLaw_with_reserve_of_signed_margin
    (allow : Finset S) (f : S → I → ℝ) (i₀ : I)
    (hunit : ∀ s : S, f s i₀ = 1)
    (q : S → ℝ) (hq₀ : ∀ s : S, 0 ≤ q s) (hq₁ : ∑ s, q s = 1)
    (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hmargin : ∀ a : I → ℝ, (∀ s ∈ allow, test a (f s) ≤ 0) →
      (∑ s, q s * test a (f s)) ≤ -α * ∑ s, q s * |test a (f s)|) :
    ∃ p : allow → ℝ,
      ExactLaw (fun s : allow => f s.val) (fun i => ∑ s, q s * f s i) p ∧
      ∀ s : allow, α*q s.val ≤ p s := by
  classical
  let fA : allow → I → ℝ := fun s => f s.val
  let r : allow → ℝ := fun s => α*q s.val
  let m : I → ℝ := fun i => ∑ s, q s * f s i
  let z := residualTarget fA m r
  have hr₀ (s : allow) : 0 ≤ r s := mul_nonneg hα₀ (hq₀ _)
  have hr₁ : ∑ s, r s < 1 := by
    have hb : (∑ s ∈ allow, q s) ≤ 1 := by
      rw [← hq₁]
      exact Finset.sum_le_sum_of_subset_of_nonneg allow.subset_univ fun s _ _ => hq₀ s
    simp only [r, Finset.univ_eq_attach, Finset.sum_attach, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hb hα₀).trans_lt (by simpa)
  have hW (a : I → ℝ) (ha : ∀ s ∈ allow, test a (f s) ≤ 0) :
      (∑ s, q s * test a (f s)) ≤ ∑ s ∈ allow, α*q s*test a (f s) := by
    have h₁ : ∑ s ∈ allow, q s * |test a (f s)| ≤ ∑ s, q s * |test a (f s)| :=
      Finset.sum_le_sum_of_subset_of_nonneg allow.subset_univ fun s _ _ =>
        mul_nonneg (hq₀ s) (abs_nonneg _)
    calc
      _ ≤ -α * ∑ s, q s * |test a (f s)| := hmargin a ha
      _ ≤ -α * ∑ s ∈ allow, q s * |test a (f s)| :=
        mul_le_mul_of_nonpos_left h₁ (neg_nonpos.mpr hα₀)
      _ = ∑ s ∈ allow, α*q s*test a (f s) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        rw [abs_of_nonpos (ha s hs)]
        ring
  have hnonempty : allow.Nonempty := by
    by_contra h
    have he : allow = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    let a : I → ℝ := fun i => if i=i₀ then 1 else 0
    have ha (s : S) : test a (f s) = 1 := by simp [test, a, ite_mul, hunit]
    have hh := hW a (by simp [he])
    simp only [ha, mul_one, hq₁, he, Finset.sum_empty] at hh
    exact zero_lt_one.not_ge hh
  have hzu : z i₀ = 1 := by
    have hpos : 0 < 1 - ∑ s, r s := sub_pos.mpr hr₁
    change (m i₀ - ∑ s, r s * fA s i₀) / (1- ∑ s, r s) = 1
    have hu : m i₀ = 1 := by simp only [m, hunit, mul_one, hq₁]
    have hr : (∑ s, r s * fA s i₀) = ∑ s, r s := by simp only [fA, hunit, mul_one]
    rw [hu, hr, div_self hpos.ne']
  apply exactLaw_with_reserve fA m r hr₀ hr₁
  intro a
  by_contra hn
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image allow (fun s => test a (f s)) hnonempty
  let k := test a (f s)
  let b : I → ℝ := fun i => a i - if i=i₀ then k else 0
  have hhigh : k < test a z := lt_of_not_ge (fun h => hn ⟨⟨s,hs⟩,h⟩)
  have hb (s' : S) (hs' : s' ∈ allow) : test b (f s') ≤ 0 := by
    rw [test_shift, hunit, mul_one]
    exact sub_nonpos.mpr (hmax s' hs')
  have hpos : 0 < test b z := by
    rw [test_shift, hzu, mul_one]
    exact sub_pos.mpr hhigh
  have hneg : test b z ≤ 0 := by
    unfold z
    rw [test_residualTarget, test_mean Finset.univ q f b]
    have hpos' : 0 < 1 - ∑ s, r s := sub_pos.mpr hr₁
    apply div_nonpos_of_nonpos_of_nonneg _ hpos'.le
    apply sub_nonpos.mpr
    change (∑ s : S, q s * test b (f s)) ≤ ∑ s : allow,
      (fun t : S => α*q t*test b (f t)) s.val
    rw [Finset.univ_eq_attach allow]
    exact (hW b hb).trans_eq (Finset.sum_attach allow (fun t : S => α*q t*test b (f t))).symm
  exact (not_lt_of_ge hneg) hpos

#print axioms test_residualTarget
#print axioms exactLaw_with_reserve_of_signed_margin

end GreavesSeparation
