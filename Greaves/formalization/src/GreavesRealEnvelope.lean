import GreavesRealMobius
import Mathlib.Analysis.Complex.Exponential

open scoped BigOperators

namespace GreavesRealTail

variable {α : Type*} [DecidableEq α]

def productWeight (w : α → ℝ) (T : Finset α) : ℝ := ∏ p ∈ T, w p

theorem productWeight_nonneg (w : α → ℝ) (hw : ∀ p, 0 ≤ w p) (T : Finset α) :
    0 ≤ productWeight w T := Finset.prod_nonneg fun p _ => hw p

theorem finDiff_vanish_gt_two
    (x : α → ℝ) (hx : ∀ p, 0 ≤ x p) (ψ : ℝ → ℝ)
    (hψ : ∀ t ≥ (2:ℝ), ψ t = 0) (P : Finset α) {t : ℝ} (ht : 2 ≤ t) :
    finDiff x ψ P t = 0 := by
  apply Finset.sum_eq_zero
  intro Q _
  have hn : 0 ≤ ∑ q ∈ Q, x q := Finset.sum_nonneg fun q _ => hx q
  rw [hψ _ (by linarith), mul_zero]

theorem exponential_productWeight
    (w x : α → ℝ) (T : Finset α) :
    productWeight (fun p => Real.exp (x p) * w p) T =
      Real.exp (totalSize x T) * productWeight w T := by
  simp [productWeight, totalSize, Real.exp_sum, Finset.prod_mul_distrib]

/-- The analytic input hcost is the uniform finite-difference cost on
the entire family. The result is the absolute exponential moment, with the
coefficient test and cutoff support stated explicitly. -/
theorem level_exponential_envelope
    (w x : α → ℝ) (hw : ∀ p, 0 ≤ w p) (hx : ∀ p, 0 ≤ x p)
    (F : Finset α → ℝ) (ψ : ℝ → ℝ) (S : Finset α) (C : ℝ)
    (hψ₁ : ∀ t ≤ (1:ℝ), ψ t = 1)
    (hψ₂ : ∀ t ≥ (2:ℝ), ψ t = 0)
    (hlevel : ∀ B ⊆ S, 1 < totalSize x B → subPacketCoeff F B = 0)
    (hcost : ∀ t, ∑ P ∈ S.powerset,
      productWeight (fun p => Real.exp (x p)*w p) P * |finDiff x ψ P t| ≤ C) :
    (∑ T ∈ S.powerset, Real.exp (totalSize x T) * productWeight w T * |F T|)
    ≤ Real.exp 2 * C *
        ∑ A ∈ S.powerset.filter (fun A => totalSize x A ≤ 2), productWeight w A * |F A| := by
  classical
  let η : α → ℝ := fun p => Real.exp (x p)*w p
  have hη : ∀ p, 0 ≤ η p := fun p => mul_nonneg (Real.exp_nonneg _) (hw p)
  have hcost' (A : Finset α) : (∑ J ∈ (S \ A).powerset,
        productWeight η J * |finDiff x ψ J (totalSize x A)|) ≤ C := by
    refine le_trans ?_ (hcost (totalSize x A))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro J hJ
      exact Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hJ).trans Finset.sdiff_subset)
    · intro J _ _
      exact mul_nonneg (productWeight_nonneg η hη J) (abs_nonneg _)
  have hpoint (T : Finset α) (hT : T ∈ S.powerset) :
      |F T| ≤ ∑ A ∈ T.powerset, |F A| * |finDiff x ψ (T \ A) (totalSize x A)| := by
    rw [level_mobius_real_difference F x ψ T hψ₁
      (fun B hB => hlevel B (hB.trans (Finset.mem_powerset.mp hT)))]
    simpa [abs_mul] using
      (Finset.abs_sum_le_sum_abs (fun A => F A * finDiff x ψ (T \ A) (totalSize x A)) T.powerset)
  have hzero (A : Finset α) (hA : ¬ totalSize x A ≤ 2) :
      (∑ J ∈ (S \ A).powerset, productWeight η J * |finDiff x ψ J (totalSize x A)|) = 0 := by
    apply Finset.sum_eq_zero
    intro J _
    rw [finDiff_vanish_gt_two x hx ψ hψ₂ _ (lt_of_not_ge hA).le, abs_zero, mul_zero]
  have hsum (A : Finset α) :
      productWeight η A * |F A| *
          (∑ J ∈ (S \ A).powerset,
            productWeight η J * |finDiff x ψ J (totalSize x A)|) ≤
          if totalSize x A ≤ 2 then Real.exp 2 * C * (productWeight w A * |F A|)
          else 0 := by
    by_cases hs : totalSize x A ≤ 2
    · rw [if_pos hs, exponential_productWeight]
      have hC : 0 ≤ C :=
        le_trans (Finset.sum_nonneg (fun J _ =>
          mul_nonneg (productWeight_nonneg η hη J) (abs_nonneg _))) (hcost' A)
      have hbase : 0 ≤ productWeight w A * |F A| :=
        mul_nonneg (productWeight_nonneg w hw A) (abs_nonneg _)
      calc
        _ = (Real.exp (totalSize x A) * (productWeight w A * |F A|)) *
            (∑ J ∈ (S \ A).powerset,
              productWeight η J * |finDiff x ψ J (totalSize x A)|) := by ring
        _ ≤ (Real.exp (totalSize x A) * (productWeight w A * |F A|)) * C :=
            mul_le_mul_of_nonneg_left (hcost' A) (mul_nonneg (Real.exp_nonneg _) hbase)
        _ ≤ (Real.exp 2 * (productWeight w A * |F A|)) * C :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs) hbase) hC
        _ = _ := by ring
    · rw [ite_eq_right hs, hzero A hs, mul_zero]
  calc
    _ = ∑ T ∈ S.powerset, productWeight η T * |F T| := by
      apply Finset.sum_congr rfl
      intro T _
      rw [exponential_productWeight]
    _ ≤ ∑ T ∈ S.powerset, ∑ A ∈ T.powerset, productWeight η T *
          (|F A| * |finDiff x ψ (T \ A) (totalSize x A)|) := by
      apply Finset.sum_le_sum
      intro T hT
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hpoint T hT) (productWeight_nonneg η hη T)
    _ = ∑ A ∈ S.powerset, ∑ J ∈ (S \ A).powerset,
         productWeight η (A ∪ J) *
          (|F A| * |finDiff x ψ ((A ∪ J) \ A) (totalSize x A)|) :=
      sum_packet_triangle _ _
    _ = ∑ A ∈ S.powerset, productWeight η A * |F A| *
        (∑ J ∈ (S \ A).powerset,
          productWeight η J * |finDiff x ψ J (totalSize x A)|) := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J hJ
      have hj := (Finset.subset_sdiff.mp (Finset.mem_powerset.mp hJ)).2.symm
      rw [Finset.union_sdiff_cancel_left hj]
      simp only [productWeight, Finset.prod_union hj]
      ring
    _ ≤ ∑ A ∈ S.powerset,
        if totalSize x A ≤ 2 then Real.exp 2 * C * (productWeight w A * |F A|)
        else 0 := Finset.sum_le_sum fun A _ => hsum A
    _ = _ := by rw [← Finset.sum_filter, Finset.mul_sum]

theorem level_uniform_tail
    (w x : α → ℝ) (hw : ∀ p, 0 ≤ w p) (hx : ∀ p, 0 ≤ x p)
    (F : Finset α → ℝ) (ψ : ℝ → ℝ) (S : Finset α) (C L : ℝ)
    (hψ₁ : ∀ t ≤ (1:ℝ), ψ t = 1) (hψ₂ : ∀ t ≥ (2:ℝ), ψ t = 0)
    (hlevel : ∀ B ⊆ S, 1 < totalSize x B → subPacketCoeff F B = 0)
    (hcost : ∀ t, ∑ P ∈ S.powerset,
      productWeight (fun p => Real.exp (x p)*w p) P * |finDiff x ψ P t| ≤ C) :
    (∑ T ∈ S.powerset.filter (fun T => L < totalSize x T), productWeight w T * |F T|)
    ≤ Real.exp (-L) * (Real.exp 2 * C) *
        ∑ A ∈ S.powerset.filter (fun A => totalSize x A ≤ 2), productWeight w A * |F A| := by
  classical
  have h (T : Finset α) (hT : L < totalSize x T) :
      productWeight w T * |F T| ≤
        Real.exp (-L) * (Real.exp (totalSize x T) * productWeight w T * |F T|) := by
    have hb : 0 ≤ productWeight w T * |F T| :=
      mul_nonneg (productWeight_nonneg w hw T) (abs_nonneg _)
    have he : 1 ≤ Real.exp (-L) * Real.exp (totalSize x T) := by
      rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      _ = 1 * (productWeight w T * |F T|) := (one_mul _).symm
      _ ≤ (Real.exp (-L) * Real.exp (totalSize x T)) *
          (productWeight w T * |F T|) := mul_le_mul_of_nonneg_right he hb
      _ = _ := by ring
  calc
    _ ≤ ∑ T ∈ S.powerset.filter (fun T => L < totalSize x T),
        Real.exp (-L) * (Real.exp (totalSize x T) * productWeight w T * |F T|) :=
        Finset.sum_le_sum fun T hT => h T (Finset.mem_filter.mp hT).2
    _ ≤ ∑ T ∈ S.powerset, Real.exp (-L) *
        (Real.exp (totalSize x T) * productWeight w T * |F T|) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun T _ _ => by
            exact mul_nonneg (Real.exp_nonneg _)
              (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (productWeight_nonneg w hw T)) (abs_nonneg _)))
    _ = Real.exp (-L) *
        ∑ T ∈ S.powerset, Real.exp (totalSize x T) * productWeight w T * |F T| := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-L) * (Real.exp 2*C *
        ∑ A ∈ S.powerset.filter (fun A => totalSize x A ≤ 2), productWeight w A * |F A|) :=
        mul_le_mul_of_nonneg_left
          (level_exponential_envelope w x hw hx F ψ S C hψ₁ hψ₂ hlevel hcost) (Real.exp_nonneg _)
    _ = _ := by ring

#print axioms level_exponential_envelope
#print axioms level_uniform_tail

end GreavesRealTail
