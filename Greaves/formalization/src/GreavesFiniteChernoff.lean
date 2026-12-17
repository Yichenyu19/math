import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Independent sampling in a finite set, with actual finite products as
weights. No probability or tail inequality is taken as an extra axiom. -/
noncomputable section
open Finset
open scoped BigOperators

namespace GreavesSampling

variable {Ω : Type*} [Fintype Ω]

def sampleMass (q : Ω → ℝ) {N : ℕ} (s : Fin N → Ω) : ℝ := ∏ i, q (s i)

def hits (f : Ω → Bool) {N : ℕ} (s : Fin N → Ω) : ℕ :=
  ((univ : Finset (Fin N)).filter (fun i => f (s i) = true)).card

def eventMass (q : Ω → ℝ) {N : ℕ} (E : Finset (Fin N → Ω)) : ℝ :=
  ∑ s ∈ E, sampleMass q s

def atomMass (q : Ω → ℝ) (f : Ω → Bool) : ℝ :=
  ∑ w, if f w then q w else 0

omit [Fintype Ω] in
theorem sampleMass_nonneg {q : Ω → ℝ} (hq : ∀ w, 0 ≤ q w) {N : ℕ} (s : Fin N → Ω) :
    0 ≤ sampleMass q s := Finset.prod_nonneg (fun i _ => hq (s i))

theorem sum_sample_product (w : Ω → ℝ) (N : ℕ) :
    (∑ s : Fin N → Ω, sampleMass w s) = (∑ a, w a)^N := by
  calc
    _ = ∏ _i : Fin N, ∑ a, w a := by
      rw [Finset.prod_univ_sum (fun _ => (univ : Finset Ω)) (fun _ a => w a)]
      simp [sampleMass]
    _ = _ := by simp

theorem sample_norm {q : Ω → ℝ} (hq : ∑ w, q w = 1) (N : ℕ) :
    (∑ s : Fin N → Ω, sampleMass q s) = 1 := by rw [sum_sample_product, hq, one_pow]

omit [Fintype Ω] in
theorem hits_cast (f : Ω → Bool) {N : ℕ} (s : Fin N → Ω) :
    (hits f s : ℝ) = ∑ i, if f (s i) then (1 : ℝ) else 0 := by
  unfold hits
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp

theorem finite_mgf {q : Ω → ℝ} (hq : ∑ w, q w = 1)
    (f : Ω → Bool) (N : ℕ) (t : ℝ) :
    (∑ s : Fin N → Ω, sampleMass q s * Real.exp (t*(hits f s : ℝ))) =
      (1 + atomMass q f * (Real.exp t - 1))^N := by
  have hAtom : (∑ w, q w * Real.exp (if f w then t else 0)) =
      1 + atomMass q f * (Real.exp t - 1) := by
    calc
      _ = ∑ w, (q w + (if f w then q w else 0)*(Real.exp t - 1)) := by
        apply Finset.sum_congr rfl
        intro w _
        split <;> simp_all; ring
      _ = _ := by rw [Finset.sum_add_distrib,hq,← Finset.sum_mul]; rfl
  calc
    _ = ∑ s : Fin N → Ω, sampleMass (fun w => q w * Real.exp (if f w then t else 0)) s := by
      apply Finset.sum_congr rfl
      intro s _
      unfold sampleMass
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, hits_cast, Finset.mul_sum]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp_all
    _ = _ := by rw [sum_sample_product,hAtom]

private theorem atomMass_nonneg {q : Ω → ℝ} (hq : ∀ w, 0 ≤ q w) (f : Ω → Bool) :
    0 ≤ atomMass q f :=
  Finset.sum_nonneg (fun w _ => by split; exacts [hq w,le_rfl])

private theorem finite_mgf_base_nonneg {q : Ω → ℝ} (hq : ∀ w, 0 ≤ q w)
    (hNorm : ∑ w, q w = 1) (f : Ω → Bool) (t : ℝ) :
    0 ≤ 1 + atomMass q f * (Real.exp t - 1) := by
  have h := finite_mgf hNorm f 1 t
  rw [pow_one] at h
  rw [← h]
  exact Finset.sum_nonneg (fun s _ => mul_nonneg (sampleMass_nonneg hq s) (Real.exp_nonneg _))

private theorem exp_quadratic {t : ℝ} (ht : |t| ≤ 1) :
    Real.exp t - 1 - t ≤ t^2 := by
  have h := Real.norm_exp_sub_one_sub_id_le (by simpa [Real.norm_eq_abs] using ht)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs] at h
  exact (le_abs_self _).trans h

theorem finite_centered_mgf_le {q : Ω → ℝ} (hq : ∀ w, 0 ≤ q w)
    (hNorm : ∑ w, q w = 1) (f : Ω → Bool) (N : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    let μ := (N : ℝ)*atomMass q f
    (∑ s : Fin N → Ω, sampleMass q s * Real.exp (t*((hits f s : ℝ)-μ))) ≤
      Real.exp (μ*t^2) := by
  dsimp only
  let r := atomMass q f
  let μ := (N : ℝ)*r
  have hr : 0 ≤ r := atomMass_nonneg hq f
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have he : (1+r*(Real.exp t-1))^N ≤ Real.exp ((N : ℝ)*(r*(Real.exp t-1))) := by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (finite_mgf_base_nonneg hq hNorm f t)
    linarith only [Real.add_one_le_exp (r*(Real.exp t-1))]
  have hE (s : Fin N → Ω) :
      sampleMass q s * Real.exp (t*((hits f s : ℝ)-μ)) =
        Real.exp (-t*μ) * (sampleMass q s * Real.exp (t*(hits f s : ℝ))) := by
    rw [show t*((hits f s : ℝ)-μ) = -t*μ + t*(hits f s : ℝ) by ring, Real.exp_add]
    ring
  change (∑ s : Fin N → Ω, sampleMass q s * Real.exp (t*((hits f s : ℝ)-μ))) ≤ Real.exp (μ*t^2)
  simp_rw [hE]
  rw [← Finset.mul_sum,finite_mgf hNorm]
  calc
    _ ≤ Real.exp (-t*μ)*Real.exp ((N : ℝ)*(r*(Real.exp t-1))) :=
      mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)
    _ = Real.exp (μ*(Real.exp t-1-t)) := by
      rw [← Real.exp_add]; congr 1; dsimp [μ]; ring
    _ ≤ Real.exp (μ*t^2) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (exp_quadratic ht) hμ)

theorem finite_signed_tail {q : Ω → ℝ} (hq : ∀ w, 0 ≤ q w)
    (hNorm : ∑ w, q w = 1) (f : Ω → Bool) (N : ℕ)
    {t r σ : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hσ : σ = 1 ∨ σ = -1) :
    let μ := (N : ℝ)*atomMass q f
    eventMass q ((univ : Finset (Fin N → Ω)).filter
        (fun s => r < σ*((hits f s : ℝ)-μ))) ≤ Real.exp (μ*t^2-t*r) := by
  classical
  let μ := (N : ℝ)*atomMass q f
  let S := (univ : Finset (Fin N → Ω)).filter (fun s => r < σ*((hits f s : ℝ)-μ))
  change eventMass q S ≤ _
  have htσ : |t*σ| ≤ 1 := by
    rcases hσ with h|h <;> simp [h,abs_of_nonneg ht,ht1]
  have htσ' : (t*σ)^2 = t^2 := by rcases hσ with h|h <;> rw [h] <;> ring
  have h := finite_centered_mgf_le hq hNorm f N htσ
  have hMain : Real.exp (t*r) * eventMass q S ≤ Real.exp (μ*t^2) := by
    unfold eventMass
    rw [Finset.mul_sum,← htσ']
    apply le_trans _ h
    calc
      _ ≤ ∑ s ∈ S, sampleMass q s * Real.exp ((t*σ)*((hits f s : ℝ)-μ)) := by
        apply Finset.sum_le_sum
        intro s hs
        have hs' : r < σ*((hits f s : ℝ)-μ) := (mem_filter.mp hs).2
        rw [mul_comm (Real.exp _),mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs'.le ht)) (sampleMass_nonneg hq s)
      _ ≤ ∑ s, sampleMass q s * Real.exp ((t*σ)*((hits f s : ℝ)-μ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ =>
          mul_nonneg (sampleMass_nonneg hq s) (Real.exp_nonneg _))
  have hDiv : eventMass q S ≤ Real.exp (μ*t^2) / Real.exp (t*r) :=
    (le_div_iff₀ (Real.exp_pos (t*r))).mpr (by linarith only [hMain, mul_comm (Real.exp (t*r)) (eventMass q S)]) -- normalize the exact exponential factor
  rwa [← Real.exp_sub] at hDiv

#print axioms sum_sample_product
#print axioms sample_norm
#print axioms finite_mgf
#print axioms finite_centered_mgf_le
#print axioms finite_signed_tail

omit [Fintype Ω] in
theorem eventMass_union_le [DecidableEq Ω] {q : Ω → ℝ} (hq : ∀ w, 0 ≤ q w)
    {N : ℕ} (E F : Finset (Fin N → Ω)) :
    eventMass q (E ∪ F) ≤ eventMass q E + eventMass q F := by
  unfold eventMass
  have h := Finset.sum_union_inter (s₁ := E) (s₂ := F) (f := sampleMass q)
  have h₀ := Finset.sum_nonneg (s := E ∩ F) (fun s _ => sampleMass_nonneg hq s)
  linarith only [h,h₀]

omit [Fintype Ω] in
theorem eventMass_biUnion_le [DecidableEq Ω] {q : Ω → ℝ} (hq : ∀ w, 0 ≤ q w)
    {N : ℕ} {J : Type*} [DecidableEq J] (J₀ : Finset J) (E : J → Finset (Fin N → Ω)) :
    eventMass q (J₀.biUnion E) ≤ ∑ j ∈ J₀, eventMass q (E j) := by
  induction J₀ using Finset.induction_on with
  | empty => simp [eventMass]
  | @insert j S hj ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hj]
    exact (eventMass_union_le hq _ _).trans (add_le_add_right ih _)

theorem exists_positive_sample_outside [DecidableEq Ω] {q : Ω → ℝ}
    (hq : ∀ w, 0 ≤ q w) (hNorm : ∑ w, q w = 1)
    {N : ℕ} (bad : Finset (Fin N → Ω)) (h : eventMass q bad < 1) :
    ∃ s : Fin N → Ω, s ∉ bad ∧ ∀ i, 0 < q (s i) := by
  classical
  have hv : 0 < ∑ s ∈ badᶜ, sampleMass q s := by
    have he := Finset.sum_compl_add_sum (s := bad) (f := sampleMass q)
    rw [sample_norm hNorm] at he
    unfold eventMass at h
    linarith only [he,h]
  by_contra! hh
  have he : (∑ s ∈ badᶜ, sampleMass q s) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    have hn := hh s (Finset.mem_compl.mp hs)
    obtain ⟨i,hi⟩ := hn
    have hq0 : q (s i) = 0 := le_antisymm hi (hq (s i))
    exact Finset.prod_eq_zero (Finset.mem_univ i) hq0
  linarith

/-- Upper or lower deviation by half the target log-square-root
radius. The constant 1/16 is uniform over all finite laws. -/
theorem finite_signed_gaussian_window {q : Ω → ℝ} (hq : ∀ w, 0 ≤ q w)
    (hNorm : ∑ w, q w = 1) (f : Ω → Bool) (N : ℕ) {L σ : ℝ}
    (hL : 0 < L) (hσ : σ = 1 ∨ σ = -1)
    (hμ : L^2 ≤ (N : ℝ)*atomMass q f) :
    let μ := (N : ℝ)*atomMass q f
    eventMass q ((univ : Finset (Fin N → Ω)).filter
      (fun s => (L/2)*Real.sqrt μ < σ*((hits f s : ℝ)-μ))) ≤ Real.exp (-(L^2)/16) := by
  let μ := (N : ℝ)*atomMass q f
  change eventMass q _ ≤ _
  have hm : 0 < μ := (pow_pos hL _).trans_le hμ
  have hS := Real.sqrt_pos.2 hm
  have hS2 := Real.sq_sqrt hm.le
  have hLs : L ≤ Real.sqrt μ := by
    apply (sq_le_sq₀ hL.le (Real.sqrt_nonneg _)).mp
    rwa [hS2]
  let t := L/(4*Real.sqrt μ)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*Real.sqrt μ)).mpr
    linarith
  have hh := finite_signed_tail hq hNorm f N (r := (L/2)*Real.sqrt μ) ht.le ht1 hσ
  have he : μ*t^2-t*((L/2)*Real.sqrt μ) = -(L^2)/16 := by
    let s := Real.sqrt μ
    have hs : s ≠ 0 := hS.ne'
    have hh : μ = s^2 := hS2.symm
    change μ*(L/(4*s))^2-(L/(4*s))*((L/2)*s) = -(L^2)/16
    rw [hh]
    field_simp [hs]
    ring
  change eventMass q _ ≤ Real.exp (μ*t^2-t*((L/2)*Real.sqrt μ)) at hh
  rwa [he] at hh

/-- A reserve count is below half its true mean only with the
exponentially small probability for t=1/4. -/
theorem finite_halfmean_lower_tail {q : Ω → ℝ} (hq : ∀ w, 0 ≤ q w)
    (hNorm : ∑ w, q w = 1) (f : Ω → Bool) (N : ℕ) :
    let μ := (N : ℝ)*atomMass q f
    eventMass q ((univ : Finset (Fin N → Ω)).filter
      (fun s => (hits f s : ℝ)<μ/2)) ≤ Real.exp (-μ/16) := by
  let μ := (N : ℝ)*atomMass q f
  have h := finite_signed_tail hq hNorm f N
    (t := 1/4) (r := μ/2) (σ := -1) (by norm_num) (by norm_num) (Or.inr rfl)
  have he : ((univ : Finset (Fin N → Ω)).filter
      (fun s => μ/2 < -1*((hits f s : ℝ)-μ))) =
      ((univ : Finset (Fin N → Ω)).filter (fun s => (hits f s : ℝ)<μ/2)) := by
    ext s
    simp only [mem_filter,mem_univ,true_and]
    constructor <;> intro hh <;> linarith
  change eventMass q _ ≤ Real.exp (μ*(1/4)^2-(1/4)*(μ/2)) at h
  rw [he,show μ*(1/4)^2-(1/4)*(μ/2) = -μ/16 by ring] at h
  exact h

#print axioms eventMass_biUnion_le
#print axioms exists_positive_sample_outside
#print axioms finite_signed_gaussian_window
#print axioms finite_halfmean_lower_tail
end GreavesSampling

#print axioms GreavesSampling.atomMass_nonneg

#print axioms GreavesSampling.finite_mgf_base_nonneg

#print axioms GreavesSampling.exp_quadratic
