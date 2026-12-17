import GreavesMertensProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Weighted rough-packet windows

This is the finite marked-atom argument behind e:total and e:band of
R37 law.tex. A nonempty rough packet contributes at least once when a
member is marked. The remaining sum is an ordinary prime band.
-/

open Finset Real Filter
open scoped BigOperators Nat.Prime

namespace GreavesMertens

noncomputable def roughPrimes (X t : ℝ) : Finset ℕ := primeBand (X^t) X

/-- The total reciprocal weight of all squarefree products of rough
primes is bounded by the exponential of the rough-prime mass. -/
theorem rough_packet_total (X t : ℝ) :
    (∑ T ∈ (roughPrimes X t).powerset, ∏ p ∈ T, 1/(p : ℝ)) ≤ exp (bandMass (X^t) X) := by
  have h := Finset.prod_add (fun p : ℕ => 1/(p : ℝ)) (fun _ => (1:ℝ)) (roughPrimes X t)
  simp only [Finset.prod_const_one,mul_one] at h
  rw [← h, bandMass, exp_sum]
  exact Finset.prod_le_prod₀ (fun p _ => by positivity)
    (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (1/(p : ℝ)))

section Marker

variable {P : Type*} [DecidableEq P]

/-- A nonempty multiplicative packet in a prescribed window. -/
noncomputable def window (S : Finset P) (v : P → ℝ) (L U : ℝ) : Finset (Finset P) :=
  S.powerset.filter (fun T => T.Nonempty ∧ L < (∏ p ∈ T, v p) ∧ (∏ p ∈ T, v p) ≤ U)

/-- Detaching the marked element of a packet gives a rectangular
upper estimate using any uniform bound C for the remaining one-atom
tests. The proof counts every admissible marking (not a synthetic
independent marked model). -/
theorem window_weight_le_of_one_atom
    (S : Finset P) (v w : P → ℝ) (L U C : ℝ) (hw : ∀ p ∈ S, 0 ≤ w p)
    (h : ∀ T ∈ S.powerset,
      ∑ p ∈ (S \ T).filter (fun p => L < v p * (∏ q ∈ T, v q) ∧ v p * (∏ q ∈ T, v q) ≤ U), w p ≤ C) :
    (∑ T ∈ window S v L U, ∏ p ∈ T, w p) ≤ C * ∑ T ∈ S.powerset, ∏ p ∈ T, w p := by
  classical
  let K (T : Finset P) := (S \ T).filter
    (fun p => L < v p * (∏ q ∈ T, v q) ∧ v p * (∏ q ∈ T, v q) ≤ U)
  let l : Finset (Sigma (fun _ : Finset P => P)) := (window S v L U).sigma id
  let r : Finset (Sigma (fun _ : Finset P => P)) := S.powerset.sigma K
  let forward (a : Sigma (fun _ : Finset P => P)) : Sigma (fun _ : Finset P => P) :=
    ⟨a.1.erase a.2,a.2⟩
  let backward (a : Sigma (fun _ : Finset P => P)) : Sigma (fun _ : Finset P => P) :=
    ⟨insert a.2 a.1,a.2⟩
  have hL (a : Sigma (fun _ : Finset P => P)) (ha : a ∈ l) :
      ((a.1 ⊆ S) ∧ a.1.Nonempty ∧ L < (∏ p ∈ a.1, v p) ∧ (∏ p ∈ a.1, v p) ≤ U) ∧ a.2 ∈ a.1 := by
    simpa only [l,id_eq,Finset.mem_sigma,window,Finset.mem_filter,Finset.mem_powerset, and_assoc]
      using ha
  have hR (a : Sigma (fun _ : Finset P => P)) (ha : a ∈ r) :
      (a.1 ⊆ S) ∧ a.2 ∈ S ∧ a.2 ∉ a.1 ∧ L < v a.2 * (∏ p ∈ a.1, v p) ∧
        v a.2 * (∏ p ∈ a.1, v p) ≤ U := by
    simpa only [r,K,Finset.mem_sigma,Finset.mem_powerset,Finset.mem_filter,Finset.mem_sdiff,and_assoc] using ha
  have hbij :
      (∑ a ∈ l, ∏ p ∈ a.1, w p) = ∑ a ∈ r, (∏ p ∈ a.1, w p) * w a.2 := by
    refine Finset.sum_nbij' forward backward ?_ ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨⟨hS, _, hrange₁, hrange₂⟩, hp⟩ := hL a ha
      have hv : v a.2 * ∏ p ∈ a.1.erase a.2, v p = ∏ p ∈ a.1, v p := by
        rw [← Finset.prod_insert (Finset.notMem_erase _ _),Finset.insert_erase hp]
      simp only [r,K,forward,Finset.mem_sigma,Finset.mem_powerset,Finset.mem_filter,
        Finset.mem_sdiff,hv]
      exact ⟨(Finset.erase_subset _ _).trans hS,⟨hS hp,Finset.notMem_erase _ _⟩,hrange₁,hrange₂⟩
    · intro a ha
      obtain ⟨hS,hp,hnp,hrange₁,hrange₂⟩ := hR a ha
      simp only [l,window,backward,Finset.mem_sigma,Finset.mem_filter,Finset.mem_powerset,
        id_eq,Finset.prod_insert hnp]
      exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hp,hS⟩,Finset.insert_nonempty _ _,hrange₁,hrange₂⟩,
        Finset.mem_insert_self _ _⟩
    · intro a ha
      cases a with
      | mk T p => simp [backward,forward,Finset.insert_erase (hL ⟨T,p⟩ ha).2]
    · intro a ha
      cases a with
      | mk T p => simp [backward,forward,Finset.erase_insert (hR ⟨T,p⟩ ha).2.2.1]
    · intro a ha
      have hp := (hL a ha).2
      change ∏ p ∈ a.1, w p = (∏ p ∈ a.1.erase a.2, w p) * w a.2
      rw [mul_comm,← Finset.prod_insert (Finset.notMem_erase _ _),Finset.insert_erase hp]
  calc
    _ ≤ ∑ T ∈ window S v L U, ∑ _p ∈ T, ∏ q ∈ T, w q := by
      apply Finset.sum_le_sum
      intro T hT
      obtain ⟨hS,hN,_,_⟩ := (Finset.mem_filter.mp hT)
      rw [Finset.sum_const,nsmul_eq_mul]
      have hW : 0 ≤ ∏ q ∈ T,w q := Finset.prod_nonneg fun p hp => hw p ((Finset.mem_powerset.mp hS) hp)
      simpa only [Nat.cast_one,one_mul] using mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.one_le_card.mpr hN)) hW
    _ = ∑ a ∈ l, ∏ p ∈ a.1,w p := Finset.sum_sigma' _ _ _
    _ = ∑ a ∈ r, (∏ p ∈ a.1,w p) * w a.2 := hbij
    _ = ∑ T ∈ S.powerset, (∏ p ∈ T,w p) * ∑ p ∈ K T,w p := by
      unfold r
      simp only [Finset.sum_sigma,Finset.mul_sum]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro T hT
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (h T hT)
        (Finset.prod_nonneg fun p hp => hw p ((Finset.mem_powerset.mp hT) hp))

end Marker

/-- R37 e:band: for all U and a short multiplicative window, the reciprocal
mass of nontrivial rough products is bounded by the prime window bound
times the entire rough packet mass. Finite form, with no hidden dependence
on the position U. -/
theorem rough_packet_window
    {X t ε L U : ℝ} (hX : 1 < X) (ht : 0 < t) (hε : 0 ≤ ε)
    (hXt : 2 ≤ X^t) (hL : 0 < L) (hLU : L ≤ U)
    (hwidth : log U - log L ≤ ε*log X) :
    (∑ T ∈ window (roughPrimes X t) (fun p => (p : ℝ)) L U, ∏ p ∈ T, 1/(p : ℝ)) ≤
      (ε/t + 2*mertensConstant/(t*log X)) * exp (bandMass (X^t) X) := by
  let S := roughPrimes X t
  let z := ε/t + 2*mertensConstant/(t*log X)
  have hX₀ : 0 ≤ X := by linarith
  have hXt₀ : 0 ≤ X^t := by linarith
  have hU : 0 < U := hL.trans_le hLU
  have hz : 0 ≤ z := by unfold z mertensConstant; have := log_pos hX; positivity
  apply le_trans (window_weight_le_of_one_atom S (fun p => (p : ℝ))
    (fun p => 1/(p : ℝ)) L U z (fun p _ => by positivity) ?_)
  · exact mul_le_mul_of_nonneg_left (rough_packet_total X t) hz
  · intro T hT
    let vT : ℝ := ∏ p ∈ T, (p : ℝ)
    have hv : 0 < vT := Finset.prod_pos fun p hp =>
      Nat.cast_pos.mpr (((mem_primeBand hXt₀ hX₀).mp ((Finset.mem_powerset.mp hT) hp)).2.2.pos)
    let a := max (X^t) (L/vT)
    let b := U/vT
    let B := (S \ T).filter (fun p : ℕ => L < (p : ℝ)*vT ∧ (p : ℝ)*vT ≤ U)
    change ∑ p ∈ B, 1/(p : ℝ) ≤ z
    have ha₂ : 2 ≤ a := hXt.trans (le_max_left _ _)
    have ha₀ : 0 ≤ a := by linarith
    have hb₀ : 0 ≤ b := (div_pos hU hv).le
    have hsub : B ⊆ primeBand a b := by
      intro p hp
      obtain ⟨hs, hL',hU'⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpx,_,hpp⟩ := (mem_primeBand hXt₀ hX₀).mp ((Finset.mem_sdiff.mp hs).1)
      apply (mem_primeBand ha₀ hb₀).mpr
      exact ⟨max_lt hpx ((div_lt_iff₀ hv).mpr hL'), (le_div_iff₀ hv).mpr hU', hpp⟩
    by_cases hab : a ≤ b
    · have hl : log (L/vT) ≤ log a := log_le_log (div_pos hL hv) (le_max_right _ _)
      have hwidth' : log b - log a ≤ ε*log X := by
        dsimp [b]
        rw [log_div hL.ne' hv.ne'] at hl
        rw [log_div hU.ne' hv.ne']
        linarith only [hl,hwidth]
      calc
        _ ≤ bandMass a b := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => by positivity)
        _ ≤ z := reciprocal_band_from_log_width hX ht hε ha₂ (le_max_left _ _) hab hwidth'
    · have hne : B = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => ?_)
        obtain ⟨ha,hb,_⟩ := (mem_primeBand ha₀ hb₀).mp (hsub hp)
        exact hab (ha.le.trans hb)
      simpa only [hne,Finset.sum_empty] using hz

#print axioms rough_packet_total
#print axioms window_weight_le_of_one_atom
#print axioms rough_packet_window

/-- The two rough estimates in R37, uniformly over the window's position.
The small residual term is explicit rather than concealed in the
quantifiers. -/
theorem rough_packet_estimates_eventually {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      (∑ T ∈ (roughPrimes X t).powerset, ∏ p ∈ T, 1/(p : ℝ)) ≤ C ∧
        ∀ ε L U : ℝ, 0 ≤ ε → 0 < L → L ≤ U → log U - log L ≤ ε*log X →
          (∑ T ∈ window (roughPrimes X t) (fun p => (p : ℝ)) L U, ∏ p ∈ T, 1/(p : ℝ)) ≤
            C * (ε/t + 2*mertensConstant/(t*log X)) := by
  refine ⟨exp (2*(1-t)/t), exp_pos _, ?_⟩
  filter_upwards [reciprocal_power_band_eventually ht ht', eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop ht).eventually_ge_atTop (2 : ℝ)] with X hband hX hXt
  rw [rpow_one] at hband
  have hC := exp_le_exp.mpr hband.2
  refine ⟨(rough_packet_total X t).trans hC, ?_⟩
  intro ε L U hε hL hLU hwidth
  have hz : 0 ≤ ε/t + 2*mertensConstant/(t*log X) := by
    unfold mertensConstant
    have := log_pos hX
    positivity
  exact (rough_packet_window hX ht hε hXt hL hLU hwidth).trans
    (by rw [mul_comm (exp (2*(1-t)/t))]; exact mul_le_mul_of_nonneg_left hC hz)

/-- Dimension-one Mertens input in the special model ρ=1, with
right-closed instead of left-closed intervals. Reversing the two endpoint
conventions changes the sum by at most two since log p/(p−1)≤1. -/
theorem dimension_one_rough_bound {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    |(∑ p ∈ primeBand x y, log (p : ℝ)/((p : ℝ)-1)) - (log y-log x)| ≤
      2*mertensConstant + 4*log 4 := by
  have hx₀ : 0 ≤ x := by linarith
  have hy₀ : 0 ≤ y := hx₀.trans hxy
  let S := primeBand x y
  let f (p : ℕ) := log (p : ℝ)/((p : ℝ)-1) - log (p : ℝ)/(p : ℝ)
  have hf (p : ℕ) (hp : p.Prime) : 0 ≤ f p := by
    apply sub_nonneg.mpr
    have hh : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact div_le_div_of_nonneg_left (log_natCast_nonneg p)
      (sub_pos.mpr hh) (sub_le_self _ zero_le_one)
  have hBand₀ : 0 ≤ ∑ p ∈ S, f p :=
    Finset.sum_nonneg fun p hp => hf p ((mem_primeBand hx₀ hy₀).mp hp).2.2
  have hBand₁ : ∑ p ∈ S, f p ≤ 4*log 4 := by
    calc
      _ ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun p hp _ => hf p (Nat.prime_of_mem_primesLE hp))
      _ ≤ _ := by simpa only [f, Finset.sum_sub_distrib] using log_prime_pred_sub_le ⌊y⌋₊
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp (mertens_first hx)
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp (mertens_first (hx.trans hxy))
  have h := logPrimeSum_sub_eq_band hxy
  change logPrimeSum y - logPrimeSum x = ∑ p ∈ S, log (p : ℝ)/(p : ℝ) at h
  simp only [f,Finset.sum_sub_distrib] at hBand₀ hBand₁
  change |(∑ p ∈ S, log (p : ℝ)/((p : ℝ)-1)) - _| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hBand₀,hBand₁,hx₁,hx₂,hy₁,hy₂,h,log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]

#print axioms rough_packet_estimates_eventually
#print axioms dimension_one_rough_bound

end GreavesMertens
