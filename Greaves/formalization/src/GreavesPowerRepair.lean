import GreavesCollapsedColumn
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Filter Asymptotics
open scoped BigOperators Topology
noncomputable section

namespace GreavesPowerState

def deletedStates (D : ℕ) : Finset ℕ :=
  (Q D).divisors.filter (fun b => D^8 < h b)

def correction (D t : ℕ) : ℝ :=
  ∑ b ∈ deletedStates D, W (Q D) b * collapsedColumn D b t

def repairedWeight (D t : ℕ) : ℝ :=
  (if D^8 < h t then 0 else W (Q D) t) + correction D t

theorem correction_moment {D u : ℕ} (hu : h u ≤ D^2) :
    (∑ t ∈ (Q D).divisors.filter (fun t => u ∣ t), correction D t) =
    ∑ b ∈ (deletedStates D).filter (fun t => u ∣ t), W (Q D) b := by
  unfold correction
  rw [Finset.sum_comm,Finset.sum_filter (s := deletedStates D)]
  apply Finset.sum_congr rfl
  intro b hb
  have hbq := (Nat.mem_divisors.mp (mem_filter.mp hb).1).1
  rw [← Finset.mul_sum,collapsedColumn_moment (Q_ne_zero D) hbq hu,mul_ite,mul_one,mul_zero]

theorem repairedWeight_moment {D u : ℕ} (hud : u ∣ Q D) (hu : h u ≤ D^2) :
    (∑ t ∈ (Q D).divisors.filter (fun t => u ∣ t), repairedWeight D t) = 1/(h u:ℝ) := by
  unfold repairedWeight
  rw [Finset.sum_add_distrib,correction_moment hu,← prob_divisibility_moment (Q_ne_zero D) hud]
  have hf : (deletedStates D).filter (fun t => u ∣ t) =
      ((Q D).divisors.filter (fun t => u ∣ t)).filter (fun t => D^8 < h t) := by
    ext
    simp [deletedStates,and_assoc,and_comm]
  rw [hf,Finset.sum_filter (p := fun t => D^8 < h t),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  split <;> simp

theorem repairedWeight_total {D : ℕ} (hD : 1 ≤ D) :
    (∑ t ∈ (Q D).divisors, repairedWeight D t) = 1 := by
  have hh : h 1 ≤ D^2 := by simpa [h] using (Nat.one_le_pow 2 D hD)
  simpa [h] using repairedWeight_moment (one_dvd (Q D)) hh

theorem correction_zero {D t : ℕ} (ht : D^2 < h t) : correction D t = 0 := by
  apply Finset.sum_eq_zero
  intro b hb
  rw [collapsedColumn_zero ht,mul_zero]

theorem repairedWeight_zero {D t : ℕ} (ht : D^8 < h t) :
    repairedWeight D t = 0 := by
  have hle : D^2 ≤ D^8 := by
    by_cases hD : D = 0
    · simp [hD]
    · exact Nat.pow_le_pow_right (by omega) (by norm_num)
  rw [repairedWeight,ite_eq_left ht,correction_zero (hle.trans_lt ht),add_zero]

theorem correction_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 1 ≤ D → ∀ t : ℕ, |correction D t| ≤ C / (D:ℝ)^((8:ℝ)/3) := by
  obtain ⟨C,hC,hh⟩ := squarefull_divisor_tail
  refine ⟨C,hC,?_⟩
  intro D hD t
  have hbq (b : ℕ) (hb : b ∈ deletedStates D) : b ∣ Q D :=
    (Nat.mem_divisors.mp (mem_filter.mp hb).1).1
  have hh' := hh D hD (deletedStates D) (W (Q D))
    (fun b hb => ne_zero_of_dvd_ne_zero (Q_ne_zero D) (hbq b hb))
    (fun b hb => (mem_filter.mp hb).2)
    (fun b hb => prob_upper (Q_ne_zero D) (hbq b hb))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans hh')
  intro b hb
  rw [abs_mul,abs_of_nonneg (prob_nonneg _ _),mul_comm]
  exact mul_le_mul_of_nonneg_right (collapsedColumn_abs_le _ _ _) (prob_nonneg _ _)

#print axioms correction_moment
#print axioms repairedWeight_moment
#print axioms repairedWeight_total
#print axioms repairedWeight_zero
#print axioms correction_uniform

theorem eventually_correction_small :
    ∀ᶠ D : ℕ in atTop, ∀ t : ℕ, t ∣ Q D →
      |correction D t| ≤ W (Q D) t / 2 := by
  obtain ⟨C,hC,hbound⟩ := correction_uniform
  have hres := reserveConstant_pos
  have hlog := (isLittleO_log_rpow_atTop (show 0 < (2:ℝ)/3 by norm_num)).bound
    (show 0 < reserveConstant / (2*C) by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog,
    eventually_ge_atTop (2:ℕ)] with D hlogD hD t ht
  have hd : 1 < (D:ℝ) := by exact_mod_cast hD
  have hdp := zero_lt_one.trans hd
  have hl := Real.log_pos hd
  have htpos : 0 < (h t:ℝ) := by
    exact_mod_cast h_pos (ne_zero_of_dvd_ne_zero (Q_ne_zero D) ht)
  by_cases hcap : h t ≤ D^2
  · have hcap' : (h t:ℝ) ≤ (D:ℝ)^2 := by exact_mod_cast hcap
    simp only [Real.norm_eq_abs,abs_of_pos hl,abs_of_pos (Real.rpow_pos_of_pos hdp _)] at hlogD
    refine (hbound D (by omega) t).trans (le_trans ?_
        (div_le_div_of_nonneg_right (state_probability_uniform_reserve hD ht) (by norm_num : (0:ℝ)≤2)))
    have hlog' : 2*C*Real.log (D:ℝ) ≤ reserveConstant * (D:ℝ)^((2:ℝ)/3) := by
      rw [div_mul_eq_mul_div] at hlogD
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hlogD
    have hp : (D:ℝ)^((8:ℝ)/3) = (D:ℝ)^2 * (D:ℝ)^((2:ℝ)/3) := by
      rw [show (8:ℝ)/3 = 2+(2:ℝ)/3 by norm_num,Real.rpow_add hdp,Real.rpow_two]
    rw [hp]
    field_simp
    nlinarith only [mul_le_mul hcap' hlog' (by positivity) (by positivity)]
  · rw [correction_zero (lt_of_not_ge hcap),abs_zero]
    exact div_nonneg (prob_nonneg _ _) (by norm_num)

theorem eventually_repaired_reserve :
    ∀ᶠ D : ℕ in atTop, ∀ t : ℕ, t ∣ Q D →
      0 ≤ repairedWeight D t ∧
      (h t ≤ D^8 → reserveConstant / 2 / ((h t:ℝ) * Real.log D) ≤ repairedWeight D t) := by
  filter_upwards [eventually_correction_small,eventually_ge_atTop (2:ℕ)] with D he hD t ht
  by_cases hcap : h t ≤ D^8
  · have hw := state_probability_uniform_reserve hD ht
    have hh := (abs_le.mp (he t ht)).1
    rw [repairedWeight,ite_eq_right (not_lt.mpr hcap)]
    constructor
    · linarith only [hh,prob_nonneg (Q D) t]
    · intro _
      rw [div_right_comm]
      linarith only [hh,hw]
  · rw [repairedWeight_zero (lt_of_not_ge hcap)]
    exact ⟨le_rfl,fun h => (hcap h).elim⟩

#print axioms eventually_correction_small
#print axioms eventually_repaired_reserve
end GreavesPowerState
