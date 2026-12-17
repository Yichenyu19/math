import GreavesV2GuardGrid
import DyadicPrime
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Sort

open Filter Finset Set
open scoped Topology BigOperators
namespace GreavesV2
noncomputable section

def guardScale (D : ℕ) : ℝ := Real.log (D : ℝ)^8
def guardBankSize (Y : ℝ) : ℕ := ⌈Y/(100*Real.log Y)⌉₊

structure GuardBanks (d N : ℕ) (Y : ℝ) where
  left : Fin N ↪ ℕ
  right : Fin N ↪ ℕ
  left_good : ∀ i, (left i).Prime ∧ Y < (left i : ℝ) ∧ (left i : ℝ) ≤ 2*Y ∧ ¬ left i ∣ d
  right_good : ∀ i, (right i).Prime ∧ Y < (right i : ℝ) ∧ (right i : ℝ) ≤ 2*Y ∧ ¬ right i ∣ d
  disjoint : ∀ i j, left i ≠ right j

lemma real_log_two_lower : (1 : ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

theorem primeFactors_card_le_log {d D : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    (d.primeFactors.card : ℝ) ≤ 2 * Real.log (D : ℝ) := by
  have hpf : (2 : ℕ)^d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hdiv := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
  have hnat := hpf.trans (hdiv.trans hdD)
  have hR : (2 : ℝ)^d.primeFactors.card ≤ (D : ℝ) := by exact_mod_cast hnat
  have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ)^d.primeFactors.card) hR
  rw [Real.log_pow] at hl
  have hlog := real_log_two_lower
  have hp := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (d.primeFactors.card : ℝ))
  linarith

/-- Explicit logarithmic allowance for both banks and every excluded
prime divisor of a row. Only crude real estimates are used. -/
theorem guard_log_budget {L : ℝ} (hL : 10 ≤ L) :
    ((2*guardBankSize (L^8) + ⌈2*L⌉₊ : ℕ) : ℝ) * Real.log (2*L^8) ≤
      Real.log 4/6 * (L^8-1) := by
  let Y := L^8
  have hL0 : 0 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hYge : (10 : ℝ)^8 ≤ Y := pow_le_pow_left₀ (by norm_num) hL _
  have hY2 : 2 ≤ Y := by linarith [hYge]
  have hYlog : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hlog4 : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [real_log_two_lower]
  have hLog : Real.log (2*Y) ≤ 2*Real.log Y := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (show (0:ℝ) < 2 by norm_num) hY2]
  have hLog9 : Real.log (2*Y) ≤ 9*L := by
    rw [Real.log_mul (by norm_num) (by linarith), show Y=L^8 from rfl, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < L)
    linarith
  have hLog0 : 0 ≤ Real.log (2*Y) := Real.log_nonneg (by linarith)
  have he : 0 ≤ Y/(100*Real.log Y) := by positivity
  have hN : (guardBankSize Y : ℝ) ≤ Y/(100*Real.log Y)+1 :=
    (Nat.ceil_lt_add_one he).le
  have hK : (⌈2*L⌉₊ : ℝ) ≤ 2*L+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hA : 2*(guardBankSize Y : ℝ) * Real.log (2*Y) ≤
      4*Y/100 + 2*Real.log (2*Y) := by
    calc
      _ ≤ (2*(Y/(100*Real.log Y)+1))*Real.log (2*Y) :=
        mul_le_mul_of_nonneg_right (by linarith) hLog0
      _ = (2*(Y/(100*Real.log Y)))*Real.log (2*Y)+2*Real.log (2*Y) := by ring
      _ ≤ (2*(Y/(100*Real.log Y)))*(2*Real.log Y)+2*Real.log (2*Y) :=
        add_le_add (mul_le_mul_of_nonneg_left hLog (mul_nonneg (by norm_num) he)) le_rfl
      _ = _ := by field_simp <;> ring
  have hB : (⌈2*L⌉₊ : ℝ) * Real.log (2*Y) ≤ (2*L+1)*(9*L) :=
    mul_le_mul hK hLog9 hLog0 (by positivity)
  have hLsq : L ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
  have hSix : (10 : ℝ)^6 ≤ L^6 := pow_le_pow_left₀ (by norm_num) hL _
  have hPow : 45*L^2 ≤ Y/100 := by
    rw [show Y = L^2*L^6 by dsimp [Y]; ring]
    have h := mul_le_mul_of_nonneg_left hSix (sq_nonneg L)
    norm_num at h
    linarith
  have hBudget : (2*(guardBankSize Y : ℝ) + (⌈2*L⌉₊ : ℝ))*Real.log (2*Y) ≤ Y/20 := by
    rw [add_mul]
    nlinarith [hA,hB,hLog9,hLsq,hPow]
  have hEnd : Y/20 ≤ Real.log 4/6*(Y-1) := by
    have ht := mul_le_mul_of_nonneg_right hlog4 (show 0 ≤ (Y-1)/6 by linarith)
    nlinarith
  push_cast
  exact hBudget.trans hEnd

theorem exists_guardBanks_of_card {d N : ℕ} {Y : ℝ} (T : Finset ℕ) (hT : 2*N ≤ T.card)
    (hgood : ∀ p ∈ T, p.Prime ∧ Y < (p : ℝ) ∧ (p : ℝ) ≤ 2*Y ∧ ¬ p ∣ d) :
    Nonempty (GuardBanks d N Y) := by
  classical
  obtain ⟨A,hAT,hA⟩ := Finset.exists_subset_card_eq (show N ≤ T.card by omega)
  have hB : N ≤ (T\A).card := by rw [card_sdiff_of_subset hAT, hA]; omega
  obtain ⟨B,hBT,hBcard⟩ := Finset.exists_subset_card_eq hB
  let a := A.orderEmbOfFin hA
  let b := B.orderEmbOfFin hBcard
  refine ⟨⟨a.toEmbedding,b.toEmbedding,?_,?_,?_⟩⟩
  · intro i
    exact hgood _ (hAT (A.orderEmbOfFin_mem hA i))
  · intro i
    exact hgood _ ((mem_sdiff.mp (hBT (B.orderEmbOfFin_mem hBcard i))).1)
  · intro i j h
    exact (mem_sdiff.mp (hBT (B.orderEmbOfFin_mem hBcard j))).2 (h ▸ A.orderEmbOfFin_mem hA i)

theorem eventually_guardBanks :
    ∀ᶠ D : ℕ in atTop, 0 < guardBankSize (guardScale D) ∧
      guardScale D / (100 * Real.log (guardScale D)) ≤ (guardBankSize (guardScale D) : ℝ) ∧
      ∀ d : ℕ, 0 < d → d ≤ D → Nonempty (GuardBanks d (guardBankSize (guardScale D)) (guardScale D)) := by
  obtain ⟨K,hK⟩ := GreavesDyadic.real_interval_prime_list_of_budget
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hL.eventually_ge_atTop (max 10 (K : ℝ))] with D hD
  let L := Real.log (D:ℝ)
  let Y := L^8
  let N := guardBankSize Y
  have hL10 : 10 ≤ L := (le_max_left _ _).trans hD
  have hLK : (K:ℝ) ≤ L := (le_max_right _ _).trans hD
  have hLY : L ≤ Y := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ L by linarith) (show 1 ≤ (8:ℕ) by omega)
  have hY : 1 < Y := by linarith
  have hPos : 0 < Y/(100*Real.log Y) := div_pos (by linarith)
    (mul_pos (by norm_num) (Real.log_pos hY))
  have hNbound : Y/(100*Real.log Y) ≤ (N:ℝ) := Nat.le_ceil _
  have hNp : 0 < N := by exact_mod_cast hPos.trans_le hNbound
  refine ⟨hNp,hNbound,?_⟩
  intro d hd hdD
  have hbad : d.primeFactors.card ≤ ⌈2*L⌉₊ := by
    exact_mod_cast (primeFactors_card_le_log hd hdD).trans (Nat.le_ceil (2*L))
  obtain ⟨ps,hps,hLen,hGood⟩ := hK Y (hLK.trans hLY) (2*N+⌈2*L⌉₊) (guard_log_budget hL10)
  let T := ps.toFinset \ d.primeFactors
  have hpf : 2*N + ⌈2*L⌉₊ ≤ ps.toFinset.card := by simpa [List.toFinset_card_of_nodup hps] using hLen
  have hCard : 2*N ≤ T.card := by
    unfold T
    have hle : ps.toFinset.card ≤ (ps.toFinset \ d.primeFactors).card + d.primeFactors.card :=
      card_le_card_sdiff_add_card
    omega
  apply exists_guardBanks_of_card T hCard
  intro p hp
  have hS := mem_sdiff.mp hp
  obtain ⟨hP,hYp,hYp'⟩ := hGood p (List.mem_toFinset.mp hS.1)
  refine ⟨hP,hYp,hYp',?_⟩
  intro hPd
  exact hS.2 (Nat.mem_primeFactors.mpr ⟨hP,hPd,hd.ne'⟩)

#print axioms primeFactors_card_le_log
#print axioms guard_log_budget
#print axioms eventually_guardBanks
end
end GreavesV2
