import GreavesMixedConditionalPacket
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Bounded power states preserve the squarefree packet's quality
margin and consume only eight extra powers of D in the size bound. -/

open Finset Finsupp Real
open scoped BigOperators Nat.Prime

namespace GreavesPowerState

theorem simpleProduct_primeFactors {B : Finset ℕ} (hb : ∀ p ∈ B, p.Prime) :
    (simpleProduct B).primeFactors = B := by
  ext p
  change p ∈ (simpleProduct B).factorization.support ↔ p ∈ B
  rw [Finsupp.mem_support_iff,simpleProduct_factorization hb]
  by_cases hp : p ∈ B <;> simp [hp]

theorem packetInteger_primeFactors {D t : ℕ} (ht : t ≠ 0) {B : Finset ℕ}
    (hB : B ⊆ available D t) :
    (packetInteger t B).primeFactors = (h t).primeFactors ∪ B := by
  have hb (p : ℕ) (hp : p ∈ B) : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp (hB hp)).1
  unfold packetInteger
  rw [Nat.primeFactors_mul (h_ne_zero ht) (simpleProduct_ne_zero hb),simpleProduct_primeFactors hb]

theorem packetInteger_omega {D t : ℕ} (ht : t ≠ 0) {B : Finset ℕ} (hB : B ⊆ available D t) :
    (packetInteger t B).primeFactors.card = (h t).primeFactors.card + B.card := by
  rw [packetInteger_primeFactors ht hB]
  exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
    (fun p hp hpb => (Finset.mem_sdiff.mp (hB hpb)).2 hp))

theorem packetInteger_preserves_margin {D t : ℕ} (hD : 1 < D) (ht : t ∣ Q D)
    {B : Finset ℕ} (hB : B ⊆ available D t) {δ B₀ : ℝ}
    (hH : h t ≤ D^8)
    (hsize : (simpleProduct B:ℝ) ≤ (D:ℝ)^B₀)
    (hmargin : 1+δ < (B.card:ℝ) - Real.log (simpleProduct B:ℝ)/Real.log (D:ℝ)) :
    (packetInteger t B).primeFactors ⊆ Nat.primesLE D ∧
    (packetInteger t B:ℝ) ≤ (D:ℝ)^(B₀+8) ∧
    1+δ < ((packetInteger t B).primeFactors.card:ℝ) -
      Real.log (packetInteger t B:ℝ)/Real.log (D:ℝ) := by
  have hD₀ : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hD₁ : (1:ℝ) < D := by exact_mod_cast hD
  have ht₀ := ne_zero_of_dvd_ne_zero (Q_ne_zero D) ht
  have hb (p : ℕ) (hp : p ∈ B) : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp (hB hp)).1
  have h₀ : (h t:ℝ) ≠ 0 := by exact_mod_cast h_ne_zero ht₀
  have hs₀ : (simpleProduct B:ℝ) ≠ 0 := by exact_mod_cast simpleProduct_ne_zero hb
  refine ⟨?_,?_,?_⟩
  · rw [packetInteger_primeFactors ht₀ hB]
    exact Finset.union_subset (state_primeFactors_le ht) (hB.trans (Finset.sdiff_subset))
  · unfold packetInteger
    push_cast
    have hH' : (h t:ℝ) ≤ (D:ℝ)^(8:ℕ) := by exact_mod_cast hH
    calc
      _ ≤ (D:ℝ)^(8:ℕ) * (D:ℝ)^B₀ := mul_le_mul hH' hsize (by positivity) (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast,← Real.rpow_add hD₀]
        norm_num
        rw [add_comm]
  · have hlog : 0 < Real.log (D:ℝ) := Real.log_pos hD₁
    have hsizeH' : (h t:ℝ) ≤ (D:ℝ)^((h t).primeFactors.card:ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast state_le_D_pow_omega (show D ≠ 0 by omega) ht
    have hlogH := Real.log_le_log (by exact_mod_cast h_pos ht₀) hsizeH'
    rw [Real.log_rpow hD₀] at hlogH
    have hbound : Real.log (h t:ℝ) / Real.log (D:ℝ) ≤ ((h t).primeFactors.card:ℝ) :=
      (div_le_iff₀ hlog).mpr hlogH
    unfold packetInteger at *
    push_cast
    rw [Real.log_mul h₀ hs₀,← packetInteger,packetInteger_omega ht₀ hB]
    push_cast
    rw [add_div]
    linarith

#print axioms packetInteger_primeFactors
#print axioms packetInteger_preserves_margin
end GreavesPowerState
