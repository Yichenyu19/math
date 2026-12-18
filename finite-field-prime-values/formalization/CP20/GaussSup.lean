import CP20.SeparatedGrid

/-!
# Supremum control implies coefficientwise control: the closed-disc Gauss bound
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] [IsUltrametricDist K] {P : K[X]} {S : Finset K}
variable {b : ℝ} {n : ℕ}

theorem separated_bound (hd : P.natDegree ≤ n) (hs : n < S.card)
    (hu : ∀ x ∈ S, ‖x‖ ≤ 1) (hf : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖x-y‖ = 1)
    (h : ∀ x ∈ S, ‖P.eval x‖ ≤ b) : Cap (P : PowerSeries K) b := by
  classical
  induction n generalizing P S with
  | zero =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hs
    have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    have hh := h x hx
    rw [he,Polynomial.eval_C] at hh
    rw [he,Polynomial.coe_C]
    exact (Cap.C _).mono hh
  | succ n ih =>
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hs)
    let Q := P /ₘ (Polynomial.X-Polynomial.C a)
    have hq : Q.natDegree ≤ n := by
      rw [show Q = _ from rfl,Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C a),
        Polynomial.natDegree_X_sub_C]
      omega
    have hr := Polynomial.X_sub_C_mul_divByMonic_eq_sub_modByMonic P a
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hr
    have hh : Cap (Q : PowerSeries K) b := by
      apply ih hq (S:=S.erase a) (by rw [card_erase_of_mem ha];omega)
        (fun x hx => hu x (mem_of_mem_erase hx))
        (fun x hx y hy => hf x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
      intro x hx
      obtain ⟨hn,hx'⟩ := mem_erase.mp hx
      have ht := congrArg (fun F : K[X] => F.eval x) hr
      simp only [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_sub,Polynomial.eval_C] at ht
      rw [← one_mul ‖Q.eval x‖,← hf x hx' a ha hn,← norm_mul,ht]
      exact (minus_bound _ _).trans (max_le (h x hx') (h a ha))
    have hX : Cap (X : PowerSeries K) 1 := by
      simpa only [pow_one] using (X_distinguished K 1).bounded
    have hx := hX.sub ((Cap.C _).mono (hu _ ha))
    rw [max_self] at hx
    have ht := (hx.unit_mul hh).add ((Cap.C _).mono (h _ ha))
    rw [max_self,← Polynomial.coe_X,← Polynomial.coe_C,← Polynomial.coe_sub,← Polynomial.coe_mul,
      ← Polynomial.coe_C,← Polynomial.coe_add,hr,sub_add_cancel] at ht
    exact ht

theorem gauss_bound [IsAlgClosed K] [CharP K 2]
    (h : ∀ x : K, ‖x‖ ≤ 1 → ‖P.eval x‖ ≤ b) : Cap (P:PowerSeries K) b := by
  obtain ⟨S,hs,hu,hf⟩ := separated_grid K P.natDegree
  exact separated_bound le_rfl hs hu hf (fun x hx => h x (hu _ hx))

end CP20.Tate
