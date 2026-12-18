import CP20.EvenSeries

/-!
# A linear perturbation of a series in squares

The odd coefficients in the monic factor are O(c), and O(ηc) away
from degree 1. The even coefficients move by only O(ηc²).
-/
noncomputable section
open IsUltrametricDist PowerSeries Filter Topology Finset
namespace CP20.Tate
variable {K : Type} [NormedField K] {W U V Q A : PowerSeries K}
variable {c : K} {d : ℕ} {b η : ℝ}

theorem linear_coeff (c : K) (n : ℕ) :
    coeff n (C c*X) = if n = 1 then c else 0 := by
  rw [coeff_C_mul,coeff_X]
  split <;> simp

theorem cap_linear (c : K) : Cap (C c*X) ‖c‖ := by
  intro n
  rw [linear_coeff]
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

variable [IsUltrametricDist K]

theorem perturb_unit (h : Prepared W U d η) (h₁ : Prepared V Q d η)
    (hd : 1 < d) (he : V*Q-W*U = C c*X) :
    Cap (V-W) ‖c‖ ∧ Cap (Q-U) (‖c‖*η) := by
  have hw := (h.stable h₁ (by rw [he];exact cap_linear c)).1
  refine ⟨hw,h₁.monic.divide_all (h₁.vanish.sub h.vanish)
    (mul_nonneg (norm_nonneg _) h.nonneg) ?_⟩
  intro n hn
  have hh := (hw.mul h.constant) n
  have h0 : coeff n ((V-W)*C (constantCoeff U)) = 0 := by
    rw [coeff_mul_C,(h₁.monic.diff h.monic) _ hn,zero_mul]
  have hf := congrArg (coeff n) he
  rw [linear_coeff,ite_eq_right (by omega)] at hf
  have ha : coeff n (V*(Q-U)) = -coeff n ((V-W)*(U-C (constantCoeff U))) := by
    rw [eq_neg_iff_add_eq_zero,← map_add,show V*(Q-U)+(V-W)*(U-C (constantCoeff U)) =
      V*Q-W*U-(V-W)*C (constantCoeff U) by ring,map_sub,hf,h0,sub_zero]
  rw [ha,norm_neg]
  exact hh

theorem perturb_away (h : Prepared W U d η) (h₁ : Prepared V Q d η)
    (hd : 1 < d) (he : V*Q-W*U = C c*X) (n : ℕ) (hn : n ≠ 1) :
    ‖coeff n (V-W)‖ ≤ ‖c‖*η := by
  obtain ⟨hw,hu⟩ := perturb_unit h h₁ hd he
  have hh := ((hw.mul h.constant).add (h₁.monic.bounded.mul hu)).neg n
  rw [one_mul,max_self,show -((V-W)*(U-C (constantCoeff U))+V*(Q-U)) =
    (V-W)*C (constantCoeff U)-(V*Q-W*U) by ring,he,map_sub,linear_coeff,
    ite_eq_right hn,sub_zero,coeff_mul_C,norm_mul,h.unit,mul_one] at hh
  exact hh

variable [CharP K 2]

theorem perturb_even (h : Prepared W U d η) (h₁ : Prepared V Q (2*d) η)
    (hd : 0 < d) (he : V*Q-twice W*twice U = C c*X) :
    Cap (evenPart (V-twice W)) (‖c‖^2*η) ∧ Cap (evenPart (Q-twice U)) (‖c‖^2*η) := by
  have ht := h.twice_prepared
  obtain ⟨hw,hu⟩ := perturb_unit ht h₁ (by omega) he
  have hh := (hw.mul hu).neg.even_bound
  have heq : -((V-twice W)*(Q-twice U)) =
      (V-twice W)*twice U + twice W*(Q-twice U) - C c*X := by rw [← he];ring
  rw [heq,even_sub,even_linear_term,sub_zero,even_linear,← mul_assoc,← sq] at hh
  exact linear_stability ht ht.monic (h₁.monic.diff ht.monic).even_bound
    (h₁.vanish.sub ht.vanish).even_bound hh.nonneg hh

theorem even_change (h : Prepared W U d η) (h₁ : Prepared V Q (2*d) η)
    (hd : 0 < d) (he : V*Q-twice W*twice U = C c*X) (n : ℕ) :
    ‖coeff (2*n) V - coeff n W‖ ≤ ‖c‖^2*η := by
  have hh := (perturb_even h h₁ hd he).1 (2*n)
  rwa [coeff_even,ite_eq_left (dvd_mul_right _ _),map_sub,twice,coeff_expand_mul] at hh

end CP20.Tate
