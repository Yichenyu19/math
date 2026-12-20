import CP20.TraceBounds
import CP20.DirectionalP

/-!
# §7: first-order expansion after division by the square of a small coefficient
-/
noncomputable section
open PowerSeries IsUltrametricDist
namespace CP20.Tate
open CP20.Roots
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
variable {A E F : PowerSeries K} {b b' η : ℝ} {d : ℕ} {c : K} {l : List K}

theorem Shape.response_near (ha : Shape A d η) (he : Fades E) (hf : Fades F)
    (h : Cap (E-F) b) : Near b (discResponse A E d) (discResponse A F d) := by
  obtain ⟨p⟩ := ha.factor
  apply Near.sum h.nonneg
  intro x hx
  have hu := p.root_unit hx
  exact (he.near hf h hu).unit_right (ha.vanish.deriv.value_bound ha.bounded.deriv hu)

variable [CharP K 2]

theorem Shape.expansion (ha : Shape A d η) (hd : 0 < d) (he : 2 ∣ d)
    (hf : Fades E) (h : Cap E b) (hb : b < 1)
    (hf' : Fades F) (h' : Cap (E-F) b') :
    ‖discP (A+E) d - (discP A d + discResponse A F d)‖ ≤ max (b^2) b' := by
  rw [← sub_sub,← sub_add_sub_cancel _ (discResponse A E d)]
  exact (norm_add_le_max _ _).trans (max_le_max (ha.variation hd he hf h hb)
    (ha.response_near hf hf' h'))

theorem Shape.sign_expansion (ha : Shape A d η) (hd : 0 < d) (he : 4 ∣ d)
    (hf : Fades E) (h : Cap E b) (hb : b < ‖c‖) (hc : ‖c‖ ≤ 1)
    (hf' : Fades F) (h' : Cap (E-F) b') (hb' : b' < ‖c‖^2) :
    ∃ g : Factor (wild (A+E) c) (2*d) (max η b),
      g.poly.roots.card = 2*d ∧ g.poly.roots.Nodup ∧
      (∀ x, x ∈ g.poly.roots ↔ ‖x‖ ≤ 1 ∧ HasSum (fun n => coeff n (A+E)*x^(2*n)) (c*x)) ∧
      ∀ l : List K, ↑l = g.poly.roots →
        ‖orient l^2 + orient l - (c⁻¹)^2*(discP A d + discResponse A F d)‖ < 1 := by
  have hc' := h.nonneg.trans_lt hb
  have hb₁ := hb.trans_le hc
  have ha' := ha.perturbed hf h hb₁
  obtain ⟨p,g,_,hg,hn,_,hr,_⟩ := ha'.wild_factors hd hc' hc
  refine ⟨g,hg,hn,hr,?_⟩
  intro l hl
  have h1 : ‖orient l^2 + orient l - (c⁻¹)^2 * discP (A+E) d‖ < 1 :=
    (p.sign_bounds g ha' hd he hc' hc hl p.disc_roots).1.trans_lt ha'.small
  have h2 := ha.expansion hd (by omega) hf h hb₁ hf' h'
  rw [← sub_add_sub_cancel _ ((c⁻¹)^2 * discP (A+E) d)]
  apply lt_of_le_of_lt (norm_add_le_max _ _) (max_lt h1 ?_)
  rw [← mul_sub,norm_mul,norm_pow,norm_inv,inv_pow,inv_mul_lt_iff₀ (pow_pos hc' 2),mul_one]
  exact h2.trans_lt (max_lt (pow_lt_pow_left₀ hb h.nonneg (by decide)) hb')

end CP20.Tate
