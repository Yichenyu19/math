import GreavesPrimeDeletedBands

/-!
# Uniform local Euler factors for the R36 singleton tightness argument
-/

open Set Finset Real Filter
open scoped BigOperators Nat.Prime Topology

namespace GreavesMertens

private theorem log_one_add_error {x : ℝ} (hx : 0 ≤ x) :
    |log (1+x)-x| ≤ x^2 := by
  have h₀ : 0 < 1+x := by linarith
  have hdown := Real.log_le_sub_one_of_pos h₀
  have hup := Real.log_le_sub_one_of_pos (inv_pos.mpr h₀)
  rw [log_inv] at hup
  have hi : 1-(1+x)⁻¹ = x/(1+x) := by field_simp; ring
  have h₁ : x - x/(1+x) ≤ x^2 := by
    apply sub_le_iff_le_add.mpr
    have hq : x - x/(1+x) = x^2/(1+x) := by field_simp; ring
    linarith only [(div_le_self (sq_nonneg x) (show 1 ≤ 1+x by linarith)), hq]
  rw [abs_of_nonpos (by linarith only [hdown])]
  linarith only [hup,hi,h₁]

private theorem odds_log_atom_error {p : ℕ} (hp : p.Prime) {θ : ℝ}
    (hθlow : 1/((p : ℝ)+1) ≤ θ) (hθhigh : θ ≤ 1/(p : ℝ)) :
    |log (1+θ/(1-θ))-1/(p : ℝ)| ≤ 6/(p : ℝ)^2 := by
  let w := θ/(1-θ)
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : (0:ℝ) < p := by linarith
  have hpert : |w-1/(p : ℝ)| ≤ 2/(p : ℝ)^2 := (reciprocal_weight_perturbation hp hθlow hθhigh).2
  have hθ₀ : 0 ≤ θ := (by positivity : 0 ≤ 1/((p:ℝ)+1)).trans hθlow
  have hθ₁ : θ < 1 := hθhigh.trans_lt ((div_lt_iff₀ hp₀).mpr (by linarith))
  have hw₀ : 0 ≤ w := div_nonneg hθ₀ (sub_nonneg.mpr hθ₁.le)
  have h₂ : 2/(p : ℝ)^2 ≤ 1/(p:ℝ) := by
    field_simp [hp₀.ne']
    nlinarith only [hp₂,mul_nonneg hp₀.le (show 0 ≤ (p:ℝ)-2 by linarith)]
  have hw₂ : w ≤ 2/(p : ℝ) := by linarith only [(abs_le.mp hpert).2,h₂,add_div (1:ℝ) 1 (p:ℝ)]
  have hq : w^2 ≤ 4/(p : ℝ)^2 := by
    calc
      _ ≤ (2/(p:ℝ))^2 := pow_le_pow_left₀ hw₀ hw₂ _
      _ = _ := by ring
  change |log (1+w)-1/(p:ℝ)| ≤ _
  calc
    _ = |(log (1+w)-w)+(w-1/(p:ℝ))| := by ring_nf
    _ ≤ |log (1+w)-w|+|w-1/(p:ℝ)| := abs_add_le ..
    _ ≤ _ := by
      linarith only [log_one_add_error hw₀,hq,hpert,add_div (4:ℝ) 2 ((p:ℝ)^2)]

noncomputable def localOddsProduct (D l r : ℝ) (E : Finset ℕ) (θ : ℕ → ℝ) : ℝ :=
  ∏ p ∈ primeBand (D^l) (D^r) \ E, (1+θ p/(1-θ p))

theorem localOddsProduct_log_error {D a l r C : ℝ} (hD : 1 < D) (ha : 0 < a)
    (hal : a ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (hDa : 2 ≤ D^a)
    (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) (hprod : (∏ p ∈ E, (p : ℝ)) ≤ D^C)
    (θ : ℕ → ℝ) (hθ : ∀ p ∈ primeBand (D^l) (D^r) \ E, 1/((p:ℝ)+1) ≤ θ p ∧ θ p ≤ 1/(p:ℝ)) :
    0 < localOddsProduct D l r E θ ∧
    |log (localOddsProduct D l r E θ)-log (r/l)| ≤
      2*mertensConstant/(a*log D) + (C/a+6*(log (1/a)+2*mertensConstant/(a*log D)))/D^a := by
  have hD₀ : 0 < D := by linarith
  have hp p (hp : p ∈ primeBand (D^l) (D^r) \ E) : p.Prime :=
    ((mem_primeBand (rpow_nonneg hD₀.le _) (rpow_nonneg hD₀.le _)).mp
      (Finset.mem_sdiff.mp hp).1).2.2
  have hq p (hm : p ∈ primeBand (D^l) (D^r) \ E) : 0 < 1+θ p/(1-θ p) := by
    have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast (hp p hm).two_le
    have hp₀ : (0:ℝ) < p := by linarith
    have hθ₀ : 0 ≤ θ p := (by positivity : 0 ≤ 1/((p:ℝ)+1)).trans (hθ p hm).1
    have hθ₁ : θ p < 1 := (hθ p hm).2.trans_lt ((div_lt_iff₀ hp₀).mpr (by linarith))
    have hw₀ : 0 ≤ θ p/(1-θ p) := div_nonneg hθ₀ (sub_nonneg.mpr hθ₁.le)
    linarith only [hw₀]
  refine ⟨Finset.prod_pos hq,?_⟩
  rw [localOddsProduct, log_prod (fun p hm => (hq p hm).ne')]
  exact deleted_power_band_error hD ha hal hlr hr hDa (show (0:ℝ) ≤ 6 by norm_num) E hE hprod
    (fun p => log (1+θ p/(1-θ p))) (fun p hm => odds_log_atom_error (hp p hm) (hθ p hm).1 (hθ p hm).2)

/-- Uniform convergence of the product on all retained boxes with
a fixed positive lower cutoff. In R36 take r=1/2, l=b. -/
theorem localOddsProduct_eventually {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ {l r h₀ : ℝ}, a ≤ l → l ≤ r → r ≤ 1 → h₀ ≤ a →
      ∀ (S E : Finset ℕ), S ⊆ Nat.primesLE ⌊D^h₀⌋₊ →
      (∀ p ∈ E, p.Prime) → (∏ p ∈ E, (p : ℝ)) ≤ D^(4:ℝ) →
      ∀ (θ : ℕ → ℝ), (∀ p ∈ primeBand (D^l) (D^r) \ (S ∪ E),
        1/((p:ℝ)+1) ≤ θ p ∧ θ p ≤ 1/(p:ℝ)) →
      |localOddsProduct D l r (S ∪ E) θ-r/l| < ε := by
  let e (D : ℝ) := 2*mertensConstant/(a*log D)
  have hl : Tendsto (fun D : ℝ => a*log D) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop ha
  have he : Tendsto e atTop (𝓝 0) := tendsto_const_nhds.div_atTop hl
  have hh : Tendsto (fun D : ℝ => (4/a+6*(log (1/a)+e D))/D^a) atTop (𝓝 0) :=
    (tendsto_const_nhds.add ((tendsto_const_nhds.add he).const_mul 6)).div_atTop (tendsto_rpow_atTop ha)
  have hf : Tendsto (fun D : ℝ => e D + (4/a+6*(log (1/a)+e D))/D^a) atTop (𝓝 0) := by
    simpa only [add_zero] using he.add hh
  have hδ : 0 < min 1 (ε*a/2) := lt_min (by norm_num) (by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop (2:ℝ)),
    hf.eventually (gt_mem_nhds hδ)] with D hD hDa heε l r h₀ hal hlr hr hh₀ S E hS hE hprod θ hθ
  have hD₀ : 0 < D := by linarith
  have hdisj : Disjoint (primeBand (D^l) (D^r)) S := by
    apply Finset.disjoint_left.mpr
    intro p hp hpS
    have h₁ := ((mem_primeBand (rpow_nonneg hD₀.le _) (rpow_nonneg hD₀.le _)).mp hp).1
    have h₂ := (Nat.le_floor_iff (rpow_nonneg hD₀.le _)).mp (Nat.mem_primesLE.mp (hS hpS)).1
    exact (not_lt_of_ge (h₂.trans (rpow_le_rpow_of_exponent_le hD.le (hh₀.trans hal)))) h₁
  have hsets : primeBand (D^l) (D^r) \ (S ∪ E) = primeBand (D^l) (D^r) \ E := by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_union]
    constructor
    · tauto
    · rintro ⟨hp,hpE⟩
      exact ⟨hp,fun h => h.elim (fun hpS => Finset.disjoint_left.mp hdisj hp hpS) hpE⟩
  rw [hsets] at hθ
  have hEq : localOddsProduct D l r (S ∪ E) θ = localOddsProduct D l r E θ := by
    unfold localOddsProduct
    rw [hsets]
  rw [hEq]
  obtain ⟨hp,hlog⟩ := localOddsProduct_log_error hD ha hal hlr hr hDa E hE hprod θ hθ
  have hl₀ := ha.trans_le hal
  have hr₀ := hl₀.trans_le hlr
  have hratio := div_pos hr₀ hl₀
  have hdif := hlog.trans_lt heε
  let v := log (localOddsProduct D l r E θ)-log (r/l)
  have hv : |v| ≤ 1 := (hdif.trans_le (min_le_left _ _)).le
  have hm := Real.abs_exp_sub_one_le hv
  have hfac : localOddsProduct D l r E θ-r/l = (r/l)*(exp v-1) := by
    rw [show v = log (localOddsProduct D l r E θ)-log (r/l) from rfl,
      exp_sub,exp_log hp,exp_log hratio]
    field_simp [hratio.ne',hl₀.ne',hr₀.ne']
  have hbound : r/l ≤ 1/a :=
    (div_le_div_of_nonneg_right hr hl₀.le).trans (one_div_le_one_div_of_le ha hal)
  rw [hfac,abs_mul,abs_of_pos hratio]
  calc
    _ ≤ (1/a)*(2*|v|) := mul_le_mul hbound hm (abs_nonneg _) (by positivity)
    _ < (1/a)*(2*(ε*a/2)) := by
      gcongr
      exact hdif.trans_le (min_le_right _ _)
    _ = ε := by field_simp

#print axioms localOddsProduct_log_error
#print axioms localOddsProduct_eventually

end GreavesMertens

#print axioms GreavesMertens.log_one_add_error

#print axioms GreavesMertens.odds_log_atom_error
