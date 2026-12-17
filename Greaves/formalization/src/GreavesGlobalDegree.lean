import GreavesActualClass
import GreavesLabelsScale
import Mathlib.Tactic

/-! R37: the deterministic labels use *original*, disjoint interval classes
to bound the global degrees, not separate rounded upper estimates. -/
noncomputable section
open Filter
open scoped BigOperators

namespace GreavesFinite

private theorem gc_tally_filter (f : α → Bool) (l : List α) :
    tally f l = (l.filter f).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp [tally, h, ih, Nat.add_comm]

private def originalClassHits (beta tau U X Y : ℕ) (t : Bool) (u p : ℕ) : Finset ℕ :=
  (((r05Before beta tau U X Y t u).filter (fun m => decide (p ∣ m))).map (u * ·)).toFinset

private theorem originalClassHits_card (beta tau U X Y : ℕ) (t : Bool) (u p : ℕ) :
    (originalClassHits beta tau U X Y t u p).card = actualClassM beta tau U X Y t u p := by
  unfold originalClassHits
  have hnodup : (((r05Before beta tau U X Y t u).filter (fun m => decide (p ∣ m))).map (u * ·)).Nodup :=
    (List.filter_sublist.map (u * ·)).nodup (by
      rw [r05_reconstruct_bucket beta tau U X Y t u]
      exact List.filter_sublist.nodup (translatedInterval_nodup Y X))
  rw [List.toFinset_card_of_nodup hnodup, List.length_map, actualClassM, divisorCount, gc_tally_filter]
  rfl

private theorem originalClassHits_spec {beta tau U X Y u p n : ℕ} {t : Bool}
    (h : n ∈ originalClassHits beta tau U X Y t u p) :
    n ∈ translatedInterval Y X ∧ p ∣ n ∧ r05Classify beta tau U X n = some (t,u) := by
  simp only [originalClassHits, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at h
  obtain ⟨m, hm, rfl⟩ := h
  have hbefore : u*m ∈ (r05Before beta tau U X Y t u).map (u * ·) := List.mem_map.mpr ⟨m, hm.1, rfl⟩
  rw [r05_reconstruct_bucket beta tau U X Y t u] at hbefore
  exact ⟨(r05_mem_bucket.mp hbefore).1, dvd_mul_of_dvd_right hm.2 _, (r05_mem_bucket.mp hbefore).2⟩

/-- A single translated interval controls each prime's **global** demand,
because the original class hit sets are disjoint. Allows any finite family
of distinct class identifiers, hence in particular either real threshold. -/
theorem actualClassM_sum_le_interval (beta tau U X Y p : ℕ) (t : Bool) (classes : Finset ℕ) :
    (∑ u ∈ classes, actualClassM beta tau U X Y t u p) ≤ (Y+X)/p - Y/p := by
  classical
  let hits := originalClassHits beta tau U X Y t
  let old := (translatedInterval Y X).filter (fun n => decide (p ∣ n))
  have hsub : classes.biUnion (fun u => hits u p) ⊆ old.toFinset := by
    intro n hn
    obtain ⟨u, hu, h⟩ := Finset.mem_biUnion.mp hn
    have hn' := originalClassHits_spec h
    simpa [old] using And.intro hn'.1 hn'.2.1
  have hd : ∀ u ∈ classes, ∀ v ∈ classes, u ≠ v → Disjoint (hits u p) (hits v p) := by
    intro u _ v _ hn
    apply Finset.disjoint_left.mpr
    intro n h₁ h₂
    apply hn
    have he := (originalClassHits_spec h₁).2.2.symm.trans (originalClassHits_spec h₂).2.2
    simpa using he
  have hcardold : old.toFinset.card = (Y+X)/p - Y/p := by
    rw [List.toFinset_card_of_nodup (List.filter_sublist.nodup (translatedInterval_nodup Y X)),
      ← translatedInterval_modulus]
    exact (gc_tally_filter _ _).symm
  calc
    _ = ∑ u ∈ classes, (hits u p).card :=
      Finset.sum_congr rfl fun u _ => (originalClassHits_card beta tau U X Y t u p).symm
    _ = (classes.biUnion (fun u => hits u p)).card := (Finset.card_biUnion hd).symm
    _ ≤ _ := hcardold ▸ Finset.card_le_card hsub

theorem actualClassM_sum_le_density (beta tau U X Y p : ℕ) (t : Bool)
    (classes : Finset ℕ) (hp : 0 < p) :
    ((∑ u ∈ classes, actualClassM beta tau U X Y t u p : ℕ) : ℝ) ≤ (X : ℝ)/p + 1 := by
  have h₀ := actualClassM_sum_le_interval beta tau U X Y p t classes
  have h₁ := (interval_discrepancy Y X p hp).1
  have h₂ : p * (∑ u ∈ classes, actualClassM beta tau U X Y t u p) ≤ X + p := by
    have hh := (Nat.mul_le_mul_left p h₀).trans h₁
    simpa using hh
  have h₂R : (p : ℝ) * ((∑ u ∈ classes, actualClassM beta tau U X Y t u p : ℕ) : ℝ) ≤ X + p := by
    exact_mod_cast h₂
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h₃ : ((∑ u ∈ classes, actualClassM beta tau U X Y t u p : ℕ) : ℝ) ≤ ((X : ℝ)+p)/p :=
    (le_div_iff₀ hp').mpr (by simpa only [mul_comm] using h₂R)
  simpa only [add_div, div_self hp'.ne'] using h₃


/-- Any natural part of the exact old short moment contributes no more than
the common interval scale, after summing across a threshold. Applies both
to free demands and to nonfree fixed-base incidences. -/
theorem original_class_degree_cap (beta tau U X Y p : ℕ) (t : Bool)
    (classes : Finset ℕ) (weights : ℕ → ℕ) (s : ℝ)
    (hX : 1 ≤ X) (hp : 0 < p) (hs : s ≤ 1)
    (hpSize : (X : ℝ)^s ≤ (p : ℝ))
    (hweights : ∀ u ∈ classes, weights u ≤ actualClassM beta tau U X Y t u p) :
    (∑ u ∈ classes, weights u) ≤ ⌊2 * (X : ℝ)^(1-s)⌋₊ := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hxpos : (0 : ℝ) < X := by linarith
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp
  have hspos : 0 < (X : ℝ)^s := Real.rpow_pos_of_pos hxpos _
  have hone : 1 ≤ (X : ℝ)^(1-s) := Real.one_le_rpow hx (by linarith)
  have hdiv : (X : ℝ)/(p : ℝ) ≤ (X : ℝ)^(1-s) := by
    calc
      _ ≤ (X : ℝ)/(X : ℝ)^s := div_le_div_of_nonneg_left hxpos.le hspos hpSize
      _ = _ := by
        rw [Real.rpow_sub hxpos, Real.rpow_one]
  apply Nat.le_floor
  have hsum : ((∑ u ∈ classes, weights u : ℕ) : ℝ) ≤
      ((∑ u ∈ classes, actualClassM beta tau U X Y t u p : ℕ) : ℝ) := by
    exact_mod_cast Finset.sum_le_sum hweights
  have hd := hsum.trans (actualClassM_sum_le_density beta tau U X Y p t classes hp)
  linarith

/-- From a unit bottom base whose mass is at least P/2, plus at least one
slot per reserve row, the total free degree is at least P/2. This avoids
requiring any upper bounds for top or bulk contributions at this step. -/
theorem total_free_degree_from_bottom_unit {ξ N K : ℕ} {T ρ : ℝ}
    (hK : 1 ≤ K) (hslots : K * ξ ≤ N) (hξ : ρ * T / 2 ≤ (ξ : ℝ)) :
    ρ * T / 2 ≤ (N : ℝ) := by
  have hh : ξ ≤ K * ξ := by simpa using Nat.mul_le_mul_right ξ hK
  exact hξ.trans (by exact_mod_cast hh.trans hslots)

/-- Uniform lower class demand from a reserve mass bounded below by
ρT/2, while T = XV/u and u ≤ X^a. -/
theorem class_degree_lower_at_scale {X u N : ℕ} {a V c ρ : ℝ}
    (hX : 1 < X) (hu : 0 < u) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (huSize : (u : ℝ) ≤ (X : ℝ)^a) (hV : c / Real.log (X : ℝ) ≤ V)
    (hMass : ρ * ((X : ℝ)*V/u) / 2 ≤ (N : ℝ)) :
    (ρ*c/2) * (X : ℝ)^(1-a) / Real.log (X : ℝ) ≤ (N : ℝ) := by
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hxpos : (0 : ℝ) < X := zero_lt_one.trans hx
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos hx
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hT : c / Real.log (X : ℝ) * (X : ℝ)^(1-a) ≤ (X : ℝ)*V/u := by
    apply (le_div_iff₀ huR).mpr
    calc
      _ ≤ (c / Real.log (X : ℝ) * (X : ℝ)^(1-a)) * (X : ℝ)^a :=
        mul_le_mul_of_nonneg_left huSize (by positivity)
      _ = (X : ℝ) * (c / Real.log (X : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hxpos, show 1 - a + a = 1 by ring, Real.rpow_one, mul_comm]
      _ ≤ (X : ℝ)*V := mul_le_mul_of_nonneg_left hV hxpos.le
  calc
    _ = (ρ/2) * (c / Real.log (X : ℝ) * (X : ℝ)^(1-a)) := by ring
    _ ≤ (ρ/2) * ((X : ℝ)*V/u) := mul_le_mul_of_nonneg_left hT (by positivity)
    _ = _ := by ring
    _ ≤ _ := hMass


/-- Actual canonical R37 class counts supply both global degree caps and the
strict switching budget. The only reserve bound needed is the lower bound
from that class's unit base. The statement permits Y and the class and prime
families to depend arbitrarily on X. -/
theorem R37_original_class_switch_budget (B : ℕ) {t a ρ c : ℝ}
    (ht : 0 < t) (htmax : t ≤ 2/3) (ha : a < t/2) (hρ : 0 < ρ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ (beta tau U Y : ℕ) (tag : Bool)
      (classes free rough : Finset ℕ) (m base : ℕ → ℕ → ℕ) (N : ℕ → ℕ) (V : ℝ),
      (∀ p ∈ free, 0 < p ∧ (X : ℝ)^(1-t/2) ≤ (p : ℝ)) →
      (∀ p ∈ rough, 0 < p ∧ (X : ℝ)^t ≤ (p : ℝ)) →
      (∀ u ∈ classes, ∀ p ∈ free, m u p ≤ actualClassM beta tau U X Y tag u p) →
      (∀ u ∈ classes, ∀ p ∈ rough, base u p ≤ actualClassM beta tau U X Y tag u p) →
      (∀ p ∉ rough, ∀ u ∈ classes, base u p = 0) →
      (∀ u ∈ classes, 0 < u ∧ (u : ℝ) ≤ (X : ℝ)^a ∧
        ρ * ((X : ℝ)*V/u) / 2 ≤ (N u : ℝ)) →
      c / Real.log (X : ℝ) ≤ V →
      ∃ D M : ℕ, 1 ≤ M ∧ D ≤ M ∧
        (∀ p ∈ free, (∑ u ∈ classes, m u p) ≤ D) ∧
        (∀ p, (∑ u ∈ classes, base u p) ≤ M) ∧
        ∀ u ∈ classes, 2*B^2*D*M < N u := by
  let P := 8*(B : ℝ)^2 + 1
  have hP : 0 < P := by dsimp [P]; positivity
  have hρc : 0 < ρ*c/2 := by positivity
  have hgap : 1-t/2 < 1-a := by linarith
  have hsmall := GreavesLabels.eventual_power_lt_div_log hgap hP hρc
  filter_upwards [eventually_gt_atTop (1 : ℕ), tendsto_natCast_atTop_atTop.eventually hsmall]
    with X hX hsmallX
  intro beta tau U Y tag classes free rough m base N V hf hr hm hb hb0 hu hV
  let D := ⌊2*(X : ℝ)^(t/2)⌋₊
  let M := ⌊2*(X : ℝ)^(1-t)⌋₊
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX.le
  have hxpos : (0 : ℝ) < X := by linarith
  have ht0 : 0 ≤ t/2 := by positivity
  have ht1 : 0 ≤ 1-t := by linarith
  have hD' : (D : ℝ) ≤ 2*(X : ℝ)^(t/2) := Nat.floor_le (by positivity)
  have hM' : (M : ℝ) ≤ 2*(X : ℝ)^(1-t) := Nat.floor_le (by positivity)
  have hMone : 1 ≤ M := by
    apply Nat.le_floor
    have hh := Real.one_le_rpow hx ht1
    norm_cast
    linarith
  have hDM : D ≤ M := Nat.floor_mono
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity))
  refine ⟨D,M,hMone,hDM,?_,?_,?_⟩
  · intro p hp
    have hh := original_class_degree_cap beta tau U X Y p tag classes (fun u => m u p)
      (1-t/2) hX.le (hf p hp).1 (by linarith) (hf p hp).2 (fun u hu => hm u hu p hp)
    simpa only [show 1 - (1-t/2) = t/2 by ring, D] using hh
  · intro p
    by_cases hp : p ∈ rough
    · exact original_class_degree_cap beta tau U X Y p tag classes (fun u => base u p)
        t hX.le (hr p hp).1 (by linarith) (hr p hp).2 (fun u hu => hb u hu p hp)
    · rw [Finset.sum_eq_zero (hb0 p hp)]
      exact Nat.zero_le _
  · intro u huc
    have hNu := class_degree_lower_at_scale hX (hu u huc).1 hc.le hρ.le (hu u huc).2.1 hV (hu u huc).2.2
    have hmul := mul_le_mul hD' hM' (by positivity : (0 : ℝ) ≤ M) (by positivity : 0 ≤ 2*(X : ℝ)^(t/2))
    have he : (X : ℝ)^(t/2) * (X : ℝ)^(1-t) = (X : ℝ)^(1-t/2) := by
      rw [← Real.rpow_add hxpos, show t/2+(1-t) = 1-t/2 by ring]
    have hfinal : 2*(B : ℝ)^2*(D : ℝ)*(M : ℝ) < (N u : ℝ) := calc
      _ = (2*(B : ℝ)^2)*((D : ℝ)*(M : ℝ)) := by ring
      _ ≤ (2*(B : ℝ)^2)*((2*(X : ℝ)^(t/2))*(2*(X : ℝ)^(1-t))) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (8*(B : ℝ)^2)*(X : ℝ)^(1-t/2) := by rw [← he]; ring
      _ ≤ P*(X : ℝ)^(1-t/2) := mul_le_mul_of_nonneg_right (by dsimp [P]; linarith) (by positivity)
      _ < (ρ*c/2)*(X : ℝ)^(1-a) / Real.log (X : ℝ) := hsmallX
      _ ≤ _ := hNu
    exact_mod_cast hfinal

#print axioms actualClassM_sum_le_interval
#print axioms actualClassM_sum_le_density
#print axioms original_class_degree_cap
#print axioms total_free_degree_from_bottom_unit
#print axioms class_degree_lower_at_scale
#print axioms R37_original_class_switch_budget

end GreavesFinite

#print axioms GreavesFinite.gc_tally_filter

#print axioms GreavesFinite.originalClassHits_card

#print axioms GreavesFinite.originalClassHits_spec
