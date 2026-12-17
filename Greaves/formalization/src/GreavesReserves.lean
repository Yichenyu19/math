import GreavesReconstruction
import GreavesClassAssembly
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! Recover the finite R37 reserve and degree table directly from
explicit pointwise error estimates. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace GreavesReserves

open Finset
open scoped BigOperators
open GreavesRounding GreavesLabels

/-- The signed requirement after removing the rounded bulk and fixed top band. -/
def bottomResidual (H : Finset ℕ) (M B : ℕ → ℕ) (d : ℕ) : ℤ :=
  (M d : ℤ) - (B d : ℤ) - (multiples H M d : ℕ)

/-- The total real reserve for the bottom bases. -/
def reserveMass (S : Finset ℕ) (P : ℝ) : ℝ := ∑ d ∈ S, P / (d : ℝ)

private lemma card_multiples_le (S : Finset ℕ) {Dst l : ℕ}
    (hpos : ∀ d ∈ S, 0 < d) (hmax : ∀ d ∈ S, d ≤ Dst) (hl : 0 < l) :
    (S.filter fun d => l ∣ d).card ≤ Dst / l := by
  classical
  have h := Finset.card_le_card_of_injOn (fun d : ℕ => d / l)
    (s := S.filter (fun d => l ∣ d)) (t := Icc 1 (Dst / l)) ?_ ?_
  · simpa using h
  · intro d hd
    obtain ⟨hdS, hld⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hpos d hdS) hld) hl,
      Nat.div_le_div_right (hmax d hdS)⟩
  · intro d hd e he hre
    have hd' := Nat.mul_div_cancel' (mem_filter.mp hd).2
    have he' := Nat.mul_div_cancel' (mem_filter.mp he).2
    change d / l = e / l at hre
    rw [← hd', ← he', hre]

private lemma inverse_error_sum (S : Finset ℕ) (Dst : ℕ) (C E B : ℝ)
    (hpos : ∀ d ∈ S, 0 < d) (hmax : ∀ d ∈ S, d ≤ Dst)
    (hrec : ∀ l ∈ S, (∑ d ∈ S.filter (fun d => l ∣ d), (1 : ℝ) / (d : ℝ)) ≤ C / (l : ℝ))
    (hE : 0 ≤ E) (hB : 0 ≤ B) {l : ℕ} (hlS : l ∈ S) :
    (∑ d ∈ S.filter (fun d => l ∣ d), B * (E / (d : ℝ) + 1)) ≤
      B * (E * C + (Dst : ℝ)) / (l : ℝ) := by
  classical
  let A := S.filter (fun d => l ∣ d)
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hpos l hlS
  have hcard₀ := card_multiples_le S hpos hmax (hpos l hlS)
  have hcard : (A.card : ℝ) ≤ (Dst : ℝ) / (l : ℝ) := by
    apply (le_div_iff₀ hl0).mpr
    have hcast : A.card * l ≤ Dst := (Nat.le_div_iff_mul_le (hpos l hlS)).mp hcard₀
    exact_mod_cast hcast
  have hm : (∑ d ∈ A, E / (d : ℝ)) = E * (∑ d ∈ A, (1 : ℝ) / (d : ℝ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    simp [div_eq_mul_inv]
  change (∑ d ∈ A, B * (E / (d : ℝ) + 1)) ≤ _
  rw [← mul_sum, sum_add_distrib, hm]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  calc
    _ ≤ B * (E * (C / (l : ℝ)) + (Dst : ℝ)/(l : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hrec l hlS) hE) hcard) hB
    _ = _ := by simp only [div_eq_mul_inv]; ring

private lemma coeff_cast (S : Finset ℕ) (f : ℕ → ℤ) (d : ℕ) :
    ((coefficients S f d : ℤ) : ℝ) = coefficients S (fun n => (f n : ℝ)) d := by
  unfold coefficients
  push_cast
  rfl

/-- R37's signed bottom residual has positive natural coefficients when the
fixed reserve dominates both the reciprocal and unit parts of the error.
This proves the stated pointwise coefficient bound and exact moments. -/
theorem positive_bottom_reserves (S H : Finset ℕ) (M B : ℕ → ℕ) (Dst : ℕ)
    (P C E C₁ : ℝ)
    (hS : DivisorClosed S) (hpos : ∀ d ∈ S, 0 < d) (hmax : ∀ d ∈ S, d ≤ Dst)
    (hrec : ∀ l ∈ S, (∑ d ∈ S.filter (fun d => l ∣ d), (1 : ℝ) / (d : ℝ)) ≤ C / (l : ℝ))
    (hE : 0 ≤ E) (hC₁ : 0 ≤ C₁)
    (hErr : ∀ d ∈ S,
      |(bottomResidual H M B d : ℝ) - multiples S (fun l => P / (l : ℝ)) d| ≤
        C₁ * (E / (d : ℝ) + 1))
    (hroom : C₁*(E*C + (Dst : ℝ)) < P) :
    ∃ ξ : ℕ → ℕ,
      (∀ l ∈ S, 0 < ξ l ∧
        |(ξ l : ℝ) - P / (l : ℝ)| ≤ C₁*(E*C + (Dst : ℝ)) / (l : ℝ)) ∧
      (∀ d ∈ S, ((multiples S ξ d : ℕ) : ℤ) = bottomResidual H M B d) := by
  classical
  let L := bottomResidual H M B
  have herr (l : ℕ) (hl : l ∈ S) :
      |((coefficients S L l : ℤ) : ℝ) - P/(l : ℝ)| ≤ C₁*(E*C + (Dst : ℝ))/(l : ℝ) := by
    rw [coeff_cast]
    exact (coefficient_error_bound S hS hpos _ _ _ hErr hl).trans
      (inverse_error_sum S Dst C E C₁ hpos hmax hrec hE hC₁ hl)
  have hp (l : ℕ) (hl : l ∈ S) : 0 < coefficients S L l := by
    have hlt := div_lt_div_of_pos_right hroom (show 0 < (l : ℝ) by exact_mod_cast hpos l hl)
    have hi := (abs_le.mp (herr l hl)).1
    exact_mod_cast (show 0 < ((coefficients S L l : ℤ) : ℝ) by linarith)
  let ξ : ℕ → ℕ := fun l => (coefficients S L l).toNat
  have hξ (l : ℕ) (hl : l ∈ S) : (ξ l : ℤ) = coefficients S L l := Int.toNat_of_nonneg (hp l hl).le
  refine ⟨ξ, ?_, ?_⟩
  · intro l hl
    have hcast : (ξ l : ℝ) = ((coefficients S L l : ℤ) : ℝ) := by exact_mod_cast hξ l hl
    exact ⟨by exact_mod_cast (show (0 : ℤ) < ξ l by rw [hξ l hl]; exact hp l hl),
      by simpa only [hcast] using herr l hl⟩
  · intro d hd
    change ((multiples S ξ d : ℕ) : ℤ) = L d
    have hh := multiples_coefficients S hS hpos L hd
    unfold multiples at hh ⊢
    push_cast
    rw [← hh]
    apply sum_congr rfl
    intro l hl
    exact hξ l (mem_filter.mp hl).1

/-- The d=1 residual controls the entire bottom row cardinality with only
one pointwise error; it does not accumulate one error per bottom base. -/
theorem bottom_mass_estimate (S : Finset ℕ) (ξ : ℕ → ℕ) (L : ℕ → ℤ) (P E₁ : ℝ)
    (h1 : ((multiples S ξ 1 : ℕ) : ℤ) = L 1)
    (hErr : |(L 1 : ℝ) - multiples S (fun l => P / (l : ℝ)) 1| ≤ E₁) :
    |((∑ l ∈ S, ξ l : ℕ) : ℝ) - reserveMass S P| ≤ E₁ := by
  have he : (∑ l ∈ S, (ξ l : ℤ)) = L 1 := by
    unfold multiples at h1
    simpa using h1
  have hcast : ((∑ l ∈ S, ξ l : ℕ) : ℝ) = (L 1 : ℝ) := by exact_mod_cast he
  simpa [hcast, multiples, reserveMass] using hErr

#print axioms positive_bottom_reserves
#print axioms bottom_mass_estimate

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- Incidence measure of all packets containing a given label. -/
def incidenceMass (F : Finset (Finset τ)) (w : Finset τ → ℝ) (p : τ) : ℝ :=
  ∑ s ∈ F.filter (fun s => p ∈ s), w s

/-- Weighting all K/K+1 reserve packets gives the exact normalization
Σ_p b_p=K+1/2 by counting incidences, not by assuming a new total. -/
theorem incidence_average_total (F₀ F₁ : Finset (Finset τ)) (w₀ w₁ : Finset τ → ℝ)
    (K : ℕ) (h₀ : ∀ s ∈ F₀, s.card = K) (h₁ : ∀ s ∈ F₁, s.card = K+1)
    (hw₀ : ∑ s ∈ F₀, w₀ s = 1) (hw₁ : ∑ s ∈ F₁, w₁ s = 1) :
    (∑ p : τ, (incidenceMass F₀ w₀ p + incidenceMass F₁ w₁ p)/2) = (K : ℝ)+1/2 := by
  classical
  have h (F : Finset (Finset τ)) (w : Finset τ → ℝ) (k : ℕ)
      (hk : ∀ s ∈ F, s.card = k) (hw : ∑ s ∈ F, w s = 1) :
      ∑ p, incidenceMass F w p = (k : ℝ) := by
    unfold incidenceMass
    simp_rw [sum_filter]
    rw [sum_comm]
    calc
      _ = ∑ s ∈ F, (s.card : ℝ) * w s := by
        apply sum_congr rfl
        intro s _
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
        simp
      _ = ∑ s ∈ F, (k : ℝ) * w s := by
        apply sum_congr rfl
        intro s hs
        rw [hk s hs]
      _ = _ := by rw [← mul_sum, hw, mul_one]
  rw [← sum_div, sum_add_distrib, h F₀ w₀ K h₀ hw₀, h F₁ w₁ (K+1) h₁ hw₁]
  push_cast
  ring

private lemma label_card_le (val : τ ↪ ℕ) {Dst : ℕ}
    (hval : ∀ p, 0 < val p ∧ val p ≤ Dst) : Fintype.card τ ≤ Dst := by
  classical
  have h := Finset.card_le_card_of_injOn val (s := (univ : Finset τ))
    (t := Icc 1 Dst) (fun p _ => mem_Icc.mpr (hval p)) val.injective.injOn
  simpa using h

/-- From the individual signed demands and their explicit pointwise estimates,
construct positive natural label demands and prove the total-demand estimate.
The unit errors are charged only once per label. -/
theorem positive_free_demands
    (val : τ ↪ ℕ) (Dst K : ℕ) (L : τ → ℤ) (b : τ → ℝ)
    (U₀ C₂ E Cf bmin : ℝ)
    (hval : ∀ p, 0 < val p ∧ val p ≤ Dst)
    (hU₀ : 0 ≤ U₀) (hC₂ : 0 ≤ C₂) (hE : 0 ≤ E)
    (hb : ∀ p, bmin / (val p : ℝ) ≤ b p)
    (hrec : (∑ p : τ, (1 : ℝ) / (val p : ℝ)) ≤ Cf)
    (hsum : (∑ p, b p) = (K : ℝ) + 1/2)
    (hErr : ∀ p, |(L p : ℝ) - U₀ * b p| ≤ C₂ * (E / (val p : ℝ) + 1))
    (hroom : C₂*(E+(Dst : ℝ)) < U₀*bmin) :
    ∃ m : τ → ℕ, (∀ p, (m p : ℤ) = L p ∧ 0 < m p) ∧
      |((∑ p, m p : ℕ) : ℝ) - ((K : ℝ)+1/2)*U₀| ≤ C₂*(E*Cf+(Dst : ℝ)) := by
  classical
  have hL (p : τ) : 0 < L p := by
    have hp : (0 : ℝ) < val p := by exact_mod_cast (hval p).1
    have hD : (val p : ℝ) ≤ Dst := by exact_mod_cast (hval p).2
    have hs : C₂ * (E / (val p : ℝ) + 1) < U₀ * b p := calc
      _ = (C₂ * (E + (val p : ℝ))) / (val p : ℝ) := by
        field_simp
      _ ≤ (C₂ * (E + (Dst : ℝ))) / (val p : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hD E) hC₂) hp.le
      _ < (U₀ * bmin) / (val p : ℝ) := div_lt_div_of_pos_right hroom hp
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hb p) hU₀
    have he := (abs_le.mp (hErr p)).1
    exact_mod_cast (show (0 : ℝ) < L p by linarith)
  let m (p : τ) : ℕ := (L p).toNat
  have hm (p : τ) : (m p : ℤ) = L p := Int.toNat_of_nonneg (hL p).le
  have hmR (p : τ) : (m p : ℝ) = (L p : ℝ) := by exact_mod_cast hm p
  refine ⟨m, fun p => ⟨hm p, by exact_mod_cast (show (0 : ℤ) < m p by rw [hm]; exact hL p)⟩, ?_⟩
  have hsumE : (∑ p : τ, E / (val p : ℝ)) =
      E * (∑ p : τ, (1 : ℝ) / (val p : ℝ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    simp [div_eq_mul_inv]
  have hsumU : (∑ p : τ, U₀ * b p) = ((K : ℝ) + 1/2) * U₀ := by
    rw [← mul_sum, hsum, mul_comm]
  push_cast
  simp_rw [hmR]
  rw [← hsumU, ← sum_sub_distrib]
  calc
    _ ≤ ∑ p : τ, |(L p : ℝ) - U₀ * b p| := abs_sum_le_sum_abs ..
    _ ≤ ∑ p : τ, C₂ * (E / (val p : ℝ) + 1) := sum_le_sum fun p _ => hErr p
    _ = C₂ * (E * (∑ p : τ, (1 : ℝ) / (val p : ℝ)) + (Fintype.card τ : ℝ)) := by
      rw [← mul_sum, sum_add_distrib, hsumE]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hrec hE)
        (by exact_mod_cast label_card_le val hval)) hC₂

/-- The two strict capacity inequalities in R37 follow from its actual
centered error estimates as soon as their explicit errors fit the margins. -/
theorem strict_slot_budget (K U W Q : ℕ) (U₀ EU EW EQ : ℝ)
    (hU : |(U : ℝ)-U₀| ≤ EU)
    (hW : (W : ℝ) ≤ EW)
    (hQ : |(Q : ℝ)-((K : ℝ)+1/2)*U₀| ≤ EQ)
    (hl : (K : ℝ)*(EU+EW)+EQ < U₀/2)
    (hu : ((K : ℝ)+1)*EU+EQ < U₀/2) :
    K*(U+W) < Q ∧ Q < K*(U+W)+U := by
  obtain ⟨hU₁, hU₂⟩ := abs_le.mp hU
  obtain ⟨hQ₁, hQ₂⟩ := abs_le.mp hQ
  have hk : (0 : ℝ) ≤ K := by positivity
  have hW₀ : (0 : ℝ) ≤ W := by positivity
  have hU' : (K : ℝ)*((U : ℝ)+(W : ℝ)) ≤ (K : ℝ)*(U₀+EU+EW) :=
    mul_le_mul_of_nonneg_left (by linarith) hk
  have hU'' : ((K : ℝ)+1)*(U₀-EU) ≤ ((K : ℝ)+1)*(U : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hW' := mul_nonneg hk hW₀
  constructor
  · exact_mod_cast (show (K : ℝ)*((U : ℝ)+(W : ℝ)) < Q by nlinarith only [hU', hQ₁, hl])
  · exact_mod_cast (show (Q : ℝ) < (K : ℝ)*((U : ℝ)+(W : ℝ)) + U by
      nlinarith only [hU'', hW', hQ₂, hu])

/-- Choose an actual finite subset of bottom rows receiving the extra place.
The upper relation may be non-strict here; strictness is supplied by the preceding theorem. -/
theorem choose_extra_slots {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (K Q : ℕ)
    (hlo : K * (Fintype.card α + Fintype.card β) ≤ Q)
    (hhi : Q ≤ K * (Fintype.card α + Fintype.card β) + Fintype.card α) :
    ∃ E : Finset α, ∃ k : α ⊕ β → ℕ,
      E.card = Q-K*(Fintype.card α+Fintype.card β) ∧
      (∀ a, k (.inl a) = K + if a ∈ E then 1 else 0) ∧
      (∀ b, k (.inr b) = K) ∧ (∑ r, k r) = Q := by
  classical
  obtain ⟨E, _hE, hE⟩ := Finset.exists_subset_card_eq (s := (univ : Finset α))
    (n := Q-K*(Fintype.card α+Fintype.card β)) (by simpa using (show
      Q-K*(Fintype.card α+Fintype.card β) ≤ Fintype.card α by omega))
  let k : α ⊕ β → ℕ := Sum.elim (fun a => K + if a ∈ E then 1 else 0) (fun _ => K)
  refine ⟨E, k, hE, fun _ => rfl, fun _ => rfl, ?_⟩
  have hE' : (∑ a : α, if a ∈ E then (1 : ℕ) else 0) = E.card := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    simp
  rw [Fintype.sum_sum_type]
  change (∑ a : α, (K + (if a ∈ E then 1 else 0))) + (∑ _b : β, K) = Q
  calc
    _ = Fintype.card α*K + E.card + Fintype.card β*K := by
      rw [sum_add_distrib, hE']
      simp
    _ = K*(Fintype.card α+Fintype.card β) + E.card := by ring
    _ = Q := by rw [hE, Nat.add_sub_of_le hlo]

#print axioms incidence_average_total
#print axioms positive_free_demands
#print axioms strict_slot_budget
#print axioms choose_extra_slots


/-- Separate finite row identities for each copy of every given base value. -/
abbrev Copies (S : Finset ℕ) (w : ℕ → ℕ) := Σ n : ↥S, Fin (w n.val)

abbrev NewRows (S H : Finset ℕ) (ξ M : ℕ → ℕ) := Copies S ξ ⊕ Copies H M

def copyBase (S : Finset ℕ) (w : ℕ → ℕ) (i : Copies S w) : ℕ := i.1.val

def baseValue (S H : Finset ℕ) (ξ M : ℕ → ℕ) (i : NewRows S H ξ M) : ℕ :=
  i.elim (copyBase S ξ) (copyBase H M)

@[simp]
theorem card_copies (S : Finset ℕ) (w : ℕ → ℕ) :
    Fintype.card (Copies S w) = ∑ n ∈ S, w n := by
  simp [Finset.sum_attach]

private lemma copy_indicator_sum (S : Finset ℕ) (w : ℕ → ℕ) (d : ℕ) :
    (∑ i : Copies S w, if d ∣ copyBase S w i then (1 : ℕ) else 0) = multiples S w d := by
  classical
  unfold multiples
  rw [sum_filter, Fintype.sum_sigma]
  simp only [copyBase]
  have he : (∑ n : ↥S, if d ∣ n.val then w n.val else 0) =
      ∑ n ∈ S, if d ∣ n then w n else 0 := Finset.sum_coe_sort S (fun n => if d ∣ n then w n else 0)
  rw [← he]
  apply sum_congr rfl
  intro n _
  by_cases hh : d ∣ n.val <;> simp [hh]

/-- No rows are merely postulated: the sums are the actual incidence counts of
the disjoint union of all bottom and top copies. -/
theorem base_rows_count (S H : Finset ℕ) (ξ M : ℕ → ℕ) (d : ℕ) :
    divisorCountOn (univ : Finset (NewRows S H ξ M)) (baseValue S H ξ M) d =
      multiples S ξ d + multiples H M d := by
  unfold divisorCountOn
  rw [card_eq_sum_ones, sum_filter, Fintype.sum_sum_type]
  exact congrArg₂ (·+·) (copy_indicator_sum S ξ d) (copy_indicator_sum H M d)

/-- The plan is usable as a natural-number degree sequence with the real row
types of the proof, and each base moment below the top band is exact. -/
theorem one_class_reserve_plan (S H : Finset ℕ) (M B : ℕ → ℕ)
    (val : τ ↪ ℕ) (b : τ → ℝ) (Dst K : ℕ)
    (P C E C₁ C₂ Cf bmin EW : ℝ)
    (hS : DivisorClosed S) (h1 : 1 ∈ S) (hpos : ∀ d ∈ S, 0 < d) (hmax : ∀ d ∈ S, d ≤ Dst)
    (hrec : ∀ l ∈ S, (∑ d ∈ S.filter (fun d => l ∣ d), (1 : ℝ) / (d : ℝ)) ≤ C / (l : ℝ))
    (hE : 0 ≤ E) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hP : 0 ≤ P)
    (hErr : ∀ d ∈ S,
      |(bottomResidual H M B d : ℝ) - multiples S (fun l => P / (l : ℝ)) d| ≤
        C₁ * (E / (d : ℝ) + 1))
    (hroom : C₁*(E*C + (Dst : ℝ)) < P)
    (hval : ∀ p, 0 < val p ∧ val p ≤ Dst)
    (hb : ∀ p, bmin / (val p : ℝ) ≤ b p)
    (hrecFree : (∑ p : τ, (1 : ℝ) / (val p : ℝ)) ≤ Cf)
    (hsum : (∑ p, b p) = (K : ℝ) + 1/2)
    (hErrFree : ∀ p,
      |(((M (val p) : ℤ) - (B (val p) : ℤ) : ℤ) : ℝ) - reserveMass S P * b p| ≤
        C₂ * (E / (val p : ℝ) + 1))
    (hroomFree : C₂*(E+(Dst : ℝ)) < reserveMass S P*bmin)
    (htop : ((∑ r ∈ H, M r : ℕ) : ℝ) ≤ EW)
    (hmarginLower : (K : ℝ)*(C₁*(E+1)+EW)+C₂*(E*Cf+(Dst : ℝ)) < reserveMass S P/2)
    (hmarginUpper : ((K : ℝ)+1)*(C₁*(E+1))+C₂*(E*Cf+(Dst : ℝ)) < reserveMass S P/2) :
    ∃ ξ : ℕ → ℕ, ∃ m : τ → ℕ, ∃ k : NewRows S H ξ M → ℕ,
      (∀ l ∈ S, 0 < ξ l ∧
        |(ξ l : ℝ) - P / (l : ℝ)| ≤ C₁*(E*C + (Dst : ℝ)) / (l : ℝ)) ∧
      (∀ p, 0 < m p ∧ B (val p) + m p = M (val p)) ∧
      (∀ d ∈ S, B d + divisorCountOn univ (baseValue S H ξ M) d = M d) ∧
      (∀ a : Copies S ξ, k (.inl a) = K ∨ k (.inl a) = K+1) ∧
      (∀ r : Copies H M, k (.inr r) = K) ∧
      (∑ i, k i) = ∑ p, m p := by
  classical
  obtain ⟨ξ, hξ, hξMom⟩ := positive_bottom_reserves S H M B Dst P C E C₁
    hS hpos hmax hrec hE hC₁ hErr hroom
  have hU₀ : 0 ≤ reserveMass S P := sum_nonneg (fun d _ => div_nonneg hP (by positivity))
  obtain ⟨m, hm, hmSum⟩ := positive_free_demands val Dst K
    (fun p => (M (val p) : ℤ) - (B (val p) : ℤ)) b (reserveMass S P) C₂ E Cf bmin
    hval hU₀ hC₂ hE hb hrecFree hsum hErrFree hroomFree
  have hU := bottom_mass_estimate S ξ (bottomResidual H M B) P (C₁*(E+1))
    (hξMom 1 h1) (by simpa using hErr 1 h1)
  obtain ⟨hlo, hhi⟩ := strict_slot_budget K (∑ l ∈ S, ξ l) (∑ r ∈ H, M r)
    (∑ p, m p) (reserveMass S P) (C₁*(E+1)) EW (C₂*(E*Cf+(Dst : ℝ)))
    hU htop hmSum hmarginLower hmarginUpper
  obtain ⟨extra, k, _hextra, hkS, hkH, htotal⟩ :=
    choose_extra_slots (α := Copies S ξ) (β := Copies H M) K (∑ p, m p)
      (by simpa only [card_copies] using hlo.le) (by simpa only [card_copies] using hhi.le)
  refine ⟨ξ, m, k, hξ, ?_, ?_, ?_, hkH, htotal⟩
  · intro p
    have hh := (hm p).1
    exact ⟨(hm p).2, by omega⟩
  · intro d hd
    rw [base_rows_count]
    have hh := hξMom d hd
    unfold bottomResidual at hh
    omega
  · intro a
    by_cases h : a ∈ extra <;> simp [hkS a, h]

#print axioms base_rows_count
#print axioms one_class_reserve_plan


/-- The top band is copied exactly: no bottom base can be hit by a top modulus,
and the top antichain prevents hits from different top bases. -/
theorem top_base_count (S H : Finset ℕ) (ξ M : ℕ → ℕ) (Dst d : ℕ)
    (hpos : ∀ l ∈ S, 0 < l) (hmax : ∀ l ∈ S, l ≤ Dst) (htop : ∀ r ∈ H, Dst < r)
    (hanti : ∀ r ∈ H, ∀ s ∈ H, r ∣ s → s = r) (hd : d ∈ H) :
    divisorCountOn (univ : Finset (NewRows S H ξ M)) (baseValue S H ξ M) d = M d := by
  classical
  rw [base_rows_count]
  have hS : multiples S ξ d = 0 := by
    unfold multiples
    apply sum_eq_zero
    intro n hn
    obtain ⟨hnS, hdn⟩ := mem_filter.mp hn
    exact False.elim ((not_le_of_gt (htop d hd)) ((Nat.le_of_dvd (hpos n hnS) hdn).trans (hmax n hnS)))
  have hfilter : H.filter (fun r => d ∣ r) = {d} := by
    ext r
    simp only [mem_filter, mem_singleton]
    refine ⟨fun h => hanti d hd r h.1 h.2, ?_⟩
    rintro rfl
    exact ⟨hd, dvd_rfl⟩
  rw [hS, zero_add]
  simp [multiples, hfilter]

/-- A free modulus hits no fixed base, because all base values are
explicitly chosen to be disjoint from the free-label family. -/
theorem free_base_count_zero (S H : Finset ℕ) (ξ M : ℕ → ℕ) (d : ℕ)
    (hfreeS : ∀ l ∈ S, ¬ d ∣ l) (hfreeH : ∀ r ∈ H, ¬ d ∣ r) :
    divisorCountOn (univ : Finset (NewRows S H ξ M)) (baseValue S H ξ M) d = 0 := by
  classical
  rw [base_rows_count]
  have hS : multiples S ξ d = 0 := by
    unfold multiples
    exact sum_eq_zero fun n hn => False.elim (hfreeS n (mem_filter.mp hn).1 (mem_filter.mp hn).2)
  have hH : multiples H M d = 0 := by
    unfold multiples
    exact sum_eq_zero fun n hn => False.elim (hfreeH n (mem_filter.mp hn).1 (mem_filter.mp hn).2)
  rw [hS, hH]

/-- Every admissible short rough modulus belongs to a lower base family,
the copied antichain, or the free-prime family. These alternatives imply
the exact target identity needed to glue the labels back to the bulk. -/
theorem short_target_identity (S H : Finset ℕ) (ξ M B : ℕ → ℕ)
    (val : τ ↪ ℕ) (m : τ → ℕ) (Dst d : ℕ)
    (hpos : ∀ l ∈ S, 0 < l) (hmax : ∀ l ∈ S, l ≤ Dst) (htop : ∀ r ∈ H, Dst < r)
    (hanti : ∀ r ∈ H, ∀ s ∈ H, r ∣ s → s = r)
    (hfreeS : ∀ p l, l ∈ S → ¬ val p ∣ l) (hfreeH : ∀ p r, r ∈ H → ¬ val p ∣ r)
    (htopBulk : ∀ r ∈ H, B r = 0)
    (hbot : ∀ d ∈ S,
      B d + divisorCountOn univ (baseValue S H ξ M) d = M d)
    (hfree : ∀ p, B (val p) + m p = M (val p))
    (hd : d ∈ S ∨ d ∈ H ∨ ∃ p, val p = d) :
    B d + divisorCountOn univ (baseValue S H ξ M) d +
        (∑ p : τ, if val p = d then m p else 0) = M d := by
  classical
  have hz : (∀ p, val p ≠ d) → (∑ p : τ, if val p = d then m p else 0) = 0 :=
    fun h => sum_eq_zero fun p _ => ite_eq_right (h p)
  rcases hd with hd|hd|⟨p,rfl⟩
  · rw [hz (fun p hp => hfreeS p d hd (hp.symm ▸ dvd_rfl)), add_zero, hbot d hd]
  · rw [hz (fun p hp => hfreeH p d hd (hp.symm ▸ dvd_rfl)), add_zero, htopBulk d hd, zero_add]
    exact top_base_count S H ξ M Dst d hpos hmax htop hanti hd
  · rw [free_base_count_zero S H ξ M (val p) (hfreeS p) (hfreeH p), add_zero]
    have hm : (∑ q : τ, if val q = val p then m q else 0) = m p := by
      rw [sum_eq_single p]
      · simp
      · intro q _ hq
        have hne : val q ≠ val p := fun h => hq (val.injective h)
        simp [hne]
      · simp
    rw [hm]
    exact hfree p

#print axioms top_base_count
#print axioms free_base_count_zero
#print axioms short_target_identity


/-- Because 1 is a bottom base, the total reserve is at least its nominal
individual mass. No lower bound on the number of other bases is used. -/
theorem reserve_mass_ge_base (S : Finset ℕ) (P : ℝ)
    (h1 : 1 ∈ S) (hP : 0 ≤ P) : P ≤ reserveMass S P := by
  simpa [reserveMass] using
    (single_le_sum (s := S) (f := fun l : ℕ => P/(l : ℝ)) (fun l _ => div_nonneg hP (by positivity)) h1)

/-- A single absolute smallness parameter suffices for all four strict
inequalities in the finite reserve plan. In the application E=εT,
Dstar=o(T), and W≤CwE, so the choice is independent of the class. -/
theorem fixed_smallness_gives_all_room (K : ℕ) (ρ bmin C Cf C₁ C₂ Cw : ℝ)
    (hρ : 0 < ρ) (hbmin : 0 < bmin) (hC : 0 ≤ C) (hCf : 0 ≤ Cf)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCw : 0 ≤ Cw) :
    ∃ η > 0, ∀ (T E Dst U₀ EW : ℝ),
      0 < T → E ≤ η*T → Dst ≤ η*T → 1 ≤ η*T → ρ*T ≤ U₀ → EW ≤ Cw*E →
      C₁*(E*C+Dst) < ρ*T ∧
      C₂*(E+Dst) < U₀*bmin ∧
      (K : ℝ)*(C₁*(E+1)+EW)+C₂*(E*Cf+Dst) < U₀/2 ∧
      ((K : ℝ)+1)*C₁*(E+1)+C₂*(E*Cf+Dst) < U₀/2 := by
  let a₁ := C₁*(C+1)
  let a₂ := 2*C₂
  let a₃ := ((K : ℝ)+1)*(2*C₁+Cw)+C₂*(Cf+1)
  let b := min ρ (min (ρ*bmin) (ρ/2))
  have hb : 0 < b := lt_min hρ (lt_min (mul_pos hρ hbmin) (by positivity))
  have hbρ : b ≤ ρ := min_le_left _ _
  have hbb : b ≤ ρ*bmin := (min_le_right _ _).trans (min_le_left _ _)
  have hb2 : b ≤ ρ/2 := (min_le_right _ _).trans (min_le_right _ _)
  let z := a₁+a₂+a₃+1
  have ha1 : 0 ≤ a₁ := by dsimp [a₁]; positivity
  have ha2 : 0 ≤ a₂ := by dsimp [a₂]; positivity
  have ha3 : 0 ≤ a₃ := by dsimp [a₃]; positivity
  have hz : 0 < z := by dsimp [z]; linarith
  let η := b/(2*z)
  have hη : 0 < η := div_pos hb (mul_pos (by norm_num) hz)
  have hηz : η * z = b/2 := by
    dsimp [η]
    field_simp [hz.ne']
  refine ⟨η, hη, ?_⟩
  intro T E Dst U₀ EW hT hE hDst hOne hU₀ hEW
  have hlim (a : ℝ) (ha : a ≤ z) : η*T*a < b*T := calc
    _ = (η*a)*T := by ring
    _ ≤ (η*z)*T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hη.le) hT.le
    _ = (b/2)*T := by rw [hηz]
    _ < b*T := mul_lt_mul_of_pos_right (by linarith) hT
  have he1 : C₁*(E*C+Dst) ≤ η*T*a₁ := calc
    _ ≤ C₁*((η*T)*C + η*T) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hE hC) hDst) hC₁
    _ = _ := by dsimp [a₁]; ring
  have he2 : C₂*(E+Dst) ≤ η*T*a₂ := calc
    _ ≤ C₂*(η*T + η*T) := mul_le_mul_of_nonneg_left (add_le_add hE hDst) hC₂
    _ = _ := by dsimp [a₂]; ring
  have heU : C₁*(E+1) ≤ (η*T)*(2*C₁) := calc
    _ ≤ C₁*(η*T + η*T) := mul_le_mul_of_nonneg_left (add_le_add hE hOne) hC₁
    _ = _ := by ring
  have heW : EW ≤ (η*T)*Cw :=
    hEW.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hE hCw)
  have heQ : C₂*(E*Cf+Dst) ≤ (η*T)*(C₂*(Cf+1)) := calc
    _ ≤ C₂*((η*T)*Cf + η*T) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hE hCf) hDst) hC₂
    _ = _ := by ring
  have hKL : ((K : ℝ)*(C₁*(E+1)+EW)+C₂*(E*Cf+Dst)) ≤ η*T*a₃ := calc
    _ ≤ (K : ℝ)*((η*T)*(2*C₁)+(η*T)*Cw) + (η*T)*(C₂*(Cf+1)) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add heU heW) (by positivity)) heQ
    _ = (η*T)*((K : ℝ)*(2*C₁+Cw)+C₂*(Cf+1)) := by ring
    _ ≤ _ := by
      dsimp [a₃]
      gcongr
      linarith
  have hKU : ((K : ℝ)+1)*C₁*(E+1)+C₂*(E*Cf+Dst) ≤ η*T*a₃ := calc
    _ = ((K : ℝ)+1)*(C₁*(E+1))+C₂*(E*Cf+Dst) := by ring
    _ ≤ ((K : ℝ)+1)*((η*T)*(2*C₁))+(η*T)*(C₂*(Cf+1)) :=
      add_le_add (mul_le_mul_of_nonneg_left heU (by positivity)) heQ
    _ = (η*T)*(((K : ℝ)+1)*(2*C₁)+C₂*(Cf+1)) := by ring
    _ ≤ _ := by dsimp [a₃]; gcongr; linarith
  have h3 : η*T*a₃ < U₀/2 := calc
    _ < b*T := hlim _ (by dsimp [z]; linarith)
    _ ≤ (ρ/2)*T := mul_le_mul_of_nonneg_right hb2 hT.le
    _ = (ρ*T)/2 := by ring
    _ ≤ U₀/2 := by linarith
  refine ⟨?_, ?_, hKL.trans_lt h3, hKU.trans_lt h3⟩
  · exact (he1.trans_lt (hlim _ (by dsimp [z]; linarith))).trans_le
      (mul_le_mul_of_nonneg_right hbρ hT.le)
  · calc
      _ ≤ η*T*a₂ := he2
      _ < b*T := hlim _ (by dsimp [z]; linarith)
      _ ≤ (ρ*bmin)*T := mul_le_mul_of_nonneg_right hbb hT.le
      _ = (ρ*T)*bmin := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hU₀ hbmin.le

#print axioms reserve_mass_ge_base
#print axioms fixed_smallness_gives_all_room


section Threshold

variable {γ π : Type*} [Fintype γ] [DecidableEq γ] [Fintype π] [DecidableEq π]
variable {R : γ → Type*} [∀ g, Fintype (R g)]

private def fromClass (R : γ → Type*) (g : γ) : R g ↪ Sigma R :=
  ⟨Sigma.mk g, fun _ _ h => by cases h; rfl⟩

private lemma classRows_sigma (g : γ) :
    classRows (Sigma.fst : Sigma R → γ) g = (univ : Finset (R g)).map (fromClass R g) := by
  classical
  ext i
  rcases i with ⟨u,a⟩
  simp only [classRows, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    change u = g at h
    subst u
    exact mem_map.mpr ⟨a, mem_univ a, rfl⟩
  · rintro h
    obtain ⟨x, _, hx⟩ := mem_map.mp h
    exact (congrArg Sigma.fst hx).symm

/-- Passing to the one joint row type does not change each class total. -/
theorem sigma_class_sum (k : (g : γ) → R g → ℕ) (g : γ) :
    (∑ i ∈ classRows (Sigma.fst : Sigma R → γ) g, k i.1 i.2) = ∑ a : R g, k g a := by
  classical
  rw [classRows_sigma, sum_map]
  rfl

/-- Passing to the joint row type preserves exact divisibility counts in each
of its classes, including repeated values of independently indexed rows. -/
theorem sigma_class_count (v : (g : γ) → R g → ℕ) (g : γ) (d : ℕ) :
    divisorCountOn (classRows (Sigma.fst : Sigma R → γ) g) (fun i => v i.1 i.2) d =
      divisorCountOn (univ : Finset (R g)) (v g) d := by
  classical
  unfold divisorCountOn
  rw [classRows_sigma, filter_map, card_map]
  apply congrArg Finset.card
  apply Finset.ext
  intro a
  rw [Finset.mem_filter, Finset.mem_filter]
  change ((a ∈ univ ∧ d ∣ v g a) ↔ (a ∈ univ ∧ d ∣ v g a))
  rfl

/-- Interface from the actual reserve plans to exact short counts with the bulk
included, plus the deterministic long-divisor bound on newly labeled rows.
The rounded bulk's independent long bound is added elsewhere. -/
theorem label_reserve_plans
    (S H : Finset ℕ) (M B : γ → ℕ → ℕ) (ξ : γ → ℕ → ℕ)
    (free : Finset π) (val : π ↪ ℕ) (m : γ → ↥free → ℕ)
    (k : (g : γ) → NewRows S H (ξ g) (M g) → ℕ)
    (base : (Σ g : γ, NewRows S H (ξ g) (M g)) → Finset π)
    (Dst X Bmax D Mmax : ℕ) (hcut : Dst ≤ X)
    (hbd : 1 ≤ Bmax) (hmd : 1 ≤ Mmax) (hDM : D ≤ Mmax)
    (hprime : ∀ p, (val p).Prime ∧ val p ≤ X)
    (hsep : ∀ p ∈ free, ∀ s, p ≠ s → X < val p * val s)
    (hbaseNum : ∀ i, rowProduct val (base i) = baseValue S H (ξ i.1) (M i.1) i.2)
    (hdis : ∀ i, Disjoint (base i) free)
    (hB : ∀ i, (base i).card + k i.1 i.2 ≤ Bmax)
    (hD : ∀ p : ↥free, (∑ g, m g p) ≤ D)
    (hM : ∀ p, (appear base p).card ≤ Mmax)
    (hEq : ∀ g, (∑ i : NewRows S H (ξ g) (M g), k g i) = ∑ p, m g p)
    (hTot : ∀ i : Σ g : γ, NewRows S H (ξ g) (M g),
      2 * Bmax^2 * D * Mmax < thresholdClassTotal free m i.1)
    (hpos : ∀ l ∈ S, 0 < l) (hmax : ∀ l ∈ S, l ≤ Dst) (htop : ∀ r ∈ H, Dst < r)
    (hanti : ∀ r ∈ H, ∀ s ∈ H, r ∣ s → s = r)
    (hTopMax : ∀ r ∈ H, r ≤ X)
    (hfreeS : ∀ (p : ↥free) l, l ∈ S → ¬ val p.val ∣ l)
    (hfreeH : ∀ (p : ↥free) r, r ∈ H → ¬ val p.val ∣ r)
    (htopBulk : ∀ g r, r ∈ H → B g r = 0)
    (hbot : ∀ g d, d ∈ S → B g d + divisorCountOn univ (baseValue S H (ξ g) (M g)) d = M g d)
    (hFree : ∀ g (p : ↥free), B g (val p.val) + m g p = M g (val p.val)) :
    ∃ A : (Σ g : γ, NewRows S H (ξ g) (M g)) → Finset π,
      (∀ i, A i \ free = base i ∧ (A i ∩ free).card = k i.1 i.2) ∧
      (∀ g d, 0 < d → d ≤ X → (d ∈ S ∨ d ∈ H ∨ ∃ p : ↥free, val p.val = d) →
        B g d + divisorCountOn (classRows Sigma.fst g) (fun i => rowProduct val (A i)) d = M g d) ∧
      (∀ d, X < d → divisorCountOn univ (fun i => rowProduct val (A i)) d ≤ 1) := by
  classical
  let cls : (Σ g : γ, NewRows S H (ξ g) (M g)) → γ := Sigma.fst
  have hprod (i : Σ g : γ, NewRows S H (ξ g) (M g)) : rowProduct val (base i) ≤ X := by
    rw [hbaseNum]
    rcases i with ⟨g, a|b⟩
    · exact (hmax a.1.val a.1.property).trans hcut
    · exact hTopMax b.1.val b.1.property
  have hEq' (g : γ) :
      (∑ i ∈ classRows cls g, k i.1 i.2) = thresholdClassTotal free m g := by
    exact (sigma_class_sum k g).trans (hEq g)
  obtain ⟨A, hA, _, hcounts, hlong⟩ := labeled_rough_rows_counts cls base free val
    (fun i => k i.1 i.2) m X Bmax D Mmax hbd hmd hDM hprime hsep hprod hdis hB hD hM hEq' hTot
  refine ⟨A, hA, ?_, hlong⟩
  intro g d hd hdX hdC
  have he : (fun i => rowProduct val (base i)) =
      (fun i : Σ g : γ, NewRows S H (ξ g) (M g) => baseValue S H (ξ i.1) (M i.1) i.2) := funext hbaseNum
  rw [hcounts g d hd hdX, he]
  change B g d + (divisorCountOn (classRows Sigma.fst g)
      (fun i : Σ g : γ, NewRows S H (ξ g) (M g) => baseValue S H (ξ i.1) (M i.1) i.2) d +
      prescribedFreeCount val free m g d) = M g d
  rw [sigma_class_count (fun g => baseValue S H (ξ g) (M g)) g d, ← Nat.add_assoc]
  exact short_target_identity S H (ξ g) (M g) (B g)
    (⟨fun p : ↥free => val p.val, fun _ _ h => Subtype.ext (val.injective h)⟩) (m g) Dst d hpos hmax htop hanti
    hfreeS hfreeH (htopBulk g) (hbot g) (hFree g) hdC

#print axioms sigma_class_sum
#print axioms sigma_class_count
#print axioms label_reserve_plans
end Threshold

end GreavesReserves

#print axioms GreavesReserves.card_multiples_le

#print axioms GreavesReserves.inverse_error_sum

#print axioms GreavesReserves.coeff_cast

#print axioms GreavesReserves.label_card_le

#print axioms GreavesReserves.copy_indicator_sum

#print axioms GreavesReserves.classRows_sigma
