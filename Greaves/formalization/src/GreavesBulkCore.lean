import GreavesRounding
import GreavesReserves
import GreavesRoughGeometry
import Mathlib.Tactic

/-! R37's actual retained and rounded bulk, and error transfer to reserves. -/

noncomputable section
namespace GreavesBulk

open Finset
open scoped BigOperators
open GreavesRounding GreavesReserves

def moment (C : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ C.filter (fun n => d ∣ n), w n

def Good (H : Finset ℕ) (n : ℕ) : Prop := ∀ h ∈ H, ¬ h ∣ n

instance (H : Finset ℕ) (n : ℕ) : Decidable (Good H n) := by
  unfold Good
  infer_instance

def keep (C H : Finset ℕ) : Finset ℕ := C.filter (Good H)

def drop (C H : Finset ℕ) : Finset ℕ := C.filter (fun n => ¬ Good H n)

def bulkMoment (C H : Finset ℕ) (π reserve : ℕ → ℝ) (d : ℕ) : ℝ :=
  moment (keep C H) (fun n => π n - reserve n) d

private lemma moment_add (C : Finset ℕ) (u v : ℕ → ℝ) (d : ℕ) :
    moment C (fun n => u n + v n) d = moment C u d + moment C v d := by
  simp only [moment, sum_add_distrib]

private lemma moment_sub (C : Finset ℕ) (u v : ℕ → ℝ) (d : ℕ) :
    moment C (fun n => u n - v n) d = moment C u d - moment C v d := by
  simp only [moment, sum_sub_distrib]

lemma keep_drop_moment (C H : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) :
    moment (keep C H) w d + moment (drop C H) w d = moment C w d := by
  classical
  have hk : ((keep C H).filter fun n => d ∣ n) = (C.filter fun n => d ∣ n).filter (Good H) := by
    ext n; simp [keep, and_right_comm, and_left_comm, and_assoc]
  have hd : ((drop C H).filter fun n => d ∣ n) =
      (C.filter fun n => d ∣ n).filter (fun n => ¬ Good H n) := by
    ext n; simp [drop, and_right_comm, and_left_comm, and_assoc]
  simp only [moment, hk, hd]
  exact sum_filter_add_sum_filter_not _ _ _

/-- Removing all top hits and subtracting the retained reserve gives the
exact numerical ledger, at every d (not just squarefree d). -/
theorem bulk_moment_ledger (C H : Finset ℕ) (π reserve : ℕ → ℝ) (d : ℕ)
    (hreserve : ∀ n ∈ C, ¬ Good H n → reserve n = 0) :
    bulkMoment C H π reserve d =
      moment C π d - moment (drop C H) π d - moment C reserve d := by
  have hh : moment (drop C H) reserve d = 0 := by
    unfold moment
    apply sum_eq_zero
    intro n hn
    have h₁ := (mem_filter.mp hn).1
    exact hreserve n (mem_filter.mp h₁).1 (mem_filter.mp h₁).2
  have hr := keep_drop_moment C H reserve d
  have hp := keep_drop_moment C H π d
  unfold bulkMoment
  rw [moment_sub, hh, add_zero] at *
  linarith

/-- Nonnegative discarded mass is bounded by the sum of moments at the
actual lcm moduli. A column meeting several top moduli is only discarded once. -/
theorem top_loss_lcm (C H : Finset ℕ) (π : ℕ → ℝ) (d : ℕ) (hπ : ∀ n ∈ C, 0 ≤ π n) :
    0 ≤ moment (drop C H) π d ∧
      moment (drop C H) π d ≤ ∑ r ∈ H, moment C π (Nat.lcm d r) := by
  classical
  constructor
  · unfold moment
    exact sum_nonneg (fun n hn => hπ n (mem_filter.mp (mem_filter.mp hn).1).1)
  · unfold moment drop
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro n hn
    by_cases hd : d ∣ n
    · by_cases hh : Good H n
      · simp [hh]
        exact sum_nonneg fun _ _ => by split <;> simp [hπ n hn]
      · have he : ∃ r ∈ H, r ∣ n := by simpa [Good] using hh
        obtain ⟨r, hr, hn'⟩ := he
        have hlcm : Nat.lcm d r ∣ n := Nat.lcm_dvd hd hn'
        simp only [hd, hh, not_false_eq_true, ite_true]
        simpa [hlcm] using
          (single_le_sum (f := fun j : ℕ => if Nat.lcm d j ∣ n then π n else 0)
            (fun j _ => by by_cases h : Nat.lcm d j ∣ n <;> simp [h, hπ n hn]) hr)
    · simp [hd]
      exact sum_nonneg fun _ _ => by split <;> simp [hπ n hn]

/-- Exact joint finite rounding of retained columns only. -/
def countIn {γ : Type*} {G : Finset ℕ} (u : γ → ↥G → ℕ) (g : γ) (d : ℕ) : ℕ :=
  ∑ n : ↥G, if d ∣ n.val then u g n else 0

private lemma moment_subtype (G : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) :
    (∑ n : ↥G, if d ∣ n.val then w n.val else 0) = moment G w d := by
  classical
  rw [moment, sum_filter]
  exact Finset.sum_coe_sort G (fun n => if d ∣ n then w n else 0)

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- Construct the integer coefficients of the one-shot bulk rounding.
No original top-hit column is included in the type being rounded. -/
theorem rounded_retained_bulk (C H : Finset ℕ) (π reserve : ℕ → ℝ)
    (T : γ → ℝ) (X L Cπ : ℕ) (hT : ∀ g, 0 ≤ T g)
    (hTsum : (∑ g, T g) ≤ 2*(X : ℝ))
    (hpos : ∀ n ∈ C, 0 < n) (hdiv : ∀ n ∈ C, n.divisors.card ≤ L)
    (hreserveNonneg : ∀ n ∈ C, 0 ≤ reserve n)
    (hreserveLe : ∀ n ∈ keep C H, reserve n ≤ π n)
    (hπlong : ∀ d, X < d → moment C π d ≤ (Cπ : ℝ)/(d : ℝ))
    (hπnonneg : ∀ n ∈ C, 0 ≤ π n) :
    ∃ u : γ → ↥(keep C H) → ℕ,
      (∀ r ∈ H, ∀ g, countIn u g r = 0) ∧
      (∀ g d, 0 < d → d ≤ X →
        |(countIn u g d : ℝ) - T g * bulkMoment C H π reserve d| ≤ (L : ℝ)) ∧
      (∀ d, X < d → (∑ g, countIn u g d) ≤ 2*Cπ + L) := by
  classical
  let G := keep C H
  let vals : γ × ↥G → ℕ := fun gn => gn.2.val
  let w : γ × ↥G → ℝ := fun gn => T gn.1 * (π gn.2.val - reserve gn.2.val)
  have hsub (n : ↥G) : n.val ∈ C := (mem_filter.mp n.property).1
  have hgood (n : ↥G) : Good H n.val := (mem_filter.mp n.property).2
  obtain ⟨u, hshort, hlong⟩ := joint_divisor_rounding (Prod.fst : γ × ↥G → γ) vals X L
    (fun gn => hpos _ (hsub gn.2)) (fun gn => hdiv _ (hsub gn.2)) w (fun gn =>
      mul_nonneg (hT gn.1) (sub_nonneg.mpr (hreserveLe gn.2.val gn.2.property)))
  let v (g : γ) (n : ↥G) := u (g,n)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro r hr g
    unfold countIn
    exact sum_eq_zero fun n _ => ite_eq_right (hgood n r hr)
  · intro g d hd hdX
    have hU :
        (∑ c : γ × ↥G, if c.1 = g ∧ d ∣ vals c then (u c : ℝ) else 0) =
          (countIn v g d : ℝ) := by
      rw [Fintype.sum_prod_type]
      have he :
          (fun g' : γ => ∑ n : ↥G, if g' = g ∧ d ∣ vals (g',n) then (u (g',n) : ℝ) else 0) =
          (fun g' : γ => if g' = g then (countIn v g d : ℝ) else 0) := by
        funext g'
        by_cases h : g' = g
        · subst g'
          unfold countIn
          push_cast
          simp [vals, v]
        · simp [h]
      rw [he]
      simp
    have hW :
        (∑ c : γ × ↥G, if c.1 = g ∧ d ∣ vals c then w c else 0) =
          T g * bulkMoment C H π reserve d := by
      rw [Fintype.sum_prod_type]
      have he :
          (fun g' : γ => ∑ n : ↥G, if g' = g ∧ d ∣ vals (g',n) then w (g',n) else 0) =
          (fun g' : γ => if g' = g then
            T g * (∑ n : ↥G, if d ∣ n.val then π n.val-reserve n.val else 0) else 0) := by
        funext g'
        by_cases h : g' = g
        · subst g'
          simp only [ite_true, true_and, vals, w, mul_sum]
          apply sum_congr rfl
          intro n _
          by_cases hd' : d ∣ n.val <;> simp [hd']
        · simp [h]
      rw [he]
      have hsum : (∑ g' : γ, if g' = g then T g *
          (∑ n : ↥G, if d ∣ n.val then π n.val-reserve n.val else 0) else 0) =
          T g * (∑ n : ↥G, if d ∣ n.val then π n.val-reserve n.val else 0) := by simp
      rw [hsum]
      exact congrArg (fun a : ℝ => T g * a) (moment_subtype G (fun n => π n - reserve n) d)
    simpa only [hU, hW] using hshort g d hd hdX
  · intro d hd
    have hU :
        (∑ c : γ × ↥G, if d ∣ vals c then (u c : ℝ) else 0) =
          ((∑ g, countIn v g d : ℕ) : ℝ) := by
      rw [Fintype.sum_prod_type]
      simp [countIn, vals, v, Nat.cast_sum]
    have hW :
        (∑ c : γ × ↥G, if d ∣ vals c then w c else 0) =
          (∑ g, T g) * bulkMoment C H π reserve d := by
      rw [Fintype.sum_prod_type, sum_mul]
      apply sum_congr rfl
      intro g _
      rw [bulkMoment, ← moment_subtype, mul_sum]
      apply sum_congr rfl
      intro n _
      by_cases he : d ∣ n.val <;> simp [he, vals, w]
    have hbulk : bulkMoment C H π reserve d ≤ (Cπ : ℝ)/(d : ℝ) := by
      unfold bulkMoment
      rw [moment_sub]
      have hn : 0 ≤ moment G reserve d := by
        unfold moment
        apply sum_nonneg
        intro n hn
        exact hreserveNonneg n (mem_filter.mp (mem_filter.mp hn).1).1
      have hx : moment G π d ≤ moment C π d := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
        · intro n hn _
          exact hπnonneg n (mem_filter.mp hn).1
      linarith [hπlong d hd]
    have hM : (∑ g, T g) * bulkMoment C H π reserve d ≤ 2*(Cπ : ℝ) := calc
      _ ≤ (∑ g, T g) * ((Cπ : ℝ)/(d : ℝ)) :=
        mul_le_mul_of_nonneg_left hbulk (sum_nonneg fun g _ => hT g)
      _ ≤ (2*(X : ℝ)) * ((Cπ : ℝ)/(d : ℝ)) :=
        mul_le_mul_of_nonneg_right hTsum (by positivity)
      _ ≤ _ := by
        have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
        have hXd : (X : ℝ) ≤ d := by exact_mod_cast hd.le
        rw [← mul_div_assoc]
        exact (div_le_iff₀ hd').mpr (by
          nlinarith [mul_le_mul_of_nonneg_right hXd (show (0 : ℝ) ≤ Cπ by positivity)])
    have herr : |((∑ g, countIn v g d : ℕ) : ℝ) - (∑ g, T g) * bulkMoment C H π reserve d| ≤ (L : ℝ) := by
      simpa only [hU,hW] using hlong d hd
    exact_mod_cast (show ((∑ g, countIn v g d : ℕ) : ℝ) ≤ 2*(Cπ : ℝ)+(L : ℝ) by
      linarith [(abs_le.mp herr).2])

#print axioms bulk_moment_ledger
#print axioms top_loss_lcm
#print axioms rounded_retained_bulk

/-- Turn the reciprocal band estimate into a bound for the actual discarded
mass, via the uniform high-modulus bound for the original law. -/
theorem top_loss_from_reciprocals (C H : Finset ℕ) (π : ℕ → ℝ) (d : ℕ)
    (ε Cπ Ct : ℝ) (hπ : ∀ n ∈ C, 0 ≤ π n) (hCπ : 0 ≤ Cπ)
    (hhigh : ∀ r ∈ H, moment C π (Nat.lcm d r) ≤ Cπ/(Nat.lcm d r : ℝ))
    (hband : (∑ r ∈ H, (1 : ℝ)/(Nat.lcm d r : ℝ)) ≤ Ct*ε/(d : ℝ)) :
    0 ≤ moment (drop C H) π d ∧ moment (drop C H) π d ≤ (Cπ*Ct)*ε/(d : ℝ) := by
  classical
  obtain ⟨h₀,h₁⟩ := top_loss_lcm C H π d hπ
  refine ⟨h₀, ?_⟩
  calc
    _ ≤ ∑ r ∈ H, moment C π (Nat.lcm d r) := h₁
    _ ≤ ∑ r ∈ H, Cπ/(Nat.lcm d r : ℝ) := sum_le_sum (fun r hr => hhigh r hr)
    _ = Cπ * (∑ r ∈ H, (1 : ℝ)/(Nat.lcm d r : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      simp [div_eq_mul_inv]
    _ ≤ Cπ*(Ct*ε/(d : ℝ)) := mul_le_mul_of_nonneg_left hband hCπ
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- Elementary transfer with explicit signed subtraction. Neither the
target residual error nor the sign of that residual is assumed. -/
theorem residual_error_of_ledger (d : ℕ)
    (T ε M B pi0 R F W Cm Cp Cf Cw L : ℝ)
    (hd : 0 < d) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hM : |M-T/(d : ℝ)| ≤ Cm*(ε*T)/(d : ℝ))
    (hπ : |pi0-1/(d : ℝ)| ≤ Cp*ε/(d : ℝ))
    (hF₀ : 0 ≤ F) (hF : F ≤ Cf*ε/(d : ℝ))
    (hW₀ : 0 ≤ W) (hW : W ≤ Cw*(ε*T)/(d : ℝ))
    (hB : |B-T*(pi0-F-R)| ≤ L) :
    |(M-B-W)-T*R| ≤ max L (Cm+Cp+Cf+Cw) * ((ε*T)/(d : ℝ)+1) := by
  let x : ℝ := (ε*T)/(d : ℝ)
  let C := max L (Cm+Cp+Cf+Cw)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hScale : ∀ c : ℝ, T*(c*ε/(d : ℝ)) = c*x := by
    intro c
    simp only [x, div_eq_mul_inv]
    ring
  have hπ' : |T*(pi0-1/(d : ℝ))| ≤ Cp*x := by
    rw [abs_mul, abs_of_nonneg hT, ← hScale Cp]
    exact mul_le_mul_of_nonneg_left hπ hT
  have hF' : T*F ≤ Cf*x := by rw [← hScale Cf]; exact mul_le_mul_of_nonneg_left hF hT
  have hF₀' := mul_nonneg hT hF₀
  have hledger : (M-B-W)-T*R =
      (M-T/(d : ℝ)) - (B-T*(pi0-F-R)) - T*(pi0-1/(d : ℝ)) + T*F - W := by
    simp only [div_eq_mul_inv, one_mul]
    ring
  rw [hledger]
  have hm' : |M-T/(d : ℝ)| ≤ Cm*x := by simpa only [x, mul_div_assoc] using hM
  have ha := abs_le.mp hm'
  have hb := abs_le.mp hB
  have hp := abs_le.mp hπ'
  have hs : (Cm+Cp+Cf+Cw)*x+L ≤ C*(x+1) := calc
    _ ≤ C*x+C := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hx) (le_max_left _ _)
    _ = _ := by ring
  change |(M-T/(d : ℝ)) - (B-T*(pi0-F-R)) - T*(pi0-1/(d : ℝ)) + T*F - W| ≤ C*(x+1)
  have hW' : W ≤ Cw*x := by simpa only [x, mul_div_assoc] using hW
  apply abs_le.mpr
  constructor <;> nlinarith only [ha.1, ha.2, hb.1, hb.2, hp.1, hp.2, hF₀', hF', hW₀, hW', hs]

/-- The original short and wall estimates, the actual discarded mass, and
the joint rounding error entail exactly the bottom estimate used in R05. -/
theorem bottom_error_from_bulk (C H S : Finset ℕ) (π reserve : ℕ → ℝ)
    (T ε Cm Cp Cf Cw L ρ : ℝ) (M B : ℕ → ℕ) (d : ℕ) (hd : 0 < d)
    (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hkeep : ∀ n ∈ C, ¬ Good H n → reserve n = 0)
    (hM : |(M d : ℝ)-T/(d : ℝ)| ≤ Cm*(ε*T)/(d : ℝ))
    (hπ : |moment C π d-1/(d : ℝ)| ≤ Cp*ε/(d : ℝ))
    (hF₀ : 0 ≤ moment (drop C H) π d) (hF : moment (drop C H) π d ≤ Cf*ε/(d : ℝ))
    (hW : ((multiples H M d : ℕ) : ℝ) ≤ Cw*(ε*T)/(d : ℝ))
    (hB : |(B d : ℝ)-T*bulkMoment C H π reserve d| ≤ L)
    (hres : moment C reserve d = ρ * multiples S (fun l => (1 : ℝ)/(l : ℝ)) d) :
    |(bottomResidual H M B d : ℝ)-multiples S (fun l => ρ*T/(l : ℝ)) d| ≤
      max L (Cm+Cp+Cf+Cw) * ((ε*T)/(d : ℝ)+1) := by
  have hR : T*moment C reserve d = multiples S (fun l => ρ*T/(l : ℝ)) d := by
    rw [hres]
    unfold multiples
    rw [← mul_assoc, mul_sum]
    apply sum_congr rfl
    intro l _
    simp only [div_eq_mul_inv, one_mul]
    ring
  have hB' := hB
  rw [bulk_moment_ledger C H π reserve d hkeep] at hB'
  have h := residual_error_of_ledger d T ε (M d) (B d) (moment C π d)
    (moment C reserve d) (moment (drop C H) π d) (multiples H M d : ℕ)
    Cm Cp Cf Cw L hd hT hε hM hπ hF₀ hF (by positivity) hW hB'
  rw [hR] at h
  simpa [bottomResidual] using h

/-- Free labels are disjoint from the fixed bases. Their actual integer
shortfall therefore needs no wall subtraction. -/
theorem free_error_from_bulk (C H S : Finset ℕ) (π reserve : ℕ → ℝ)
    (T ε Cm Cp Cf L ρ b : ℝ) (M B : ℕ → ℕ) (p : ℕ) (hp : 0 < p)
    (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hkeep : ∀ n ∈ C, ¬ Good H n → reserve n = 0)
    (hM : |(M p : ℝ)-T/(p : ℝ)| ≤ Cm*(ε*T)/(p : ℝ))
    (hπ : |moment C π p-1/(p : ℝ)| ≤ Cp*ε/(p : ℝ))
    (hF₀ : 0 ≤ moment (drop C H) π p) (hF : moment (drop C H) π p ≤ Cf*ε/(p : ℝ))
    (hB : |(B p : ℝ)-T*bulkMoment C H π reserve p| ≤ L)
    (hres : moment C reserve p = reserveMass S ρ*b) :
    |(((M p : ℤ)-(B p : ℤ) : ℤ) : ℝ)-reserveMass S (ρ*T)*b| ≤
      max L (Cm+Cp+Cf) * ((ε*T)/(p : ℝ)+1) := by
  have hR : T*moment C reserve p = reserveMass S (ρ*T)*b := by
    rw [hres, ← mul_assoc]
    unfold reserveMass
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    simp only [div_eq_mul_inv]
    ring
  have hB' := hB
  rw [bulk_moment_ledger C H π reserve p hkeep] at hB'
  have h := residual_error_of_ledger p T ε (M p) (B p) (moment C π p)
    (moment C reserve p) (moment (drop C H) π p) 0
    Cm Cp Cf 0 L hp hT hε hM hπ hF₀ hF (by norm_num) (by simp) hB'
  rw [hR] at h
  simpa using h

#print axioms top_loss_from_reciprocals
#print axioms residual_error_of_ledger
#print axioms bottom_error_from_bulk
#print axioms free_error_from_bulk

end GreavesBulk

#print axioms GreavesBulk.moment_add

#print axioms GreavesBulk.moment_sub

#print axioms GreavesBulk.moment_subtype
