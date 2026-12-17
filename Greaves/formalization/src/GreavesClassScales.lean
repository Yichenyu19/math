import GreavesClassSupport
import GreavesMertensProduct

/-! Remove the quantitative short-test tolerance and square-mean hypotheses
from the actual class estimates, uniformly in every class label. -/
noncomputable section
namespace GreavesFinite
open Finset Filter Asymptotics
open scoped BigOperators

theorem rough_card_bound {X t : ℝ} (hX : 1 < X) (ht : 0 < t) {d : ℕ}
    (hd : Squarefree d) (hfit : (d : ℝ) ≤ X) (hr : IntervalRoughPrimes ⌊X^t⌋₊ d) :
    (d.primeFactors.card : ℝ) ≤ 1/t := by
  have hx0 := zero_lt_one.trans hX
  have hprod : ∏ p ∈ d.primeFactors, (p : ℝ) = (d : ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hd]
  have hp : X^(t*(d.primeFactors.card : ℝ)) ≤ X^(1:ℝ) := calc
    _ = ∏ _ ∈ d.primeFactors, X^t := by
      rw [prod_const,← Real.rpow_natCast,← Real.rpow_mul hx0.le]
    _ ≤ ∏ p ∈ d.primeFactors, (p : ℝ) := prod_le_prod₀ (fun _ _ => by positivity) (fun p hp =>
      (Nat.lt_of_floor_lt (hr p ((native_prime_iff p).mp (Nat.mem_primeFactors.mp hp).1)
        (Nat.mem_primeFactors.mp hp).2.1)).le)
    _ ≤ _ := by rwa [hprod,Real.rpow_one]
  apply (le_div_iff₀ ht).mpr
  simpa [mul_comm] using (Real.rpow_le_rpow_left_iff hX).mp hp

theorem stepScale_lower {X u d : ℕ} {a ε : ℝ} (hX : 0 < X) (hu : 0 < u) (hd : 0 < d)
    (huA : (u : ℝ) ≤ (X : ℝ)^a) (hdA : (d : ℝ) ≤ (X : ℝ)^(1-ε)) :
    (X : ℝ)^(ε-a) ≤ stepScale X u d := by
  have hx0 : 0 < (X : ℝ) := by exact_mod_cast hX
  have he : (↑(u*d) : ℝ) ≤ (X : ℝ)^(1-ε+a) := calc
    _ ≤ (X : ℝ)^a*(X : ℝ)^(1-ε) := by
      push_cast
      exact mul_le_mul huA hdA (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
  unfold stepScale
  calc
    _ = (X : ℝ)/(X : ℝ)^(1-ε+a) := by
      rw [show ε-a = 1-(1-ε+a) by ring,Real.rpow_sub hx0,Real.rpow_one]
    _ ≤ _ := div_le_div_of_nonneg_left hx0.le (by positivity) he

private theorem eventually_log_le_power (α c : ℝ) (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, Real.log X ≤ c * X^α := by
  filter_upwards [(isLittleO_log_rpow_atTop hα).bound hc,eventually_gt_atTop (1:ℝ)] with X h hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx.le),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx.le) _)] using h

def lowerMertensFactor : ℝ :=
  Real.exp (-(GreavesMertens.reciprocalConstant+2*((2*Real.log 4)/Real.log 2)))

theorem eventual_squareMean_and_tolerance (t ζ ε : ℝ) (ht : 0 < t) (hζ : 0 < ζ)
    (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      (∀ d : ℕ, Squarefree d → (d : ℝ) ≤ X → IntervalRoughPrimes ⌊X^t⌋₊ d →
        ((d.primeFactors.card : ℝ)+1)/((⌊X^t⌋₊ : ℕ) : ℝ) ≤ ε*GreavesMertens.smallPrimeProduct (X^t)) ∧
      (∀ H : ℝ, X^ζ ≤ H → H ^ (3/4 : ℝ) ≤ ε*(H*GreavesMertens.smallPrimeProduct (X^t))) := by
  let A := lowerMertensFactor
  let D := 2*(1/t+1)
  have hA : 0 < A := Real.exp_pos _
  have hD : 0 < D := by dsimp [D]; positivity
  have hc1 : 0 < ε*A/(t*D) := by positivity
  have hc2 : 0 < ε*A/t := by positivity
  have hXt := (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop (2:ℝ))
  filter_upwards [eventually_gt_atTop (1:ℝ),hXt,
    eventually_log_le_power t _ ht hc1,eventually_log_le_power (ζ/4) _ (by positivity) hc2]
    with X hX hXt hlog1 hlog2
  change (2:ℝ) ≤ X^t at hXt
  let V := GreavesMertens.smallPrimeProduct (X^t)
  have hx0 := zero_lt_one.trans hX
  have hXL := Real.log_pos hX
  have hV : A/(t*Real.log X) ≤ V := (GreavesMertens.smallPrimeProduct_power hX hXt).1
  have hV' : ε*A/(t*Real.log X) ≤ ε*V := by
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hV hε.le
  constructor
  · intro d hsf hd hrd
    have hc := rough_card_bound hX ht hsf hd hrd
    have hp : X^t/2 ≤ ((⌊X^t⌋₊ : ℕ) : ℝ) := by
      have h := Nat.lt_floor_add_one (X^t)
      linarith only [h,hXt]
    have h10 : 0 < X^t/2 := by positivity
    have hh : D/(X^t) ≤ ε*A/(t*Real.log X) := by
      apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hx0 _) (mul_pos ht hXL)).mpr
      have hm := (le_div_iff₀ (mul_pos ht hD)).mp (by
        simpa [div_mul_eq_mul_div] using hlog1)
      nlinarith only [hm]
    calc
      _ ≤ ((1/t)+1)/(X^t/2) := div_le_div_of_nonneg_left (by positivity) h10 hp |>.trans'
        (div_le_div_of_nonneg_right (by linarith only [hc]) (h10.le.trans hp))
      _ = D/(X^t) := by dsimp [D]; ring
      _ ≤ _ := hh.trans hV'
  · intro H hH
    have hh : 0 < H := (Real.rpow_pos_of_pos hx0 _).trans_le hH
    have hH' : X^(ζ/4) ≤ H^(1/4 : ℝ) := by
      rw [show ζ/4 = ζ*(1/4) by ring, Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hH (by norm_num)
    have hlog : Real.log X ≤ (ε*A/t)*H^(1/4 : ℝ) :=
      hlog2.trans (mul_le_mul_of_nonneg_left hH' hc2.le)
    have hRec : 1/(H^(1/4 : ℝ)) ≤ ε*A/(t*Real.log X) := by
      apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hh _) (mul_pos ht hXL)).mpr
      have heq : (ε*A/t)*H^(1/4 : ℝ) * t = ε*A*H^(1/4 : ℝ) := by field_simp
      have hl := mul_le_mul_of_nonneg_right hlog ht.le
      rw [heq,mul_comm (Real.log X)] at hl
      simpa using hl
    calc
      _ = H*(1/(H^(1/4 : ℝ))) := by
        rw [show (3/4 : ℝ) = 1-(1/4) by norm_num,Real.rpow_sub hh,Real.rpow_one,mul_one_div]
      _ ≤ _ := by
        have hc := mul_le_mul_of_nonneg_left (hRec.trans hV') hh.le
        nlinarith

end GreavesFinite
#print axioms GreavesFinite.rough_card_bound
#print axioms GreavesFinite.stepScale_lower
#print axioms GreavesFinite.eventual_squareMean_and_tolerance

#print axioms GreavesFinite.eventually_log_le_power
