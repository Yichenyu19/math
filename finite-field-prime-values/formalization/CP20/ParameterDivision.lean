import CP20.UniformSeries

/-!
# Monic division over a ring of parameter functions
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Tate
variable {K T : Type} [NormedField K] {V P : PowerSeries K} {d n : ℕ}

theorem lower_step (hv : Distinguished V d) (hp : Low P (n+1)) (hn : d ≤ n) :
    Low (P-C (coeff n P)*(X^(n-d)*V)) n := by
  intro j hj
  rw [map_sub,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega)]
  rcases eq_or_lt_of_le hj with h|h
  · rw [← h,Nat.sub_sub_self hn,hv.top,mul_one,sub_self]
  rw [hp _ h,hv.high _ (by omega),mul_zero,sub_zero]

theorem fades_power (K : Type) [NormedField K] (n : ℕ) : Fades ((X : PowerSeries K)^n) := by
  simpa only [Polynomial.coe_pow,Polynomial.coe_X] using fades_poly ((Polynomial.X : K[X])^n)

theorem fades_zero (K : Type) [NormedField K] : Fades (0 : PowerSeries K) := by
  simpa only [Polynomial.coe_zero] using fades_poly (0 : K[X])

namespace UniformRing
variable {R : UniformRing T K} {F W : T → PowerSeries K}

theorem remainder (hw : R.Series W) (hm : ∀ x, Distinguished (W x) d)
    (hf : R.Series F) (h : ∀ x, Low (F x) n) :
    ∃ L : T → PowerSeries K, R.Series L ∧ ∀ x, Low (L x) d ∧
      ∃ Q : PowerSeries K, Fades Q ∧ F x = L x + W x*Q := by
  induction n generalizing F with
  | zero =>
    refine ⟨F,hf,fun x => ⟨fun j _ => h x j (Nat.zero_le _),0,fades_zero K,?_⟩⟩
    rw [mul_zero,add_zero]
  | succ n ih =>
    by_cases hn : d ≤ n
    · let P := fun x => F x - C (coeff n (F x))*(X^(n-d)*W x)
      have hp : R.Series P := hf.sub ((C_series (hf n)).mul ((R.X_series _).mul hw))
      obtain ⟨L,hl,hr⟩ := ih hp (fun x => lower_step (hm x) (h x) hn)
      refine ⟨L,hl,?_⟩
      intro x
      obtain ⟨hd,Q,hq,he⟩ := hr x
      refine ⟨hd,Q+C (coeff n (F x))*X^(n-d),hq.add ((fades_power K _).scale _),?_⟩
      unfold P at he
      rw [show L x+W x*(Q+C (coeff n (F x))*X^(n-d)) =
        (L x+W x*Q)+C (coeff n (F x))*(X^(n-d)*W x) by ring,← he,sub_add_cancel]
    refine ⟨F,hf,fun x => ⟨fun j hj => h x j (by omega),0,fades_zero K,?_⟩⟩
    rw [mul_zero,add_zero]

end UniformRing
end CP20.Tate
