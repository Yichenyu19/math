import CP20.WildWeights

/-!
# Polynomial variation of a reciprocal coefficient

Each coefficient after an affine perturbation of a series with fixed
nonzero constant term is an actual polynomial in the perturbation.
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Wild
variable {K : Type} [Field K] {A B G : PowerSeries K} {n l : ℕ}

def liftParam (A : PowerSeries K) : PowerSeries K[X] := PowerSeries.map Polynomial.C A

def atParam (x : K) : PowerSeries K[X] →+* PowerSeries K :=
  PowerSeries.map (Polynomial.evalRingHom x)

theorem atParam_lift (x : K) (A : PowerSeries K) : atParam x (liftParam A) = A := by
  ext i
  rw [atParam,liftParam,coeff_map,coeff_map]
  exact Polynomial.eval_C

theorem atParam_coeff (x : K) (A : PowerSeries K[X]) (n : ℕ) :
    Polynomial.eval x (coeff n A) = coeff n (atParam x A) := by
  rw [atParam,coeff_map]
  rfl

theorem parameter_reciprocal (ha : constantCoeff A ≠ 0) (hb : constantCoeff B = 0)
    (G : PowerSeries K) (n l : ℕ) :
    ∃ p : K[X], ∀ x : K, p.eval x = coeff n (G*((A+C x*B)⁻¹)^l) := by
  let U : PowerSeries K[X] := liftParam A+C Polynomial.X*liftParam B
  let u : K[X]ˣ := Units.map Polynomial.C.toMonoidHom (Units.mk0 _ ha)
  have hc (F : PowerSeries K) : constantCoeff (liftParam F) = Polynomial.C (constantCoeff F) := by
    rw [← coeff_zero_eq_constantCoeff_apply,liftParam,coeff_map,coeff_zero_eq_constantCoeff_apply]
  have hu : constantCoeff U = u := by
    rw [show U = _ from rfl,map_add,map_mul,hc,hc,hb,map_zero,mul_zero,add_zero]
    rfl
  refine ⟨coeff n (liftParam G*(invOfUnit U u)^l),fun x => ?_⟩
  have hx : atParam x U = A+C x*B := by
    rw [show U = _ from rfl,map_add,map_mul,atParam_lift,atParam_lift]
    rw [atParam,map_C,Polynomial.coe_evalRingHom,Polynomial.eval_X]
  have hi : atParam x (invOfUnit U u) = (A+C x*B)⁻¹ := by
    have hv := congrArg (atParam x) (PowerSeries.mul_invOfUnit U u hu)
    rw [map_mul,hx,map_one] at hv
    have h0 : constantCoeff (A+C x*B) ≠ 0 := by
      rw [map_add,map_mul,hb,mul_zero,add_zero]
      exact ha
    calc
      _ = ((A+C x*B)⁻¹*(A+C x*B))*atParam x (invOfUnit U u) := by
        rw [PowerSeries.inv_mul_cancel _ h0,one_mul]
      _ = _ := by rw [mul_assoc,hv,mul_one]
  rw [atParam_coeff,map_mul,map_pow,atParam_lift,hi]

theorem choose_scalar [Infinite K] {p : K[X]} (hp : p ≠ 0) :
    ∃ x : K, x ≠ 0 ∧ p.eval x ≠ 0 := by
  by_contra! h
  have he : Polynomial.X*p = 0 := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_zero]
    by_cases hx : x = 0
    · rw [hx,zero_mul]
    rw [h x hx,mul_zero]
  exact hp ((mul_eq_zero.mp he).resolve_left Polynomial.X_ne_zero)

theorem nonzero_perturbation [Infinite K] (ha : constantCoeff A ≠ 0) (hb : constantCoeff B = 0)
    (hn : coeff n (G*(A⁻¹)^l) ≠ 0) :
    ∃ x : K, x ≠ 0 ∧ coeff n (G*((A+C x*B)⁻¹)^l) ≠ 0 := by
  obtain ⟨p,hp⟩ := parameter_reciprocal ha hb G n l
  have he : p ≠ 0 := by
    intro he
    have hz := hp 0
    rw [he,Polynomial.eval_zero,map_zero,zero_mul,add_zero] at hz
    exact hn hz.symm
  obtain ⟨x,hx,hx'⟩ := choose_scalar he
  rw [hp] at hx'
  exact ⟨x,hx,hx'⟩

end CP20.Wild
