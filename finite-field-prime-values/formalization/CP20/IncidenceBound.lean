import CP20.BoundedForms

/-!
# Counting regular points of the incidence Q(Y)=M^e V

The codomain can be the full polynomial ring K[T]. The degree entering
the exponent is the maximum of deg_X(Q)-1 and e, independent of all
T-degrees. The only differential condition is injectivity at the points
being counted.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Separation
variable {K ι α R : Type} [Field K] [Fintype ι] [Fintype α]
variable [CommRing R] [Nontrivial R] [Algebra K R]

def tangent (Q : R[X]) (e : ℕ) (Y M V : R) (y m v : R) : R :=
  (derivative Q).eval Y * y - e * M^(e-1) * V * m - M^e * v

def divided (Q : R[X]) (e : ℕ) (Y Z M N V : R)
    (L H G : (ι → K) →ₗ[K] R) : (ι → K) →ₗ[K] R :=
  (LinearMap.mulLeft K (slope Q Y Z)).comp L -
    (LinearMap.mulLeft K (slope (X^e) M N * V)).comp H -
    (LinearMap.mulLeft K (N^e)).comp G

omit [Fintype ι] [Nontrivial R] in
theorem divided_apply (Q : R[X]) (e : ℕ) (Y Z M N V : R)
    (L H G : (ι → K) →ₗ[K] R) (w : ι → K) :
    divided Q e Y Z M N V L H G w =
      slope Q Y Z * L w - slope (X^e) M N * V * H w - N^e * G w := rfl

omit [Fintype ι] [Nontrivial R] in
theorem divided_self (Q : R[X]) (e : ℕ) (Y M V : R)
    (L H G : (ι → K) →ₗ[K] R) (w : ι → K) :
    divided Q e Y Y M M V L H G w = tangent Q e Y M V (L w) (H w) (G w) := by
  rw [divided_apply,slope_self,slope_self,derivative_X_pow,eval_mul,eval_C,
    eval_pow,eval_X]
  rfl

omit [Fintype ι] [Nontrivial R] in
theorem divided_pair (Q : R[X]) (e : ℕ) (Y Z M N V W : R)
    (L H G : (ι → K) →ₗ[K] R) (w : ι → K)
    (hy : L w = Z-Y) (hm : H w = N-M) (hv : G w = W-V)
    (ha : Q.eval Y = M^e * V) (hb : Q.eval Z = N^e * W) :
    divided Q e Y Z M N V L H G w = 0 := by
  rw [divided_apply,hy,hm,hv,slope_mul,ha,hb,mul_right_comm (slope _ _ _) V,slope_mul,
    eval_pow,eval_X,eval_pow,eval_X]
  ring

omit [Fintype ι] [Fintype α] in
theorem divided_degree {x : α → ι → K} {Z N : α → R} (hz : Bounded x 1 Z)
    (hn : Bounded x 1 N) (Q : R[X]) (e : ℕ) (Y M V : R)
    (L H G : (ι → K) →ₗ[K] R) (w : ι → K) :
    Bounded x (max (Q.natDegree-1) e) (fun a => divided Q e Y (Z a) M (N a) V L H G w) := by
  simp_rw [divided_apply]
  have hh := hn.slope (X^e) M
  rw [natDegree_X_pow] at hh
  have he := hn.pow e
  rw [mul_one] at he
  simp_rw [mul_comm (slope Q Y _) (L w),mul_comm (_ * V) (H w),mul_comm (slope _ _ _) V,
    mul_comm (_ ^ e) (G w)]
  exact (((hz.slope Q Y).const_mul (L w)).lift (le_max_left _ _)).sub
    (((hh.const_mul V).const_mul (H w)).lift ((Nat.sub_le _ _).trans (le_max_right _ _)))
    |>.sub ((he.const_mul (G w)).lift (le_max_right _ _))

theorem incidence_bound (x : α → ι → K) (hx : Function.Injective x)
    (Y M V : α → R) (L H G : (ι → K) →ₗ[K] R)
    {Y₀ M₀ V₀ : R} (hy : ∀ a, Y a = Y₀ + L (x a))
    (hm : ∀ a, M a = M₀ + H (x a)) (hv : ∀ a, V a = V₀ + G (x a))
    (Q : R[X]) (e : ℕ) (he : ∀ a, Q.eval (Y a) = (M a)^e * V a)
    (hi : ∀ a, ∀ w : ι → K,
      tangent Q e (Y a) (M a) (V a) (L w) (H w) (G w) = 0 → w = 0) :
    Fintype.card α ≤ 2^(Fintype.card ι+2*(Fintype.card ι*max (Q.natDegree-1) e)) := by
  have hY : Bounded x 1 Y := by
    rw [show Y = (fun a => Y₀ + L (x a)) from funext hy]
    exact ((Bounded.const _).lift (Nat.zero_le _)).add (bounded_linear _)
  have hM : Bounded x 1 M := by
    rw [show M = (fun a => M₀ + H (x a)) from funext hm]
    exact ((Bounded.const _).lift (Nat.zero_le _)).add (bounded_linear _)
  let E (a b : α) := divided Q e (Y a) (Y b) (M a) (M b) (V a) L H G
  let s := fun a j b => E a b (Pi.single j 1)
  refine secant_bound x hx s (fun a j ℓ =>
    (divided_degree hY hM Q e (Y a) (M a) (V a) L H G (Pi.single j 1)).functional ℓ) ?_ ?_
  · intro a w hw
    unfold s E at hw
    rw [linear_expansion,divided_self] at hw
    exact hi a w hw
  · intro a b
    unfold s E
    rw [linear_expansion]
    exact divided_pair Q e _ _ _ _ _ _ _ _ _ (x b-x a)
      (by rw [map_sub,hy a,hy b,add_sub_add_left_eq_sub])
      (by rw [map_sub,hm a,hm b,add_sub_add_left_eq_sub])
      (by rw [map_sub,hv a,hv b,add_sub_add_left_eq_sub]) (he a) (he b)

end CP20.Separation
