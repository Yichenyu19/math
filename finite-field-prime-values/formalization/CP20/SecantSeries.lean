import CP20.DividedMoments
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# The root equations imply a divided-difference identity

The analytic sum is used only at the actual roots. Distinct pairs
are handled by subtracting the two sums; on the diagonal all
positive exponents are divisible by the characteristic.
-/
noncomputable section
open scoped Classical
open Finset IsUltrametricDist
namespace CP20.Disc
variable {K : Type} [NormedField K] [CharP K 2]

def quotientTerm (x y : K) (k : ℕ) :=
  ∑ i ∈ range (4*k), x^i * y^(4*k-1-i)

structure RootsData (S : Finset K) (a : ℕ → K) (c : K) (d : ℕ) (η : ℝ) : Prop where
  card : S.card = 4*d
  degree : 0 < d
  even : 2 ∣ d
  unit : ‖a d‖ = 1
  integral : ∀ k, ‖a k‖ ≤ 1
  tail : ∀ k, d < k → ‖a k‖ ≤ η
  nonneg : 0 ≤ η
  small : η < 1
  nonzero : c ≠ 0
  cle : ‖c‖ ≤ 1
  bounded : ∀ z ∈ S, ‖z‖ ≤ 1
  roots : ∀ z ∈ S, HasSum (fun k => a k * z^(4*k)) (c*z)

variable {S : Finset K} {a : ℕ → K} {c : K} {d : ℕ} {η : ℝ}

theorem secant_sum (h : RootsData S a c d η) {x y : K} (hx : x ∈ S) (hy : y ∈ S) :
    HasSum (fun k => a k * quotientTerm x y k) (if x = y then 0 else c) := by
  by_cases he : x = y
  · subst y
    rw [ite_eq_left rfl]
    apply hasSum_zero.congr_fun
    intro k
    rw [quotientTerm,geom_sum₂_self,(CharP.cast_eq_zero_iff K 2 _).mpr
      (show 2 ∣ 4*k from dvd_mul_of_dvd_left (by decide) k),zero_mul,mul_zero]
  rw [ite_eq_right he]
  have hh := ((h.roots x hx).sub (h.roots y hy)).div_const (x-y)
  rw [← mul_sub,mul_div_cancel_right₀ _ (sub_ne_zero.mpr he)] at hh
  apply hh.congr_fun
  intro k
  rw [← mul_sub,eq_div_iff (sub_ne_zero.mpr he),mul_assoc,quotientTerm,geom_sum₂_mul]

theorem row_sum (h : RootsData S a c d η) {x : K} (hx : x ∈ S) :
    HasSum (fun k => a k * ∑ j ∈ range (4*k), x^(4*k-1-j) * divided S j)
      (c * weight S x) := by
  have hh := hasSum_sum (s:=S) (fun y hy => (secant_sum h hy hx).mul_right (weight S y))
  have he : (∑ y ∈ S, (if y=x then 0 else c) * weight S y) = c*weight S x := by
    have h0 : ∑ y ∈ S, c * weight S y = 0 := by
      have hd := h.degree
      have hc := h.card
      have hh0 := divided_low (S:=S) (n:=0) (by omega)
      rw [ite_eq_right (by omega)] at hh0
      simp only [divided,pow_zero,one_mul] at hh0
      rw [← Finset.mul_sum,hh0,mul_zero]
    rw [← Finset.sum_erase_add _ _ hx] at h0 ⊢
    rw [ite_eq_left rfl,zero_mul,add_zero]
    have hs : ∑ y ∈ S.erase x, (if y=x then 0 else c) * weight S y =
        ∑ y ∈ S.erase x, c * weight S y := by
      exact Finset.sum_congr rfl (fun y hy => by rw [ite_eq_right (mem_erase.mp hy).1])
    rw [hs]
    exact CharTwo.add_eq_zero.mp h0
  rw [he] at hh
  apply hh.congr_fun
  intro k
  simp only [divided,quotientTerm,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

def convolution (S : Finset K) (u k : ℕ) :=
  ∑ j ∈ range (4*k), moment S (u+(4*k-1-j)) * divided S j

theorem moment_sum (h : RootsData S a c d η) (u : ℕ) :
    HasSum (fun k => a k * convolution S u k) (c * divided S u) := by
  have hh := hasSum_sum (s:=S) (fun x hx => (row_sum h hx).mul_left (x^u))
  have he : ∑ x ∈ S, x^u * (c * weight S x) = c * divided S u := by
    rw [divided,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he] at hh
  apply hh.congr_fun
  intro k
  simp only [convolution,moment,Finset.mul_sum,Finset.sum_mul,pow_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

end CP20.Disc
