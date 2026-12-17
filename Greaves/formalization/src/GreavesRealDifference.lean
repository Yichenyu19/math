import GreavesRealTail
import Mathlib.Analysis.Calculus.MeanValue

/-! Real-variable difference estimates used by the R36 packet majorant.
The cutoff shape is not used here: any real function with three
successive globally bounded derivatives can be used. -/

namespace GreavesRealTail

variable {α : Type*}

def stepDiff (x : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t - f (t+x)

theorem hasDerivAt_stepDiff (x : ℝ) (f f' : ℝ → ℝ)
    (h : ∀ t, HasDerivAt f (f' t) t) (t : ℝ) :
    HasDerivAt (stepDiff x f) (stepDiff x f' t) t := by
  have hs : HasDerivAt (fun u : ℝ => u+x) 1 t :=
    (hasDerivAt_id t).add_const x
  have h₁ : HasDerivAt (fun u : ℝ => f (u+x)) (f' (t+x)) t := by
    convert (h (t+x)).comp t hs using 1 <;> simp [Function.comp_def]
  have h₂ := (h t).sub h₁
  convert h₂ using 1
  · funext u
    rfl
  · rfl

theorem stepDiff_derivative_bound (x : ℝ) (hx : 0 ≤ x)
    (f f' : ℝ → ℝ) (M : ℝ)
    (h : ∀ t, HasDerivAt f (f' t) t)
    (hM : ∀ t, |f' t| ≤ M) (t : ℝ) :
    |stepDiff x f t| ≤ M*x := by
  have hcv : Convex ℝ (Set.univ : Set ℝ) := convex_univ
  have ho := hcv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (C := M) (x := t) (y := t+x)
    (fun u _ => (h u).hasDerivWithinAt) (fun u _ => by simpa using hM u)
    (by simp) (by simp)
  have hdist : t+x-t=x := by ring
  calc
    |stepDiff x f t| = |f (t+x)-f t| := abs_sub_comm _ _
    _ ≤ M*x := by simpa [Real.norm_eq_abs, hdist, abs_of_nonneg hx] using ho

theorem stepDiff_second_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (f f' f'' : ℝ → ℝ) (M : ℝ)
    (h : ∀ t, HasDerivAt f (f' t) t)
    (h' : ∀ t, HasDerivAt f' (f'' t) t)
    (hM : ∀ t, |f'' t| ≤ M) (t : ℝ) :
    |stepDiff y (stepDiff x f) t| ≤ M*x*y :=
  stepDiff_derivative_bound y hy _ _ (M*x) (hasDerivAt_stepDiff x f f' h)
    (stepDiff_derivative_bound x hx f' f'' M h' hM) t

theorem stepDiff_third_bound (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (f f' f'' f''' : ℝ → ℝ) (M : ℝ)
    (h : ∀ t, HasDerivAt f (f' t) t)
    (h' : ∀ t, HasDerivAt f' (f'' t) t)
    (h'' : ∀ t, HasDerivAt f'' (f''' t) t)
    (hM : ∀ t, |f''' t| ≤ M) (t : ℝ) :
    |stepDiff z (stepDiff y (stepDiff x f)) t| ≤ M*x*y*z :=
  stepDiff_derivative_bound z hz _ _ (M*x*y)
    (hasDerivAt_stepDiff y _ _ (hasDerivAt_stepDiff x f f' h))
    (stepDiff_second_bound x y hx hy f' f'' f''' M h' h'' hM) t

def listDelta (x : α → ℝ) (f : ℝ → ℝ) : List α → ℝ → ℝ
  | [] => f
  | p :: ps => listDelta x (stepDiff (x p) f) ps

theorem stepDiff_crude (x : ℝ) (f : ℝ → ℝ) (B : ℝ)
    (h : ∀ t, |f t| ≤ B) (t : ℝ) : |stepDiff x f t| ≤ 2*B := by
  calc
    |stepDiff x f t| ≤ |f t| + |f (t+x)| := by
      simpa [stepDiff] using abs_sub_le (f t) 0 (f (t+x))
    _ ≤ B+B := add_le_add (h t) (h (t+x))
    _ = _ := by ring

theorem listDelta_crude (x : α → ℝ) (f : ℝ → ℝ) (B : ℝ)
    (h : ∀ t, |f t| ≤ B) (P : List α) (t : ℝ) :
    |listDelta x f P t| ≤ (2 : ℝ)^P.length*B := by
  induction P generalizing f B with
  | nil => simpa [listDelta] using h t
  | cons p P ih =>
    have hh := ih (stepDiff (x p) f) (2*B) (stepDiff_crude (x p) f B h)
    calc
      |listDelta x f (p::P) t| ≤ (2 : ℝ)^P.length*(2*B) := hh
      _ = _ := by simp [pow_succ, mul_assoc]

theorem map_double_prod (η : α → ℝ) (P : List α) :
    (P.map (fun p => 2 * η p)).prod =
      (2 : ℝ)^P.length * (P.map η).prod := by
  induction P with
  | nil => simp
  | cons p P ih => simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]; ring

theorem prod_weights_nonneg (η : α → ℝ) (hη : ∀ p, 0 ≤ η p) (P : List α) :
    0 ≤ (P.map η).prod := by
  induction P with
  | nil => simp
  | cons p P ih => exact mul_nonneg (hη p) ih

theorem weighted_difference (η x : α → ℝ)
    (hη : ∀ p, 0 ≤ η p) (hx : ∀ p, 0 ≤ x p)
    (f f' f'' f''' : ℝ → ℝ) (M₀ M₁ M₂ M₃ : ℝ)
    (h : ∀ t, HasDerivAt f (f' t) t)
    (h' : ∀ t, HasDerivAt f' (f'' t) t)
    (h'' : ∀ t, HasDerivAt f'' (f''' t) t)
    (hm₀ : ∀ t, |f t| ≤ M₀) (hm₁ : ∀ t, |f' t| ≤ M₁)
    (hm₂ : ∀ t, |f'' t| ≤ M₂) (hm₃ : ∀ t, |f''' t| ≤ M₃)
    (P : List α) (t : ℝ) :
    (P.map η).prod * |listDelta x f P t| ≤
      M₀ * prefixWeight (fun p => η p*x p) (fun _ => 0) 0 P +
      M₁ * prefixWeight (fun p => η p*x p) (fun _ => 0) 1 P +
      M₂ * prefixWeight (fun p => η p*x p) (fun _ => 0) 2 P +
      M₃ * prefixWeight (fun p => η p*x p) (fun p => 2*η p) 3 P := by
  cases P with
  | nil => simpa [prefixWeight, listDelta] using hm₀ t
  | cons p P =>
    cases P with
    | nil =>
      have hl := mul_le_mul_of_nonneg_left
        (stepDiff_derivative_bound (x p) (hx p) _ _ M₁ h hm₁ t) (hη p)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, listDelta,
        prefixWeight, mul_zero, zero_add, add_zero]
      exact hl.trans_eq (by ring)
    | cons q P =>
      cases P with
      | nil =>
        have hl := mul_le_mul_of_nonneg_left
          (stepDiff_second_bound (x p) (x q) (hx p) (hx q) _ _ _ M₂ h h' hm₂ t)
          (mul_nonneg (hη p) (hη q))
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, listDelta,
          prefixWeight, mul_zero, zero_add, add_zero]
        exact hl.trans_eq (by ring)
      | cons r P =>
        have hd := listDelta_crude x
          (stepDiff (x r) (stepDiff (x q) (stepDiff (x p) f)))
          (M₃*x p*x q*x r)
          (stepDiff_third_bound (x p) (x q) (x r) (hx p) (hx q) (hx r)
            _ _ _ _ M₃ h h' h'' hm₃) P t
        have hl := mul_le_mul_of_nonneg_left hd
          (prod_weights_nonneg η hη (p::q::r::P))
        have hprod : ∀ Q : List α,
            prefixWeight (fun p => η p * x p) (fun p => 2 * η p) 0 Q =
            (Q.map (fun p => 2 * η p)).prod := by
          intro Q
          induction Q with
          | nil => simp [prefixWeight]
          | cons v Q ih => simp [prefixWeight, ih]
        simp only [prefixWeight, List.map_cons, List.prod_cons, listDelta, zero_mul,
          mul_zero, zero_add, add_zero, hprod, map_double_prod] at hl ⊢
        exact hl.trans_eq (by ring)

theorem difference_uniform_cost
    (η x : α → ℝ) (K₀ K₁ M₀ M₁ M₂ M₃ : ℝ)
    (hη : ∀ p, 0 ≤ η p) (hx : ∀ p, 0 < x p) (hK₁ : 0 ≤ K₁)
    (f f' f'' f''' : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t, HasDerivAt f'' (f''' t) t)
    (hm₀ : ∀ t, |f t| ≤ M₀) (hm₁ : ∀ t, |f' t| ≤ M₁)
    (hm₂ : ∀ t, |f'' t| ≤ M₂) (hm₃ : ∀ t, |f''' t| ≤ M₃)
    (ps : List α) (t : ℝ)
    (hsum : (ps.map (fun p => η p*x p)).sum ≤ K₀)
    (hprofile : profile (fun p => η p*x p) (fun p => 2*η p) x K₀ K₁ 0 ps) :
    ((packets ps).map (fun P => (P.map η).prod * |listDelta x f P t|)).sum ≤
      M₀ + M₁*K₀ + M₂*K₀^2/2 + M₃*K₀^3*K₁/2 := by
  have hx0 : ∀ p, 0 ≤ x p := fun p => (hx p).le
  have ha : ∀ p, 0 ≤ η p*x p := fun p => mul_nonneg (hη p) (hx0 p)
  have sum_nonneg_all : ∀ qs : List α, 0 ≤ (qs.map (fun p => η p*x p)).sum := by
    intro qs
    induction qs with
    | nil => simp
    | cons p qs ih => exact add_nonneg (ha p) ih
  have hsum0 := sum_nonneg_all ps
  exact total_packet_cost _ _ _ K₀ K₁ M₀ M₁ M₂ M₃ ha
    (fun p => mul_nonneg (by norm_num) (hη p)) hx hK₁
    ((abs_nonneg (f' t)).trans (hm₁ t))
    ((abs_nonneg (f'' t)).trans (hm₂ t))
    ((abs_nonneg (f''' t)).trans (hm₃ t))
    ps hsum0 hsum hprofile _ (fun P _ =>
      weighted_difference η x hη hx0 _ _ _ _ M₀ M₁ M₂ M₃ hf hf' hf''
        hm₀ hm₁ hm₂ hm₃ P t)

#print axioms stepDiff_third_bound
#print axioms weighted_difference
#print axioms difference_uniform_cost

end GreavesRealTail
