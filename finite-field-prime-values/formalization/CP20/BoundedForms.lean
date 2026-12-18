import CP20.SecantBound
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Algebra-valued polynomial dependence and degree control

Bounded records polynomial dependence on the chosen coordinates. The
target can be the full univariate polynomial ring; applying any linear
functional still gives a multivariate polynomial of the stated degree.
-/
noncomputable section
open scoped Classical
namespace CP20.Separation
variable {K ι α R : Type} [Field K] [CommRing R] [Algebra K R]

inductive Bounded (x : α → ι → K) : ℕ → (α → R) → Prop where
  | const (r : R) : Bounded x 0 (fun _ => r)
  | add {d : ℕ} {f g : α → R} : Bounded x d f → Bounded x d g → Bounded x d (fun a => f a + g a)
  | mulX {d : ℕ} {f : α → R} (i : ι) : Bounded x d f → Bounded x (d+1) (fun a => x a i • f a)
  | lift {d e : ℕ} {f : α → R} : Bounded x d f → d ≤ e → Bounded x e f

variable {x : α → ι → K} {f g : α → R} {d e : ℕ}

theorem Bounded.functional (hf : Bounded x d f) (ℓ : R →ₗ[K] K) :
    ∃ p : MvPolynomial ι K, p.totalDegree ≤ d ∧ ∀ a, MvPolynomial.eval (x a) p = ℓ (f a) := by
  induction hf generalizing ℓ with
  | const r => exact ⟨MvPolynomial.C (ℓ r),by simp,by simp⟩
  | add _ _ ih ik =>
    obtain ⟨p,hp,he⟩ := ih ℓ
    obtain ⟨q,hq,hf⟩ := ik ℓ
    exact ⟨p+q,(MvPolynomial.totalDegree_add _ _).trans (max_le hp hq),by simp [he,hf]⟩
  | mulX i _ ih =>
    obtain ⟨p,hp,he⟩ := ih ℓ
    refine ⟨MvPolynomial.X i * p,(MvPolynomial.totalDegree_mul _ _).trans ?_,by simp [he]⟩
    rw [MvPolynomial.totalDegree_X];omega
  | lift _ h ih =>
    obtain ⟨p,hp,he⟩ := ih ℓ
    exact ⟨p,hp.trans h,he⟩

theorem Bounded.const_mul (r : R) (hf : Bounded x d f) : Bounded x d (fun a => r * f a) := by
  induction hf with
  | const s => exact .const (r*s)
  | add _ _ ih ik => simp_rw [mul_add];exact ih.add ik
  | mulX i _ ih => simp_rw [mul_smul_comm];exact .mulX i ih
  | lift _ h ih => exact ih.lift h

theorem Bounded.mul (hf : Bounded x d f) (hg : Bounded x e g) :
    Bounded x (d+e) (fun a => f a * g a) := by
  induction hf with
  | const s => rw [zero_add];exact hg.const_mul s
  | add _ _ ih ik => simp_rw [add_mul];exact ih.add ik
  | mulX i _ ih => simp_rw [smul_mul_assoc];rw [Nat.add_right_comm];exact .mulX i ih
  | lift _ h ih => exact ih.lift (Nat.add_le_add_right h _)

theorem Bounded.sub (hf : Bounded x d f) (hg : Bounded x d g) :
    Bounded x d (fun a => f a - g a) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.const_mul (-1))

theorem Bounded.pow (hf : Bounded x d f) (n : ℕ) :
    Bounded x (n*d) (fun a => f a ^ n) := by
  induction n with
  | zero => simp only [zero_mul,pow_zero];exact .const 1
  | succ n ih => simp_rw [pow_succ,Nat.succ_mul];exact ih.mul hf

theorem bounded_sum {β : Type} {s : Finset β} {v : β → α → R}
    (h : ∀ i ∈ s, Bounded x d (v i)) :
    Bounded x d (fun a => ∑ i ∈ s, v i a) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (Bounded.const 0).lift (Nat.zero_le _)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem coord_expansion [Fintype ι] (v : ι → K) :
    ∑ i, v i • (Pi.single i 1 : ι → K) = v := by
  ext j
  simp only [Finset.sum_apply,← Pi.single_smul,smul_eq_mul,mul_one]
  exact Fintype.sum_pi_single j v

theorem linear_expansion [Fintype ι] (L : (ι → K) →ₗ[K] R) (v : ι → K) :
    ∑ i, v i • L (Pi.single i 1) = L v := by
  simp_rw [← map_smul,← map_sum,coord_expansion]

theorem bounded_linear [Fintype ι] (L : (ι → K) →ₗ[K] R) :
    Bounded x 1 (fun a => L (x a)) := by
  have h (a : α) := linear_expansion L (x a)
  simp_rw [← h]
  exact bounded_sum (v:=fun i a => x a i • L (Pi.single i 1))
    (fun i _ => .mulX i (.const _))

open Polynomial

theorem Bounded.eval (hf : Bounded x 1 f) (Q : R[X]) :
    Bounded x Q.natDegree (fun a => Q.eval (f a)) := by
  simp_rw [eval_eq_sum_range]
  refine bounded_sum (v:=fun i a => Q.coeff i * f a ^ i) fun i hi => ?_
  exact ((hf.pow i).const_mul _).lift (by have := Finset.mem_range.mp hi;omega)

def slope (Q : R[X]) (x y : R) := (Q /ₘ (X - C x)).eval y

theorem slope_mul (Q : R[X]) (x y : R) :
    slope Q x y * (y-x) = Q.eval y - Q.eval x := by
  have h := congrArg (eval y) (X_sub_C_mul_divByMonic_eq_sub_modByMonic Q x)
  rw [modByMonic_X_sub_C_eq_C_eval,eval_mul,eval_sub,eval_X,eval_C,eval_sub,eval_C,mul_comm] at h
  exact h

theorem slope_self (Q : R[X]) (x : R) : slope Q x x = (derivative Q).eval x := by
  have h := congrArg (eval x) (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative Q x)
  rw [eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at h
  exact h

theorem Bounded.slope [Nontrivial R] (hf : Bounded x 1 f) (Q : R[X]) (r : R) :
    Bounded x (Q.natDegree-1) (fun a => Separation.slope Q r (f a)) := by
  have h := hf.eval (Q /ₘ (X - C r))
  rwa [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C] at h

end CP20.Separation
