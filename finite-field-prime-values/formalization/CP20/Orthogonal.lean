import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-!
# Finite differencing with orthogonal translates

The proof is over the integers. A square number R² of mutually
orthogonal translates of a sign function gives the exact inequality
R |Σ f| ≤ card C, with no asymptotic constants.
-/
open scoped Classical
namespace CP20.Difference
variable {α τ : Type}

theorem orthogonal_rows (C : Finset α) (T : Finset τ) (g : τ → α → ℤ)
    (h1 : ∀ a ∈ T, ∀ x ∈ C, (g a x)^2 = 1)
    (ho : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∑ x ∈ C, g a x * g b x = 0) :
    ∑ x ∈ C, (∑ a ∈ T, g a x)^2 = (T.card:ℤ)*C.card := by
  simp_rw [sq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _a ∈ T, (C.card:ℤ) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single_of_mem a ha
        (fun b hb hne => ho a ha b hb hne.symm)]
      calc
        _ = ∑ _x ∈ C, (1:ℤ) :=
          Finset.sum_congr rfl fun x hx => by rw [← sq,h1 a ha x hx]
        _ = _ := by simp
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem orthogonal_bound (C : Finset α) (T : Finset τ) (g : τ → α → ℤ)
    (h1 : ∀ a ∈ T, ∀ x ∈ C, (g a x)^2 = 1)
    (ho : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∑ x ∈ C, g a x * g b x = 0)
    {s : ℤ} (hs : ∀ a ∈ T, ∑ x ∈ C, g a x = s)
    {R : ℕ} (hr : 0 < R) (ht : T.card = R^2) :
    (R:ℤ)*|s| ≤ C.card := by
  have hsum : ∑ x ∈ C, ∑ a ∈ T, g a x = (T.card:ℤ)*s := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _a ∈ T, s := Finset.sum_congr rfl hs
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have h := Finset.sum_mul_sq_le_sq_mul_sq C (fun _ => (1:ℤ)) (fun x => ∑ a ∈ T, g a x)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  rw [hsum,orthogonal_rows C T g h1 ho,ht,Nat.cast_pow] at h
  have hp : 0 < (R:ℤ) := by exact_mod_cast hr
  have hh : ((R:ℤ)*s)^2 ≤ (C.card:ℤ)^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hp 2)
    calc
      _ = ((R:ℤ)^2*s)^2 := by ring
      _ ≤ _ := h
      _ = _ := by ring
  simpa only [abs_mul,abs_of_pos hp,abs_of_nonneg (Int.natCast_nonneg _)] using sq_le_sq.mp hh

theorem fiber_bound [DecidableEq τ] (C : Finset α) (f : α → ℤ) (p : α → τ) (R : ℕ)
    (h : ∀ y ∈ C.image p, (R:ℤ) * |∑ x ∈ C with p x = y, f x| ≤
        ((C.filter fun x => p x = y).card : ℤ)) :
    (R:ℤ)*|∑ x ∈ C, f x| ≤ C.card := by
  have hm : ∀ x ∈ C, p x ∈ C.image p := fun x hx => Finset.mem_image_of_mem p hx
  rw [← Finset.sum_fiberwise_of_maps_to hm f]
  calc
    _ ≤ (R:ℤ)*∑ y ∈ C.image p, |∑ x ∈ C with p x = y, f x| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Int.natCast_nonneg _)
    _ ≤ ∑ y ∈ C.image p, ((C.filter fun x => p x = y).card : ℤ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum h
    _ = _ := by
      rw [← Nat.cast_sum]
      exact congrArg (fun n : ℕ => (n:ℤ))
        (Finset.card_eq_sum_card_fiberwise (f:=p) (s:=C) (t:=C.image p) (fun _ hx => hm _ hx)).symm

variable [AddCommGroup α]

theorem translate_sum {C : Finset α} {t : α} (h : ∀ x ∈ C, x+t ∈ C)
    (ht : t+t = 0) (f : α → ℤ) :
    (∑ x ∈ C, f (x+t)) = ∑ x ∈ C, f x :=
  Finset.sum_bij (fun x _ => x+t) h (fun _ _ _ _ he => add_right_cancel he)
    (fun x hx => ⟨x+t,h x hx,by rw [add_assoc,ht,add_zero]⟩) (fun _ _ => rfl)

theorem signed_pairing {C : Finset α} {t : α} (h : ∀ x ∈ C, x+t ∈ C)
    (ht : t+t = 0) (f : α → ℤ) (hs : ∀ x ∈ C, (f x)^2 = 1)
    (hflip : ∀ x ∈ C, f x * f (x+t) = -1) : ∑ x ∈ C, f x = 0 := by
  have hn : ∀ x ∈ C, f (x+t) = - f x := by
    intro x hx
    calc
      _ = (f x)^2 * f (x+t) := by rw [hs x hx,one_mul]
      _ = _ := by rw [sq,mul_assoc,hflip x hx,mul_neg_one]
  have he := translate_sum h ht f
  have hf : ∑ x ∈ C, f (x+t) = -(∑ x ∈ C, f x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hn
  omega

end CP20.Difference
