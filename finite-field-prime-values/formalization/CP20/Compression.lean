import CP20.Deficit
import CP20.GoodModulus
import CP20.Classes

/-!
# Bounding a tangent kernel by polynomial compression

The tame case confines all first variations to multiples of a large
fixed polynomial. In wild characteristic, two copies of the kernel
fit into a space of dimension D+1 by using multiplication by T.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Separation
open Classes
variable {K W : Type} [Field K] [Fintype K] [Fintype W] [AddCommGroup W] [Module K W]
variable {D : ℕ}

omit [Fintype K] in
theorem zero_short_multiple {A M : K[X]} (hd : A.degree < (M.natDegree : WithBot ℕ))
    (hm : M ∣ A) : A = 0 := by
  by_contra h
  exact (natDegree_le_of_dvd hm h).not_gt ((natDegree_lt_iff_degree_lt h).mpr hd)

theorem rank_by_factor (U : W →ₗ[K] K[X]) (hu : ∀ x, (U x).degree < (D : WithBot ℕ))
    (hi : ∀ x, U x = 0 → x = 0)
    {M : K[X]} (hm : M ≠ 0) (hf : ∀ x, M ∣ U x) :
    Module.finrank K W ≤ D - M.natDegree := by
  have hd (x : W) : U x / M ∈ short K (D-M.natDegree) := by
    rw [mem_short]
    by_cases h : U x / M = 0
    · simp [h]
    have hn : U x ≠ 0 := fun he => h (by rw [he,EuclideanDomain.zero_div])
    have hh := (natDegree_lt_iff_degree_lt hn).mpr (hu x)
    conv_lhs at hh => rw [← EuclideanDomain.mul_div_cancel' hm (hf x),natDegree_mul hm h]
    exact (natDegree_lt_iff_degree_lt h).mp (by omega)
  let f : W → ↥(short K (D-M.natDegree)) := fun x => ⟨U x / M,hd x⟩
  have hinj : Function.Injective f := by
    intro x y h
    have e : U x / M = U y / M := congrArg Subtype.val h
    apply sub_eq_zero.mp
    apply hi
    rw [map_sub,sub_eq_zero,← EuclideanDomain.mul_div_cancel' hm (hf x),e,
      EuclideanDomain.mul_div_cancel' hm (hf y)]
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe,card_short,Module.card_eq_pow_finrank (K:=K)] at h
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp h

omit [Fintype K] in
theorem short_X {A : K[X]} (h : A.degree < (D : WithBot ℕ)) :
    (X*A).degree < ((D+1:ℕ) : WithBot ℕ) := by
  by_cases ha : A = 0
  · simp [ha]
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero X_ne_zero ha),natDegree_X_mul ha]
  exact Nat.succ_lt_succ ((natDegree_lt_iff_degree_lt ha).mpr h)

theorem rank_by_shift (U : W →ₗ[K] K[X]) (hu : ∀ x, (U x).degree < (D : WithBot ℕ))
    (hi : ∀ x y, U y = X*U x → x = 0 ∧ y = 0) :
    Module.finrank K W ≤ (D+1)/2 := by
  have hd (x : W × W) : U x.2 - X*U x.1 ∈ short K (D+1) := by
    rw [mem_short]
    exact (degree_sub_le _ _).trans_lt (max_lt ((hu _).trans_le (by exact_mod_cast Nat.le_succ D)) (short_X (hu _)))
  let f : W × W → ↥(short K (D+1)) := fun x => ⟨_,hd x⟩
  have hinj : Function.Injective f := by
    intro x y h
    have e : U x.2 - X*U x.1 = U y.2 - X*U y.1 := congrArg Subtype.val h
    have he := hi (x.1-y.1) (x.2-y.2) (by
      rw [map_sub,map_sub,mul_sub,← sub_eq_zero]
      convert sub_eq_zero.mpr e using 1; ring)
    exact Prod.ext (sub_eq_zero.mp he.1) (sub_eq_zero.mp he.2)
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe,card_short,Fintype.card_prod,Module.card_eq_pow_finrank (K:=K),
    ← pow_add] at h
  have := (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp h
  omega

end CP20.Separation
