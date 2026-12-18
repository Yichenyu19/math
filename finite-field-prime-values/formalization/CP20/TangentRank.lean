import CP20.Compression

/-!
# Tame and wild tangent directions

Tame: B u = M^a(A h + M g), a≥1; M^a divides u.
Wild: B u = A h + M g, h'=0, deg(T h)<deg M. If both u and
T u occur, then h₂ = T h₁ mod M, hence identically. Differentiating
forces h₁ = 0. In both cases the ambient incidence coordinates
are recovered from the three variations u,h,g.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Separation
variable {K W : Type} [Field K] [Fintype K] [Fintype W] [AddCommGroup W] [Module K W]
variable {D : ℕ} {A M B : K[X]}

theorem tame_rank (U H G : W →ₗ[K] K[X]) (hu : ∀ x, (U x).degree < (D : WithBot ℕ))
    (hi : ∀ x, U x = 0 → H x = 0 → G x = 0 → x = 0)
    (hm : M ≠ 0) (ha : IsCoprime M A) (hb : IsCoprime M B)
    (hh : ∀ x, (H x).degree < (M.natDegree : WithBot ℕ))
    {a : ℕ} (hd : D ≤ 2 * (M^a).natDegree)
    (he : ∀ x, B*U x = M^a * (A*H x + M*G x)) :
    Module.finrank K W ≤ (D+1)/2 := by
  have hf (x : W) : M^a ∣ U x :=
    hb.pow_left.dvd_of_dvd_mul_left ⟨_,he x⟩
  refine (rank_by_factor U hu ?_ (pow_ne_zero a hm) hf).trans (by omega)
  intro x hx
  have h := he x
  rw [hx,mul_zero,eq_comm,mul_eq_zero] at h
  have he' := h.resolve_left (pow_ne_zero a hm)
  have hz := zero_short_multiple (hh x) (ha.dvd_of_dvd_mul_left
    ⟨-G x,by rw [mul_neg];exact eq_neg_of_add_eq_zero_left he'⟩)
  rw [hz,mul_zero,zero_add,mul_eq_zero] at he'
  exact hi x hx hz (he'.resolve_left hm)

theorem wild_rank (U H G : W →ₗ[K] K[X]) (hu : ∀ x, (U x).degree < (D : WithBot ℕ))
    (hi : ∀ x, U x = 0 → H x = 0 → G x = 0 → x = 0)
    (hm : M ≠ 0) (ha : IsCoprime M A) (hb : IsCoprime M B)
    (hh : ∀ x, (H x).degree < (M.natDegree : WithBot ℕ))
    (hx : ∀ x, (X*H x).degree < (M.natDegree : WithBot ℕ))
    (hz : ∀ x, derivative (H x) = 0) (hd : D ≤ M.natDegree)
    (he : ∀ x, B*U x = A*H x + M*G x) :
    Module.finrank K W ≤ (D+1)/2 := by
  have van (x : W) (h : H x = 0) : x = 0 := by
    have he' := he x
    rw [h,mul_zero,zero_add] at he'
    have hu' := zero_short_multiple ((hu x).trans_le (by exact_mod_cast hd :
      (D:WithBot ℕ) ≤ ↑M.natDegree)) (hb.dvd_of_dvd_mul_left ⟨_,he'⟩)
    rw [hu',mul_zero,eq_comm,mul_eq_zero] at he'
    exact hi x hu' h (he'.resolve_left hm)
  refine rank_by_shift U hu ?_
  intro x y hy
  have hc : M ∣ A*(H y-X*H x) := by
    refine ⟨X*G x-G y,?_⟩
    have h := he y
    rw [hy,mul_left_comm B,he x] at h
    calc
      _ = (A*H y + M*G y)-X*(A*H x + M*G x) + M*(X*G x-G y) := by ring
      _ = _ := by rw [h,sub_self,zero_add]
  have e := sub_eq_zero.mp (zero_short_multiple
    ((degree_sub_le _ _).trans_lt (max_lt (hh y) (hx x))) (ha.dvd_of_dvd_mul_left hc))
  have z := congrArg derivative e
  rw [hz,derivative_mul,derivative_X,hz,one_mul,mul_zero,add_zero] at z
  exact ⟨van x z.symm,van y (by rw [e,← z,mul_zero])⟩

end CP20.Separation
