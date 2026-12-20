import CP20.CoefficientBox

/-!
# Realizing the two test directions in the actual independent coefficient slots
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] {m n : ℕ}
variable {r : K} {a : PowerSeries K} {A : K → ℕ → PowerSeries K}

def rawLine (r p q : K) (j : ℕ) := if j = 0 then p-r*q else if j = 1 then q else 0

theorem LocalTest.affine (h : LocalTest A a m) {k : ℕ} (hk : k < m) (x : K) :
    A x k = C (coeff 0 (A x k))+C (coeff 1 (A x k))*X := by
  obtain ⟨p,q,he⟩ := h.polynomial k hk
  simp only [he,map_add,coeff_C,linear_coeff,ite_true,ite_eq_right (show 0 ≠ 1 by decide),
    ite_eq_right (show 1 ≠ 0 by decide),zero_add,add_zero]

theorem LocalTest.raw_poly (h : LocalTest A a m) (r : K) (k : ℕ) (hk : k ≤ m) (j : ℕ) :
    ∃ p : K[X], ∀ x, rawLine r (coeff 0 (A x k)) (coeff 1 (A x k)) j = p.eval x := by
  obtain ⟨P,hP⟩ := h.coeff_poly hk 0
  obtain ⟨Q,hQ⟩ := h.coeff_poly hk 1
  refine ⟨if j = 0 then P-Polynomial.C r*Q else if j = 1 then Q else 0,?_⟩
  intro x
  rw [rawLine,hP,hQ]
  split
  · rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C]
  split
  · rfl
  rw [Polynomial.eval_zero]

variable [IsUltrametricDist K]

theorem raw_bounded (hr : ‖r‖ ≤ 1) {p q : K} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (j : ℕ) :
    ‖rawLine r p q j‖ ≤ 1 := by
  rw [rawLine]
  split
  · exact (minus_bound _ _).trans (max_le hp (unit_product hr hq))
  split
  · exact hq
  rw [norm_zero];exact zero_le_one

theorem raw_expand (hn : 2 ≤ n) (p q : K) (v : Fin n → integers K)
    (hv : ∀ j, (v j : K) = rawLine r p q j.val) :
    atPosition r v = C p+C q*X := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hi : i.val = 0 := rfl
  have hj : j.val = 1 := rfl
  have he (l : Fin n) : C (v l : K)*(X+C r)^l.val =
      (if i = l then C (p-r*q) else 0) + (if j = l then C q*(X+C r) else 0) := by
    simp only [hv,rawLine,Fin.ext_iff,hi,hj]
    by_cases h0 : l.val = 0
    · simp [h0]
    by_cases h1 : l.val = 1
    · simp [h1]
    simp [h0,h1,Ne.symm h0,Ne.symm h1]
  simp only [atPosition,he,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,map_sub,map_mul]
  ring

end CP20.Tate
