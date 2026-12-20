import CP20.DiscFiber

/-!
# Affine dependence on a level in the full degree range below twice the degree
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [Field K] [CharP K 2] {F G : K[X]} {d : ℕ}

theorem even_drop (hf : F.natDegree = d) (he : 2 ∣ d) (hd : 0 < d) :
    (Polynomial.derivative F).natDegree ≤ d-2 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [Polynomial.coeff_derivative,← Nat.cast_succ]
  by_cases hm : n+1 = d
  · rw [Nat.succ_eq_add_one,hm,(CharP.cast_eq_zero_iff K 2 _).mpr he,mul_zero]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show F.natDegree < n+1 by omega),zero_mul]

variable [IsAlgClosed K]

theorem affine_trace (hf : F.natDegree = d) (he : 2 ∣ d) (hd : 0 < d)
    (hg : G.natDegree < 2*d) :
    ∃ a c : K, ∀ (y : K) (l : List K), (↑l : Multiset K) = (F-Polynomial.C y).roots →
      evalSum l G = a+y*c := by
  let Z := rev G.natDegree G * euler (rev d F)
  refine ⟨term Z (rev d F) G.natDegree d 0,term Z (rev d F) G.natDegree d 1,?_⟩
  intro y l hl
  rw [level_trace hl hf hd he (le_refl G.natDegree),← mul_assoc,
    level_expansion (rev_ne hf hd) hd y _ (r:=2) (by omega),show 2 = 1+1 from rfl,
    sum_range_succ,sum_range_one,pow_zero,one_mul,pow_one]

theorem affine_response (hf : F.natDegree = d) (he : 2 ∣ d) (hd : 0 < d)
    (hg : G.natDegree ≤ d+1) :
    ∃ a c : K, ∀ (y : K) (l : List K), (↑l : Multiset K) = (F-Polynomial.C y).roots →
      evalSum l (G*Polynomial.derivative F) = a+y*c := by
  apply affine_trace hf he hd
  exact Polynomial.natDegree_mul_le.trans_lt ((Nat.add_le_add hg (even_drop hf he hd)).trans_lt
    (by omega))

end CP20.Tate
