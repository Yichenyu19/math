import CP20.Difference

/-!
# Detecting a minus sign by an Artin–Schreier obstruction

We only need to know that the additive map x ↦ x²+x is not onto the
finite base field. In the algebraic closure, q-Frobenius detects whether
a lift lies in that base field. No character-sum theorem is used.
-/
noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid
namespace CP20.Quadratic
open Roots
variable {K L ι : Type} [Field K] [Fintype K] [CharP K 2] [Field L] [CharP L 2]

theorem missing_as (K : Type) [Field K] [Fintype K] [CharP K 2] :
    ∃ a : K, ∀ x : K, x^2+x ≠ a := by
  by_contra! h
  have hi : Function.Injective (fun x : K => x^2+x) := Finite.injective_iff_surjective.mpr h
  exact zero_ne_one (hi (show (0:K)^2+0 = 1^2+1 by simp [CharTwo.add_self_eq_zero]))

theorem fourth_hits {c : K} (hc : c ≠ 0) :
    ∃ r : K, r ≠ 0 ∧ ∀ x : K, x^2+x ≠ c*r^4 := by
  obtain ⟨a,ha⟩ := missing_as K
  have hi : Function.Injective (fun r : K => r^4) :=
    (iterateFrobenius K 2 2).injective
  obtain ⟨r,hr⟩ := Finite.injective_iff_surjective.mp hi (a/c)
  change r^4 = a/c at hr
  have he : c*r^4 = a := by rw [hr,mul_div_cancel₀ _ hc]
  refine ⟨r,?_,by rwa [he]⟩
  intro h
  exact ha 0 (by rw [← he,h];simp)

variable [Algebra K L] [Algebra.IsAlgebraic K L]

omit [CharP K 2] [CharP L 2] in
theorem fixed_in_base {x : L} (hx : fr K L x = x) :
    x ∈ (algebraMap K L).range := by
  have hp := minpoly.irreducible ((Algebra.IsAlgebraic.isAlgebraic (R:=K) x).isIntegral)
  rw [← minpoly.natDegree_eq_one_iff,← Nat.dvd_one,← fr_period hp (minpoly.aeval K x)]
  simpa using hx

def SignAt (K : Type) [Field K] [Fintype K] [Algebra K L] [Algebra.IsAlgebraic K L]
    (r : L) (z : ℤ) : Prop :=
  ∃ (x : L) (m : ℕ), x^2+x = r ∧ fr K L x+x = (m:L) ∧ z = (-1:ℤ)^m

omit [CharP K 2] in
theorem SignAt.mul {r s : L} {a b : ℤ} (ha : SignAt K r a) (hb : SignAt K s b) :
    SignAt K (r+s) (a*b) := by
  obtain ⟨x,m,hx,hf,rfl⟩ := ha
  obtain ⟨y,n,hy,hg,rfl⟩ := hb
  exact ⟨x+y,m+n,by rw [CharTwo.add_sq,add_add_add_comm,hx,hy],
    by rw [map_add,add_add_add_comm,hf,hg,Nat.cast_add],(pow_add _ _ _).symm⟩

omit [CharP K 2] in
theorem SignAt.negative {a : K} {z : ℤ} (h : SignAt K (algebraMap K L a) z)
    (ha : ∀ x : K, x^2+x ≠ a) : z = -1 := by
  obtain ⟨x,m,hx,hf,rfl⟩ := h
  have hm : ¬ 2 ∣ m := by
    intro he
    rw [(CharP.cast_eq_zero_iff L 2 _).mpr he,CharTwo.add_eq_zero] at hf
    obtain ⟨y,rfl⟩ := fixed_in_base hf
    exact ha y ((algebraMap K L).injective (by rw [map_add,_root_.map_pow]; exact hx))
  rw [neg_one_pow_eq_pow_mod_two,show m%2=1 by omega,pow_one]

variable [Fintype ι]

def tupleSign (c : ι → K) (F : K[X]) := ∏ i, mobius (value F (c i))

omit [Fintype K] in
theorem tupleSign_sq (c : ι → K) (hc : ∀ i, c i ≠ 0) (F : K[X]) : tupleSign c F ^ 2 = 1 := by
  rw [tupleSign,← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => mobius_sq (value_squarefree F (hc i))

theorem sign_at (L : Type) [Field L] [CharP L 2] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] {c : ι → K} (hc : ∀ i, c i ≠ 0)
    {F : K[X]} (hn : 0 < F.natDegree) :
    SignAt K ((Fintype.card ι:L)*((F.natDegree/2:ℕ):L) +
      (algebraMap K L (∑ i, (c i)⁻¹))^4 * (rootMoment (F.map (algebraMap K L)))^2)
      (tupleSign c F) := by
  have hF : F ≠ 0 := fun h => by rw [h,natDegree_zero] at hn;omega
  choose s hs he using fun i => as_sign L hn (hc i)
  refine ⟨∑ i, s i,∑ i, (normalizedFactors (value F (c i))).card,?_,?_,?_⟩
  · have hsq : (∑ i, s i)^2 = ∑ i, (s i)^2 := map_sum (frobenius L 2) s _
    rw [hsq,← Finset.sum_add_distrib]
    simp_rw [hs]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← fourth_sum, Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,map_sum,offset_eq (Polynomial.map_ne_zero hF)]
  · rw [map_sum,← Finset.sum_add_distrib,Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => he i
  · simp only [tupleSign,mobius,fun i => value_squarefree F (hc i),ite_true]
    rw [Finset.prod_pow_eq_pow_sum]

end CP20.Quadratic
