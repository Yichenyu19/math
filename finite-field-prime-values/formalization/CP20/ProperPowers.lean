import CP20.GeometricPoints
import CP20.PrimeMass

/-!
# Normalized von Mangoldt weights and proper powers

No leading-coefficient-one assumption is needed on the specialization:
we apply the previously proved monic identities to its associate.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Separation
open Classes Divisor Fixed
variable {K ι : Type} [Field K] {W : K[X]} {H : ℕ}

def lambdaWeight (W : K[X]) : ℚ := (mangoldt (normalize W) : ℚ) / W.natDegree

theorem lambda_open (hw : 0 < W.natDegree) :
    lambdaWeight W = ∑ j ∈ Finset.range (W.natDegree+1),
      (B (normalize W) j : ℚ) * (1 - j/(W.natDegree:ℚ)) := by
  have hz : W ≠ 0 := fun he => hw.ne' (by rw [he,natDegree_zero])
  simpa only [lambdaWeight,natDegree_normalize] using
    opening (monic_normalize hz) (by rwa [natDegree_normalize])

theorem lambda_prime (hi : Irreducible W) : lambdaWeight W = 1 := by
  rw [lambdaWeight,mangoldt_prime (monic_normalize hi.ne_zero)
    ((normalize_associated W).symm.irreducible hi),natDegree_normalize]
  exact div_self (Nat.cast_ne_zero.mpr hi.natDegree_pos.ne')

theorem lambda_bounds (hw : W ≠ 0) : 0 ≤ lambdaWeight W ∧ lambdaWeight W ≤ 1 := by
  have hm := monic_normalize hw
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)⟩
  by_cases hi : Irreducible W
  · rw [mangoldt_prime hm ((normalize_associated W).symm.irreducible hi),natDegree_normalize]
  by_cases h : mangoldt (normalize W) = 0
  · rw [h];exact Nat.zero_le _
  obtain ⟨P,hP,hp,hd,he,_⟩ := base_of_power hm
    (mt (normalize_associated W).irreducible hi) h
  rw [he,mangoldt_prime hP hp]
  rw [natDegree_normalize] at hd
  omega

theorem lambda_square (hw : W ≠ 0) (hi : ¬Irreducible W)
    (hn : lambdaWeight W ≠ 0) (hh : 3*H ≤ W.natDegree) : HasSquare W H := by
  have hv : mangoldt (normalize W) ≠ 0 := fun he => hn (by simp [lambdaWeight,he])
  have hm := monic_normalize hw
  have hex : ∃ (P : K[X]) (e : ℕ), Irreducible P ∧ P.Monic ∧ e ≠ 0 ∧ normalize W = P^e :=
    by_contra fun h => hv (mangoldt_other hm h)
  obtain ⟨P,e,hp,hP,he,heq⟩ := hex
  have ht : e ≠ 1 := fun h => hi ((normalize_associated W).irreducible
    (by rw [heq,h,pow_one];exact hp))
  have hd : W.natDegree = e * P.natDegree := by
    rw [← natDegree_normalize (p:=W),heq,natDegree_pow]
  have hl := Nat.mul_le_mul_right P.natDegree (show e ≤ 3*(e/2) by omega)
  rw [Nat.mul_assoc] at hl
  refine ⟨P^(e/2),hP.pow _,by rw [natDegree_pow];omega,?_⟩
  rw [← (normalize_associated W).dvd_iff_dvd_right,heq,← pow_mul]
  exact pow_dvd_pow P (by omega)

variable [Fintype ι]

def tupleWeight (Q : ι → K[X][X]) (Y : K[X]) : ℚ :=
  ∏ i, lambdaWeight ((Q i).eval Y)

def AllPrime (Q : ι → K[X][X]) (Y : K[X]) : Prop :=
  ∀ i, Irreducible ((Q i).eval Y)

theorem weight_bounds {Q : ι → K[X][X]} {Y : K[X]} (h : ∀ i, (Q i).eval Y ≠ 0) :
    0 ≤ tupleWeight Q Y ∧ tupleWeight Q Y ≤ 1 := by
  refine Finset.prod_induction (fun i => lambdaWeight ((Q i).eval Y))
    (fun a => 0 ≤ a ∧ a ≤ 1) ?_ ⟨zero_le_one,le_rfl⟩ (fun i _ => lambda_bounds (h i))
  intro a b ha hb
  exact ⟨mul_nonneg ha.1 hb.1,(mul_le_mul_of_nonneg_left hb.2 ha.1).trans
    (by rw [mul_one];exact ha.2)⟩

theorem weight_error {Q : ι → K[X][X]} {Y : K[X]} (h : ∀ i, (Q i).eval Y ≠ 0)
    (hh : ∀ i, 3*H ≤ ((Q i).eval Y).natDegree) :
    |tupleWeight Q Y - (if AllPrime Q Y then 1 else 0)| ≤
      if HasSquare ((∏ i, Q i).eval Y) H then (1:ℚ) else 0 := by
  by_cases ha : AllPrime Q Y
  · have ht : tupleWeight Q Y = 1 := Finset.prod_eq_one (fun i _ => lambda_prime (ha i))
    rw [ht,ite_eq_left ha,sub_self,abs_zero]
    split <;> simp
  rw [ite_eq_right ha,sub_zero,abs_of_nonneg (weight_bounds h).1]
  by_cases hw : tupleWeight Q Y = 0
  · rw [hw];split <;> simp
  obtain ⟨i,hi⟩ := not_forall.mp ha
  have he := Finset.prod_ne_zero_iff.mp hw i (Finset.mem_univ i)
  obtain ⟨M,hm,hd,hv⟩ := lambda_square (h i) hi he (hh i)
  have hs : HasSquare ((∏ i, Q i).eval Y) H := by
    rw [eval_prod]
    exact ⟨M,hm,hd,hv.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩
  rw [ite_eq_left hs]
  exact (weight_bounds h).2

end CP20.Separation
