import CP20.Corollary

/-!
# Evaluating the common offset without roots of unity

The diagonal term for F² is read on a doubled list of roots of F.
The formula holds with multiplicities, even when F is inseparable.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Roots
variable {L : Type} [Field L] [CharP L 2]

theorem diagonal_as_ps [IsAlgClosed L] {F : L[X]} (hF : F ≠ 0)
    {l : List L} (hl : (↑l : Multiset L) = F.roots) {d : ℕ} (hd : 0 < d) :
    diagonalTerm F d = (ps l d)^2 := by
  have hre : ∀ z, (generating (l++l)).comp (C z * X) = evenPart F z := by
    intro z
    have h : generating (l++l) = generating l * generating l := by
      simp only [generating,List.map_append,List.prod_append]
    rw [evenPart,reverse_roots hl,mul_comp,C_comp,← mul_assoc,← map_mul,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hF),map_one,one_mul,h,mul_comp,sq]
  rw [diagonalTerm]
  have hmap : (evenPart F) = fun z => (generating (l++l)).comp (C z * X) :=
    funext fun z => (hre z).symm
  rw [hmap,unity_filter _ hd,lifted_second _ hd,pairs_append,CharTwo.add_self_eq_zero,
    zero_add,crossTerms]
  simp only [List.sum_map_mul_left,List.sum_map_mul_right,ps,sq]

theorem residue_as_ps [IsAlgClosed L] {F : L[X]} (hF : F ≠ 0)
    {l : List L} (hl : (↑l : Multiset L) = F.roots) (k u : ℕ) :
    residue F k u = (k:L)^4 * (ps l (4*u+2*(k-1)+1))^2 := by
  induction k using Nat.twoStepInduction generalizing u with
  | zero => simp [residue]
  | one => simp [residue,diagonal_as_ps hF hl (show 0 < 4*u+1 by omega)]
  | more k ih _ =>
    rw [residue,ih,Nat.cast_add,Nat.cast_ofNat,show (2:L)=0 from CharTwo.two_eq_zero,add_zero]
    by_cases hk : k = 0
    · simp [hk]
    · rw [show 4*(u+1)+2*(k-1)+1 = 4*u+2*(k+2-1)+1 by omega]

def rootMoment (F : L[X]) : L :=
  (F.roots.map (fun x => x * (F.derivative.eval x)^2)).sum

theorem moment_step (F : L[X]) (x : L) :
    x * (F.derivative.eval x)^2 =
      ∑ k ∈ Finset.range (F.natDegree+1), (F.coeff k)^2 * (k:L)^2 * x^(2*(k-1)+1) := by
  rw [derivative_eval,sum_over_range _ (by intros; simp)]
  have hsq (f : ℕ → L) : (∑ k ∈ Finset.range (F.natDegree+1), f k)^2 =
      ∑ k ∈ Finset.range (F.natDegree+1), (f k)^2 := map_sum (frobenius L 2) f _
  rw [hsq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem moment_expansion {F : L[X]} {l : List L} (hl : (↑l : Multiset L) = F.roots) :
    rootMoment F =
      ∑ k ∈ Finset.range (F.natDegree+1), (F.coeff k)^2 * (k:L)^2 * ps l (2*(k-1)+1) := by
  rw [rootMoment,← hl,Multiset.map_coe,Multiset.sum_coe]
  clear hl
  induction l with
  | nil => simp [ps]
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,ih,moment_step,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp [ps,mul_add]

theorem offset_eq [IsAlgClosed L] {F : L[X]} (hF : F ≠ 0) :
    offset F = (rootMoment F)^2 := by
  let l := F.roots.toList
  have hl : (↑l : Multiset L) = F.roots := Multiset.coe_toList _
  rw [moment_expansion hl,offset]
  have hsq (f : ℕ → L) : (∑ k ∈ Finset.range (F.natDegree+1), f k)^2 =
      ∑ k ∈ Finset.range (F.natDegree+1), (f k)^2 := map_sum (frobenius L 2) f _
  rw [hsq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [residue_as_ps hF hl, mul_zero,zero_add]
  ring

end CP20.Roots
