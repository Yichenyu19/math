import CP20.Opening

/-!
# Complementary divisors in the balanced corners (§11)

Only the high coordinates must be squarefree. The passage to a whole
class requires a constant *product* of signs; constancy of the individual
signs is neither needed nor assumed.
-/

noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Divisor
variable {K ι : Type} [Field K]

theorem B_complement {Y : K[X]} (hY : Y.Monic) (hsq : Squarefree Y)
    {t : ℕ} (ht : t ≤ Y.natDegree) : B Y (Y.natDegree-t) = mobius Y * B Y t := by
  have he := block_props hY (Finset.Subset.refl (primes Y))
  rw [squarefree_block hY hsq] at he
  have hdeg := he.2.2.2.1
  have hsign := he.2.2.2.2
  have hsd {S : Finset K[X]} (hs : S ⊆ primes Y) :
      weight (primes Y \ S) + weight S = Y.natDegree := by
    rw [hdeg]
    exact Finset.sum_sdiff hs
  rw [B_eq hY, B_eq hY, hsign,Finset.mul_sum]
  refine Finset.sum_bij' (fun S _ => primes Y \ S) (fun S _ => primes Y \ S)
    ?_ ?_ ?_ ?_ ?_
  · intro S hs
    obtain ⟨h,hw⟩ := Finset.mem_filter.mp hs
    have := hsd (Finset.mem_powerset.mp h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,by omega⟩
  · intro S hs
    obtain ⟨h,hw⟩ := Finset.mem_filter.mp hs
    have := hsd (Finset.mem_powerset.mp h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,by omega⟩
  · exact fun _ hs => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
  · exact fun _ hs => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
  · intro S hs
    have h := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
    rw [← pow_add]
    
    rw [neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two (_+_)]
    congr 1
    omega

variable [Fintype ι]

def high (N : ι → ℕ) (H : Finset ι) (t : ι → ℕ) : ι → ℕ :=
  fun i => if i ∈ H then N i - t i else t i

theorem profile_complement {Y : ι → K[X]} (hY : ∀ i, (Y i).Monic)
    {H : Finset ι} (hsq : ∀ i ∈ H, Squarefree (Y i))
    {t : ι → ℕ} (ht : ∀ i ∈ H, t i ≤ (Y i).natDegree) :
    profileB Y (high (fun i => (Y i).natDegree) H t) =
      (∏ i ∈ H, mobius (Y i)) * profileB Y t := by
  have he : ∀ i, B (Y i) (high (fun j => (Y j).natDegree) H t i) =
      (if i ∈ H then mobius (Y i) else 1) * B (Y i) (t i) := by
    intro i
    by_cases hi : i ∈ H
    · simp [high,hi,B_complement (hY i) (hsq i hi) (ht i hi)]
    · simp [high,hi]
  unfold profileB
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_mem,Finset.univ_inter]

theorem corner_weight (N : ι → ℕ) (hn : ∀ i, 0 < N i)
    (H : Finset ι) {t : ι → ℕ} (ht : ∀ i ∈ H, t i ≤ N i) :
    (∏ i, (1 - (high N H t i:ℚ)/N i)) =
      (∏ i ∈ H, (t i:ℚ)/N i) * ∏ i ∈ Hᶜ, (1-(t i:ℚ)/N i) := by
  have hw (i : ι) : (1 - (high N H t i:ℚ)/N i) =
      if i ∈ H then (t i:ℚ)/N i else 1-(t i:ℚ)/N i := by
    unfold high
    split
    · rename_i hi
      have h0 : (N i:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i).ne'
      rw [Nat.cast_sub (ht i hi)]
      field_simp
      ring
    · rfl
  simp_rw [hw]
  rw [Finset.prod_ite]
  congr 2 <;> ext i <;> simp

theorem class_complement {A : Type} (C : Finset A) (Y : A → ι → K[X])
    (hY : ∀ a ∈ C, ∀ i, (Y a i).Monic)
    {H : Finset ι} (hsq : ∀ a ∈ C, ∀ i ∈ H, Squarefree (Y a i))
    {t : ι → ℕ} (ht : ∀ a ∈ C, ∀ i ∈ H, t i ≤ (Y a i).natDegree)
    {e : ℤ} (he : ∀ a ∈ C, (∏ i ∈ H, mobius (Y a i)) = e) :
    (∑ a ∈ C, profileB (Y a) (high (fun i => (Y a i).natDegree) H t)) =
      e * ∑ a ∈ C, profileB (Y a) t := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => by
    rw [profile_complement (hY a ha) (hsq a ha) (ht a ha), he a ha]

end CP20.Divisor
