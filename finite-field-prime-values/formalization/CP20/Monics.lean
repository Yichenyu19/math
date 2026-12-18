import CP20.Opening

/-!
# Uniform monic divisor sums over a finite field

No geometric input is used. These counts include every leading-one
polynomial, not just the separable ones.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Divisor
variable {K : Type} [Field K]

theorem B_total {Y : K[X]} (hY : Y.Monic) (hn : 0 < Y.natDegree) :
    ∑ j ∈ Finset.range (Y.natDegree+1), B Y j = 0 := by
  have hr : ∀ S ∈ (primes Y).powerset, weight S ∈ Finset.range (Y.natDegree+1) := by
    intro S hs
    obtain ⟨_,hd,_,he,_⟩ := block_props hY (Finset.mem_powerset.mp hs)
    rw [Finset.mem_range, ← he]
    exact Nat.lt_succ_of_le (natDegree_le_of_dvd hd hY.ne_zero)
  have hsign := Finset.prod_one_add (f := fun _ : K[X] => (-1:ℤ)) (primes Y)
  simp only [Finset.prod_const] at hsign
  simp_rw [B_eq hY]
  rw [Finset.sum_fiberwise_of_maps_to hr, ← hsign]
  simp [zero_pow (Finset.card_pos.mpr (primes_nonempty hY hn)).ne']

def monicCoords (K : Type) [Field K] (n : ℕ) :
    (Fin n → K) ≃ {Y : K[X] // Y.Monic ∧ Y.natDegree = n} :=
  ((monicEquivDegreeLT n).trans (degreeLTEquiv K n).toEquiv).symm

variable [Fintype K]

def monics (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset K[X] :=
  Finset.univ.image (fun v => (monicCoords K n v).val)

theorem card_monics (K : Type) [Field K] [Fintype K] (n : ℕ) :
    (monics K n).card = Fintype.card K ^ n := by
  have hi : Function.Injective (fun v => (monicCoords K n v).val) :=
    fun _ _ he => (monicCoords K n).injective (Subtype.ext he)
  rw [monics,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fun,Fintype.card_fin]

theorem mem_monics {Y : K[X]} {n : ℕ} :
    Y ∈ monics K n ↔ Y.Monic ∧ Y.natDegree = n := by
  rw [monics,Finset.mem_image]
  constructor
  · rintro ⟨v,_,rfl⟩
    exact (monicCoords K n v).property
  · intro h
    exact ⟨(monicCoords K n).symm ⟨Y,h⟩,Finset.mem_univ _,by simp⟩

theorem card_multiples {M : K[X]} (hM : M.Monic) {n : ℕ} (h : M.natDegree ≤ n) :
    ((monics K n).filter fun Y => M ∣ Y).card = Fintype.card K ^ (n-M.natDegree) := by
  rw [← card_monics]
  symm
  refine Finset.card_bij (fun Q _ => M * Q) ?_ ?_ ?_
  · intro Q hQ
    obtain ⟨hm,hd⟩ := mem_monics.mp hQ
    exact Finset.mem_filter.mpr ⟨mem_monics.mpr ⟨hM.mul hm,
      by rw [hM.natDegree_mul hm,hd,Nat.add_sub_of_le h]⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => mul_left_cancel₀ hM.ne_zero he
  · intro Y hY
    obtain ⟨hy,Q,rfl⟩ := Finset.mem_filter.mp hY
    obtain ⟨hm,hd⟩ := mem_monics.mp hy
    have hQ := hM.of_mul_monic_left hm
    rw [hM.natDegree_mul hQ] at hd
    exact ⟨Q,mem_monics.mpr ⟨hQ,by omega⟩,rfl⟩

theorem B_monic_filter {Y : K[X]} (hY : Y.Monic) (j : ℕ) :
    B Y j = ∑ M ∈ monics K j, if M ∣ Y then mobius M else 0 := by
  rw [B,← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext M
  rw [Finset.mem_filter,Finset.mem_filter,mem_divisors hY,mem_monics]
  simp only [and_assoc,and_comm]

def muSum (K : Type) [Field K] [Fintype K] (j : ℕ) := ∑ M ∈ monics K j, mobius M

theorem B_sum (K : Type) [Field K] [Fintype K] {n j : ℕ} (hj : j ≤ n) :
    ∑ Y ∈ monics K n, B Y j = (Fintype.card K : ℤ) ^ (n-j) * muSum K j := by
  calc
    _ = ∑ Y ∈ monics K n, ∑ M ∈ monics K j, if M ∣ Y then mobius M else 0 :=
      Finset.sum_congr rfl (fun _ hy => B_monic_filter (mem_monics.mp hy).1 j)
    _ = _ := by
      rw [Finset.sum_comm,muSum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun M hM => ?_
      obtain ⟨hm,hd⟩ := mem_monics.mp hM
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
        card_multiples hm (hd ▸ hj),hd,Nat.cast_pow]

theorem convolution (K : Type) [Field K] [Fintype K] {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ Finset.range (n+1), (Fintype.card K : ℤ) ^ (n-j) * muSum K j = 0 := by
  have h0 : ∀ Y ∈ monics K n, ∑ j ∈ Finset.range (n+1), B Y j = 0 := by
    intro Y hy
    obtain ⟨hm,rfl⟩ := mem_monics.mp hy
    exact B_total hm hn
  have h := Finset.sum_eq_zero h0
  rw [Finset.sum_comm] at h
  exact (Finset.sum_congr rfl fun j hj => (B_sum K
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).symm).trans h

theorem muSum_zero (K : Type) [Field K] [Fintype K] : muSum K 0 = 1 := by
  have h : monics K 0 = {1} := by
    ext M
    rw [mem_monics,Finset.mem_singleton]
    constructor
    · exact fun h => h.1.natDegree_eq_zero.mp h.2
    · rintro rfl; simp
  rw [muSum,h,Finset.sum_singleton,mobius_unit isUnit_one]

theorem muSum_one (K : Type) [Field K] [Fintype K] : muSum K 1 = -(Fintype.card K:ℤ) := by
  have h := convolution K (n := 1) (by decide)
  rw [Finset.sum_range_succ,Finset.sum_range_one,muSum_zero] at h
  simp at h
  exact eq_neg_of_add_eq_zero_right h

theorem complete_cancellation (K : Type) [Field K] [Fintype K] {n : ℕ} (hn : 2 ≤ n) :
    muSum K n = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h := convolution K (n := k+1) (by omega)
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at h
  have h0 : ∑ j ∈ Finset.range (k+1), (Fintype.card K:ℤ)^(k+1-j)*muSum K j =
      (Fintype.card K:ℤ) * ∑ j ∈ Finset.range (k+1), (Fintype.card K:ℤ)^(k-j)*muSum K j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [show k+1-j = (k-j)+1 by omega,pow_succ',mul_assoc]
  rwa [h0,convolution K (by omega),mul_zero,zero_add] at h

theorem B_sum_zero (K : Type) [Field K] [Fintype K] {n j : ℕ} (h : 2 ≤ j) (hj : j ≤ n) :
    ∑ Y ∈ monics K n, B Y j = 0 := by
  rw [B_sum K hj,complete_cancellation K h,mul_zero]

end CP20.Divisor
