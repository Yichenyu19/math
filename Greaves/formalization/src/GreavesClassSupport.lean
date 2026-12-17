import GreavesClassTotal

/-! Actual concentration family satisfies polynomial support once the
underlying upper and lower sieve coefficient arrays do. -/
noncomputable section
namespace GreavesFinite
open Finset
open scoped BigOperators

theorem plonk_pos_bound (A : Finset ι) (ix : ι → ℕ) (w : ι → ℝ) (U : ℕ)
    (h : ∀ a ∈ A, 0 < ix a ∧ ix a ≤ U) {n : ℕ} (hn : n ∈ (plonk A ix w).support) :
    0 < n ∧ n ≤ U := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (plonk_support A ix w hn)
  exact h a ha

theorem plonk_abs_bound (A : Finset ι) (ix : ι → ℕ) (w : ι → ℝ) (C : ℝ)
    (hI : Set.InjOn ix ↑A) (hC : 0 ≤ C) (h : ∀ a ∈ A, |w a| ≤ C) (n : ℕ) :
    |plonk A ix w n| ≤ C := by
  classical
  by_cases hn : n ∈ (plonk A ix w).support
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp (plonk_support A ix w hn)
    rw [plonk_apply_injOn A ix w hI ha]
    exact h a ha
  · simp [Finsupp.notMem_support_iff.mp hn,hC]

theorem squareCoeffs_pos_bound (cut X d : ℕ) (_hX : 0 < X)
    {n : ℕ} (hn : n ∈ (squareCoeffs cut X d).support) : 0 < n ∧ n ≤ X^2 := by
  classical
  unfold squareCoeffs at hn
  rw [Finsupp.mem_support_iff,Finsupp.add_apply] at hn
  by_cases h0 : n ∈ (plonk ((primeBand cut X).filter (fun p => p ∣ d)) id (fun _ => 1)).support
  · apply plonk_pos_bound _ _ _ _ _ h0
    intro a ha
    obtain ⟨_,haX,hap⟩ := mem_primeBand.mp (mem_filter.mp ha).1
    exact ⟨hap.pos,haX.trans (by nlinarith only [_hX])⟩
  · rw [Finsupp.notMem_support_iff.mp h0,zero_add] at hn
    apply plonk_pos_bound (primeBand cut X) (fun p => p*p) _ _ _
      (Finsupp.mem_support_iff.mpr hn)
    intro a ha
    obtain ⟨_,haX,hap⟩ := mem_primeBand.mp ha
    exact ⟨Nat.mul_pos hap.pos hap.pos, by simpa [pow_two] using Nat.mul_le_mul haX haX⟩

theorem squareCoeffs_abs_bound (cut X d n : ℕ) : |squareCoeffs cut X d n| ≤ 2 := by
  classical
  unfold squareCoeffs
  rw [Finsupp.add_apply]
  refine (abs_add_le _ _).trans ?_
  have h0 := plonk_abs_bound ((primeBand cut X).filter (fun p => p ∣ d)) id (fun _ => 1)
    1 (fun _ _ _ _ h => h) (by norm_num) (by simp) n
  have h1 := plonk_abs_bound (primeBand cut X) (fun p => p*p) (fun _ => 1)
    1 (by intro a _ b _ hab; nlinarith only [hab]) (by norm_num) (by simp) n
  linarith

theorem wallCoeffs_pos_bound (A top : Finset ℕ) (d X Z : ℕ) (w : ℕ → ℝ)
    (hd : 0 < d) (hA : ∀ a ∈ A, 0 < a ∧ a ≤ Z)
    (hTop : ∀ r ∈ top, 0 < r ∧ r ≤ X)
    {n : ℕ} (hn : n ∈ (wallCoeffs A top d w).support) : 0 < n ∧ n ≤ Z*X := by
  classical
  apply plonk_pos_bound (A ×ˢ topCofactors top d) (fun aj => aj.1*aj.2) (fun aj => w aj.1) _ _ hn
  rintro ⟨a,j⟩ hx
  obtain ⟨ha,hj⟩ := mem_product.mp hx
  obtain ⟨haj0,hajX⟩ := hTop (d*j) ((mem_topCofactors hd).mp hj)
  have hj0 : 0 < j := by
    by_contra! h
    have h' : j = 0 := by omega
    simp [h'] at haj0
  have hje : j ≤ d*j := Nat.le_of_dvd haj0 (Nat.dvd_mul_left j d)
  exact ⟨Nat.mul_pos (hA a ha).1 hj0,Nat.mul_le_mul (hA a ha).2 (hje.trans hajX)⟩

end GreavesFinite
#print axioms GreavesFinite.squareCoeffs_pos_bound
#print axioms GreavesFinite.squareCoeffs_abs_bound
#print axioms GreavesFinite.wallCoeffs_pos_bound
