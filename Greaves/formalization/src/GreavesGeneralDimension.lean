import GreavesMertensFirst

open Real Finset
open scoped BigOperators

namespace GreavesGeneral

/-- For positive real x, this is the set of primes strictly below x. -/
noncomputable def primesBefore (x : ℝ) : Finset ℕ :=
  Nat.primesLE (⌈x⌉₊ - 1)

noncomputable def primeLogWeight (p : ℕ) : ℝ := Real.log (p:ℝ) / ((p:ℝ)-1)

noncomputable def primeSumBefore (x : ℝ) : ℝ :=
  ∑ p ∈ primesBefore x, primeLogWeight p

theorem mem_primesBefore {x : ℝ} {p : ℕ} (hx : 0 < x) :
    p ∈ primesBefore x ↔ p.Prime ∧ (p:ℝ) < x := by
  have hc : 0 < ⌈x⌉₊ := by exact_mod_cast hx.trans_le (Nat.le_ceil x)
  rw [primesBefore, Nat.mem_primesLE]
  have hh : p ≤ ⌈x⌉₊ - 1 ↔ p < ⌈x⌉₊ := by omega
  rw [hh, Nat.lt_ceil]
  tauto

theorem primeSumBefore_estimate {x : ℝ} (hx : 2 ≤ x) :
    |primeSumBefore x - Real.log x| ≤
      GreavesMertens.mertensConstant + 4*Real.log 4 + Real.log 2 := by
  let n : ℕ := ⌈x⌉₊ - 1
  have hc : 2 ≤ ⌈x⌉₊ := by exact_mod_cast hx.trans (Nat.le_ceil x)
  have hn : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have hcasts : (⌈x⌉₊ : ℝ) = (n:ℝ)+1 := by
    exact_mod_cast (show ⌈x⌉₊ = n+1 by omega)
  have hnx : (n:ℝ) ≤ x := by
    have hle := Nat.ceil_lt_add_one hx0.le
    linarith
  have hxn : x ≤ 2*(n:ℝ) := by
    have hle := Nat.le_ceil x
    linarith
  have hlower : Real.log x - Real.log 2 ≤ Real.log (n:ℝ) := by
    have hh := Real.log_le_log hx0 hxn
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hnr.ne'] at hh
    linarith
  have hupper : Real.log (n:ℝ) ≤ Real.log x := Real.log_le_log hnr hnx
  have hM := GreavesMertens.mertens_first_nat hn
  have hnonneg : GreavesMertens.logPrimeSum (n:ℝ) ≤ primeSumBefore x := by
    rw [GreavesMertens.logPrimeSum, Nat.floor_natCast]
    change (∑ p ∈ Nat.primesLE n, Real.log (p:ℝ)/(p:ℝ)) ≤
      (∑ p ∈ Nat.primesLE n, Real.log (p:ℝ)/((p:ℝ)-1))
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) (by linarith) (by linarith)
  have hmain := GreavesMertens.log_prime_pred_sub_le n
  have hrewrite : (∑ p ∈ Nat.primesLE n, Real.log (p:ℝ)/(p:ℝ)) =
      GreavesMertens.logPrimeSum (n:ℝ) := by rw [GreavesMertens.logPrimeSum, Nat.floor_natCast]
  rw [hrewrite] at hmain
  change primeSumBefore x - GreavesMertens.logPrimeSum (n:ℝ) ≤ 4*Real.log 4 at hmain
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> unfold GreavesMertens.mertensConstant <;>
    linarith only [hlower,hupper,hM.1,hM.2,hnonneg,hmain,hlog4,hlog2]

noncomputable def dimensionBound : ℝ :=
  2*(GreavesMertens.mertensConstant + 4*Real.log 4 + Real.log 2) + 1

/-- For rho = 1, the actual half-open prime window in Greaves (3). -/
theorem dimensionOne_strict {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    -dimensionBound <
      (∑ p ∈ (primesBefore z).filter (fun p : ℕ => w ≤ (p:ℝ)), primeLogWeight p) -
        Real.log (z/w) ∧
      (∑ p ∈ (primesBefore z).filter (fun p : ℕ => w ≤ (p:ℝ)), primeLogWeight p) -
        Real.log (z/w) < dimensionBound := by
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hsub : primesBefore w ⊆ primesBefore z := fun p hp => by
    obtain ⟨hp₁,hp₂⟩ := (mem_primesBefore hw0).mp hp
    exact (mem_primesBefore hz0).mpr ⟨hp₁,hp₂.trans_le hwz⟩
  have hsets : (primesBefore z).filter (fun p : ℕ => w ≤ (p:ℝ)) =
      primesBefore z \ primesBefore w := by
    ext p
    rw [Finset.mem_filter, Finset.mem_sdiff, mem_primesBefore hw0, mem_primesBefore hz0]
    constructor
    · rintro ⟨ha,hlo⟩
      exact ⟨ha, fun hh => (not_lt_of_ge hlo) hh.2⟩
    · rintro ⟨ha,hn⟩
      exact ⟨ha, le_of_not_gt (fun hh => hn ⟨ha.1,hh⟩)⟩
  have hsplit := Finset.sum_sdiff (f := primeLogWeight) hsub
  change (∑ p ∈ primesBefore z \ primesBefore w, primeLogWeight p) + primeSumBefore w =
    primeSumBefore z at hsplit
  have hW := abs_le.mp (primeSumBefore_estimate hw)
  have hZ := abs_le.mp (primeSumBefore_estimate (hw.trans hwz))
  rw [hsets, Real.log_div hz0.ne' hw0.ne']
  unfold dimensionBound
  constructor <;> linarith only [hsplit,hW.1,hW.2,hZ.1,hZ.2]

noncomputable def dimensionBoundFromOne : ℝ := dimensionBound + Real.log 2

theorem dimensionOne_strict_from_one {w z : ℝ} (hw : 1 ≤ w) (hwz : w ≤ z) :
    -dimensionBoundFromOne <
      (∑ p ∈ (primesBefore z).filter (fun p : ℕ => w ≤ (p:ℝ)), primeLogWeight p) -
        Real.log (z/w) ∧
      (∑ p ∈ (primesBefore z).filter (fun p : ℕ => w ≤ (p:ℝ)), primeLogWeight p) -
        Real.log (z/w) < dimensionBoundFromOne := by
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := hw0.trans_le hwz
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hpos : 0 < dimensionBound := by
    unfold dimensionBound GreavesMertens.mertensConstant
    linarith
  by_cases hw2 : 2 ≤ w
  · have h := dimensionOne_strict hw2 hwz
    unfold dimensionBoundFromOne
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  by_cases hz2 : 2 ≤ z
  · have hsets : (primesBefore z).filter (fun p : ℕ => w ≤ (p:ℝ)) =
        (primesBefore z).filter (fun p : ℕ => 2 ≤ (p:ℝ)) := by
      ext p
      rw [Finset.mem_filter,Finset.mem_filter,mem_primesBefore hz0]
      constructor
      · intro h
        exact ⟨h.1,by exact_mod_cast h.1.1.two_le⟩
      · intro h
        exact ⟨h.1,(le_of_not_ge hw2).trans h.2⟩
    have hlo : 0 ≤ Real.log w := Real.log_nonneg hw
    have hhi : Real.log w ≤ Real.log 2 := Real.log_le_log hw0 (le_of_not_ge hw2)
    have h := dimensionOne_strict (w := 2) (by norm_num) hz2
    rw [Real.log_div hz0.ne' (by norm_num : (2:ℝ) ≠ 0)] at h
    rw [hsets, Real.log_div hz0.ne' hw0.ne']
    unfold dimensionBoundFromOne
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  · have hs : primesBefore z = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp₁,hp₂⟩ := (mem_primesBefore hz0).mp hp
      exact hz2 ((by exact_mod_cast hp₁.two_le : (2:ℝ) ≤ p).trans hp₂.le)
    have hc₁ : 1 ≤ z/w := (le_div_iff₀ hw0).mpr (by simpa using hwz)
    have hc₂ : z/w ≤ 2 := (div_le_iff₀ hw0).mpr (by linarith)
    have hl₁ := Real.log_nonneg hc₁
    have hl₂ := Real.log_le_log (by linarith : 0 < z/w) hc₂
    simp only [hs,Finset.filter_empty,Finset.sum_empty,zero_sub]
    unfold dimensionBoundFromOne
    exact ⟨by linarith,by linarith⟩

#print axioms mem_primesBefore
#print axioms primeSumBefore_estimate
#print axioms dimensionOne_strict
#print axioms dimensionOne_strict_from_one

end GreavesGeneral
