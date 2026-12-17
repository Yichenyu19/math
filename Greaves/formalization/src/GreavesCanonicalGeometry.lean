import GreavesCanonicalBases
import GreavesUniformTrueClassInterval

/-! The exact R37 rough domain and scale, with no abstract short-modulus
family or assumed class mass. -/
noncomputable section
namespace GreavesFinite
open Finset Filter Asymptotics GreavesReserves
open scoped BigOperators

def actualRoughPrimes (X : ℕ) (t : ℝ) : Finset ℕ :=
  GreavesMertens.roughPrimes (X : ℝ) t

def actualDst (X : ℕ) (ε : ℝ) : ℕ := ⌊(X : ℝ)^(1-ε)⌋₊

def actualRoughShort (X : ℕ) (t ε : ℝ) : Finset ℕ :=
  lowerRough (actualRoughPrimes X t) ∅ (actualDst X ε)

def actualRoughTop (X : ℕ) (t ε : ℝ) : Finset ℕ :=
  topRough (actualRoughPrimes X t) (actualDst X ε) X

theorem mem_actualRoughPrimes {X p : ℕ} {t : ℝ} :
    p ∈ actualRoughPrimes X t ↔ ⌊(X : ℝ)^t⌋₊ < p ∧ p ≤ X ∧ p.Prime := by
  have hx : 0 ≤ (X : ℝ) := by positivity
  unfold actualRoughPrimes GreavesMertens.roughPrimes
  rw [GreavesMertens.mem_primeBand (Real.rpow_nonneg hx _) hx,
    Nat.floor_lt (Real.rpow_nonneg hx _)]
  exact and_congr_right (fun _ => and_congr_left (fun _ => Nat.cast_le))

theorem actualRough_packet_iff {X d : ℕ} {t : ℝ} (hd : 0 < d) :
    Rough (actualRoughPrimes X t) d ↔ IntervalRoughPacket ⌊(X : ℝ)^t⌋₊ X d := by
  unfold Rough IntervalRoughPacket
  rw [Nat.squarefree_iff_prime_squarefree,and_comm]
  apply and_congr
  · constructor
    · intro h p hp hpd
      have hr := mem_actualRoughPrimes.mp <| h <| Nat.mem_primeFactors.mpr
        ⟨(native_prime_iff p).mpr hp,hpd,hd.ne'⟩
      exact ⟨hr.1,hr.2.1⟩
    · intro h p hp
      obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
      have hr := h p ((native_prime_iff p).mp hpp) hpd
      exact mem_actualRoughPrimes.mpr ⟨hr.1,hr.2,hpp⟩
  · exact ⟨fun h p hp => h p ((native_prime_iff p).mpr hp),fun h p hp => h p ((native_prime_iff p).mp hp)⟩

theorem actualRoughShort_props {X d : ℕ} {t ε : ℝ} (h : d ∈ actualRoughShort X t ε) :
    Squarefree d ∧ IntervalRoughPrimes ⌊(X : ℝ)^t⌋₊ d ∧ (d : ℝ) ≤ (X : ℝ)^(1-ε) := by
  obtain ⟨h0,hDst,hs,hP⟩ := mem_lowerRough.mp h
  refine ⟨hs,?_ ,(Nat.cast_le.mpr hDst).trans (Nat.floor_le (by positivity))⟩
  intro p hp hpd
  have hpp := Nat.mem_primeFactors.mpr ⟨(native_prime_iff p).mpr hp,hpd,h0.ne'⟩
  exact (mem_actualRoughPrimes.mp (mem_sdiff.mp (hP hpp)).1).1

theorem actualRoughTop_props {X r : ℕ} {t ε : ℝ} (h : r ∈ actualRoughTop X t ε) :
    GeometricTop (X : ℝ) t ε r := by
  obtain ⟨hD,hX,hs,hP⟩ := mem_topRough.mp h
  refine ⟨hs,?_,Nat.lt_of_floor_lt hD,by exact_mod_cast hX⟩
  intro p hp hpd
  exact (mem_actualRoughPrimes.mp (hP
    (Nat.mem_primeFactors.mpr ⟨(native_prime_iff p).mpr hp,hpd,hs.ne_zero⟩))).1

theorem selected_lower_mem_actual {X d : ℕ} {t ε : ℝ} {free : Finset ℕ}
    (h : d ∈ lowerRough (actualRoughPrimes X t) free (actualDst X ε)) :
    d ∈ actualRoughShort X t ε := by
  obtain ⟨h0,hD,hs,hP⟩ := mem_lowerRough.mp h
  exact mem_lowerRough.mpr ⟨h0,hD,hs,fun p hp => mem_sdiff.mpr ⟨(mem_sdiff.mp (hP hp)).1,notMem_empty _⟩⟩

theorem selected_free_mem_actual {X p : ℕ} {t ε : ℝ}
    (h : p ∈ actualRoughPrimes X t) (hD : p ≤ actualDst X ε) :
    p ∈ actualRoughShort X t ε := by
  have hp := (mem_actualRoughPrimes.mp h).2.2
  exact mem_lowerRough.mpr ⟨hp.pos,hD,hp.squarefree,by simpa [hp.primeFactors] using h⟩

theorem one_mem_actualRoughShort {X : ℕ} (hX : 1 ≤ X) {t ε : ℝ} (hε : ε ≤ 1) :
    1 ∈ actualRoughShort X t ε := by
  have h : (1 : ℝ) ≤ (X : ℝ)^(1-ε) :=
    Real.one_le_rpow (by exact_mod_cast hX) (by linarith)
  exact mem_lowerRough.mpr ⟨by decide,(Nat.le_floor (by exact_mod_cast h)),by simp [Rough]⟩

/-- The bottom cutoff divided by the true mass tends to zero uniformly
in u≤X^a. This is the R37 D*/T margin without a size assumption on T. -/
theorem actualDst_over_T_uniform (t a ε η : ℝ) (ht : 0 < t) (hgap : a < ε) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ (X u : ℕ), (X : ℝ) = x → 0 < u → (u : ℝ) ≤ x^a →
      (actualDst X ε : ℝ) ≤ η * classScale X u (GreavesMertens.smallPrimeProduct (x^t)) := by
  let A := lowerMertensFactor
  have hA : 0 < A := Real.exp_pos _
  have hc : 0 < η*A/t := by positivity
  have hLog := (isLittleO_log_rpow_atTop (sub_pos.mpr hgap)).bound hc
  filter_upwards [eventually_gt_atTop (1:ℝ), (tendsto_rpow_atTop ht).eventually_ge_atTop (2:ℝ),hLog]
    with x hx hxt hlog
  intro X u he hu huA
  have hx0 := zero_lt_one.trans hx
  have hlx := Real.log_pos hx
  have hlog' : Real.log x ≤ η*A/t*x^(ε-a) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hlx.le,abs_of_nonneg (Real.rpow_nonneg hx0.le _)] using hlog
  have hL : A/(t*Real.log x) ≤ GreavesMertens.smallPrimeProduct (x^t) :=
    (GreavesMertens.smallPrimeProduct_power hx hxt).1
  have hs : x^(a-ε) ≤ η*GreavesMertens.smallPrimeProduct (x^t) := calc
    _ = 1/x^(ε-a) := by rw [show a-ε = -(ε-a) by ring,Real.rpow_neg hx0.le,one_div]
    _ ≤ η*A/(t*Real.log x) := by
      apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hx0 _) (mul_pos ht hlx)).mpr
      simp only [one_mul]
      have h := mul_le_mul_of_nonneg_right hlog' ht.le
      simpa [mul_comm (Real.log x), div_mul_eq_mul_div,ht.ne'] using h
    _ ≤ _ := by simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hL hη.le
  have hU : 0 < (u : ℝ) := by exact_mod_cast hu
  have hp : x^(1-ε)*(u : ℝ) ≤ η*x*GreavesMertens.smallPrimeProduct (x^t) := calc
    _ ≤ x^(1-ε)*x^a := mul_le_mul_of_nonneg_left huA (by positivity)
    _ = x*x^(a-ε) := by
      rw [← Real.rpow_add hx0,show 1-ε+a=1+(a-ε) by ring,Real.rpow_add hx0,Real.rpow_one]
    _ ≤ _ := by simpa [mul_assoc,mul_left_comm] using mul_le_mul_of_nonneg_left hs hx0.le
  have hN : (actualDst X ε : ℝ) ≤ x^(1-ε) := by unfold actualDst; rw [he]; exact Nat.floor_le (by positivity)
  refine hN.trans ?_
  unfold classScale
  rw [he,← mul_div_assoc]
  exact (le_div_iff₀ hU).mpr (by simpa only [mul_assoc] using hp)

end GreavesFinite
#print axioms GreavesFinite.actualRough_packet_iff
#print axioms GreavesFinite.actualRoughShort_props
#print axioms GreavesFinite.actualRoughTop_props
#print axioms GreavesFinite.actualDst_over_T_uniform
