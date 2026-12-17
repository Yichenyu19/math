import GreavesClassWall
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! Actual finitely supported divisor coefficients and their two evaluations. -/
noncomputable section
namespace GreavesFinite
open Finset
open scoped BigOperators

abbrev TestCoeffs := ℕ →₀ ℝ

def plonk (A : Finset ι) (place : ι → ℕ) (weight : ι → ℝ) : TestCoeffs :=
  ∑ a ∈ A, Finsupp.single (place a) (weight a)

def weightEval (cfs : TestCoeffs) (f : ℕ → ℝ) : ℝ :=
  cfs.sum (fun a c => c*f a)

def divisorTest (cfs : TestCoeffs) (v : ℕ) : ℝ :=
  weightEval cfs (fun a => oneIf (a ∣ v))

def testMean (cfs : TestCoeffs) : ℝ :=
  weightEval cfs (fun a => (1 : ℝ)/(a : ℝ))

theorem weightEval_plonk (A : Finset ι) (ix : ι → ℕ) (w : ι → ℝ) (f : ℕ → ℝ) :
    weightEval (plonk A ix w) f = ∑ a ∈ A, w a * f (ix a) := by
  unfold weightEval plonk
  rw [← Finsupp.sum_finsetSum_index (h_zero := fun _ => zero_mul _)
    (h_add := fun _ _ _ => add_mul _ _ _)]
  apply sum_congr rfl
  intro a ha
  exact Finsupp.sum_single_index (zero_mul _)

theorem weightEval_add (cfs μs : TestCoeffs) (f : ℕ → ℝ) :
    weightEval (cfs+μs) f = weightEval cfs f + weightEval μs f := by
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem plonk_apply_injOn (A : Finset ι) (ix : ι → ℕ) (w : ι → ℝ)
    (hi : Set.InjOn ix ↑A) {a : ι} (ha : a ∈ A) : plonk A ix w (ix a) = w a := by
  classical
  rw [plonk,Finsupp.finsetSum_apply,Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    rw [Finsupp.single_eq_of_ne (fun h => hba (hi hb ha h.symm))]
  · exact fun h => False.elim (h ha)

theorem plonk_support (A : Finset ι) (ix : ι → ℕ) (w : ι → ℝ) :
    (plonk A ix w).support ⊆ A.image ix := by
  classical
  intro n hn
  by_contra h
  have hfalse : (plonk A ix w) n = 0 := by
    rw [plonk,Finsupp.finsetSum_apply]
    apply sum_eq_zero
    intro a ha
    rw [Finsupp.single_eq_of_ne (fun he => h (mem_image.mpr ⟨a,ha,he.symm⟩))]
  exact Finsupp.notMem_support_iff.mpr hfalse hn

def squareCoeffs (cut X d : ℕ) : TestCoeffs := by
  classical
  exact plonk ((primeBand cut X).filter (fun p => p ∣ d)) id (fun _ => 1) +
    plonk (primeBand cut X) (fun p => p*p) (fun _ => 1)

theorem divisorTest_squareCoeffs (cut X d v : ℕ) :
    divisorTest (squareCoeffs cut X d) v = squareTest cut X d v := by
  simp [squareCoeffs,divisorTest,weightEval_add,weightEval_plonk,squareTest]

theorem testMean_squareCoeffs (cut X d : ℕ) :
    testMean (squareCoeffs cut X d) = squareTestMean cut X d := by
  simp [squareCoeffs,testMean,weightEval_add,weightEval_plonk,squareTestMean]

def wallCoeffs (A H : Finset ℕ) (d : ℕ) (w : ℕ → ℝ) : TestCoeffs :=
  plonk (A ×ˢ topCofactors H d) (fun aj => aj.1*aj.2) (fun aj => w aj.1)

theorem wall_index_injOn (A H : Finset ℕ) (cut d : ℕ)
    (hA0 : ∀ a ∈ A, 0 < a) (hA : ∀ a ∈ A, IntervalSmallPrimes cut a)
    (hH : ∀ r ∈ H, IntervalRoughPrimes cut r) (hd : 0 < d) :
    Set.InjOn (fun aj : ℕ × ℕ => aj.1*aj.2) ↑(A ×ˢ topCofactors H d) := by
  intro x hx y hy he
  obtain ⟨a,j⟩ := x
  obtain ⟨a',j'⟩ := y
  obtain ⟨ha,hj⟩ := mem_product.mp hx
  obtain ⟨ha',hj'⟩ := mem_product.mp hy
  have hjr : IntervalRoughPrimes cut j := fun p hp hpj =>
    hH _ ((mem_topCofactors hd).mp hj) p hp (dvd_mul_of_dvd_right hpj d)
  have hjr' : IntervalRoughPrimes cut j' := fun p hp hpj =>
    hH _ ((mem_topCofactors hd).mp hj') p hp (dvd_mul_of_dvd_right hpj d)
  obtain ⟨he1,he2⟩ := r05_cut_split_unique (hA0 a ha) (hA0 a' ha') rfl he
    (hA a ha) (hA a' ha') hjr hjr'
  exact Prod.ext he1 he2

theorem divisorTest_wallCoeffs (A H : Finset ℕ) (cut d : ℕ) (w : ℕ → ℝ)
    (hA0 : ∀ a ∈ A, 0 < a) (hA : ∀ a ∈ A, IntervalSmallPrimes cut a)
    (hH : ∀ r ∈ H, IntervalRoughPrimes cut r) (hd : 0 < d) (v : ℕ) :
    divisorTest (wallCoeffs A H d w) v = wallTest H d (divisorTest (plonk A id w)) v := by
  classical
  unfold divisorTest wallCoeffs wallTest wallMultiplicity
  dsimp only
  rw [weightEval_plonk,weightEval_plonk,Finset.sum_product,Finset.sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjr : IntervalRoughPrimes cut j := fun p hp hpj =>
    hH _ ((mem_topCofactors hd).mp hj) p hp (dvd_mul_of_dvd_right hpj d)
  have hc := interval_supports_coprime (Or.inl (hA0 a ha)) (hA a ha) hjr
  have he : a*j ∣ v ↔ a ∣ v ∧ j ∣ v := ⟨fun h =>
    ⟨(Nat.dvd_mul_right a j).trans h,(Nat.dvd_mul_left j a).trans h⟩,
    fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases h₁ : a ∣ v <;> by_cases h₂ : j ∣ v <;> simp [he,h₁,h₂]

theorem testMean_wallCoeffs (A H : Finset ℕ) (d : ℕ) (w : ℕ → ℝ) :
    testMean (wallCoeffs A H d w) = testMean (plonk A id w) *
      ∑ j ∈ topCofactors H d, (1 : ℝ)/(j : ℝ) := by
  unfold testMean wallCoeffs
  rw [weightEval_plonk,weightEval_plonk,Finset.sum_product,Finset.sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [one_div,Nat.cast_mul,mul_inv_rev,id_eq]
  ring

/-- A wall coefficient inherits the upper sieve coefficient unchanged,
not multiplied by the number of potential cofactors. -/
theorem wallCoeffs_bound (A H : Finset ℕ) (cut d : ℕ) (w : ℕ → ℝ) (CL : ℝ)
    (hA0 : ∀ a ∈ A, 0 < a) (hA : ∀ a ∈ A, IntervalSmallPrimes cut a)
    (hH : ∀ r ∈ H, IntervalRoughPrimes cut r) (hd : 0 < d)
    (hW : ∀ a ∈ A, |w a| ≤ CL) (hCL : 0 ≤ CL) (n : ℕ) :
    |wallCoeffs A H d w n| ≤ CL := by
  classical
  by_cases h : n ∈ (wallCoeffs A H d w).support
  · obtain ⟨⟨a,j⟩,haj,rfl⟩ := mem_image.mp (plonk_support
      (A ×ˢ topCofactors H d) (fun aj => aj.1*aj.2) (fun aj => w aj.1) h)
    exact ((congrArg abs (plonk_apply_injOn (A ×ˢ topCofactors H d)
      (fun aj => aj.1*aj.2) (fun aj => w aj.1)
      (wall_index_injOn A H cut d hA0 hA hH hd) haj)).trans_le (hW a (mem_product.mp haj).1))
  · simp [Finsupp.notMem_support_iff.mp h,hCL]

end GreavesFinite
#print axioms GreavesFinite.divisorTest_squareCoeffs
#print axioms GreavesFinite.divisorTest_wallCoeffs
#print axioms GreavesFinite.testMean_wallCoeffs
#print axioms GreavesFinite.wallCoeffs_bound
