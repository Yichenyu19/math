import CP20.GaussSup

/-!
# Extracting any multivariate monomial by successive one-variable Gauss bounds
-/
noncomputable section
open Finset
open scoped Polynomial
namespace CP20.Tate
variable {K σ : Type} [NormedField K] {s : Finset (σ →₀ ℕ)}
variable {a : (σ →₀ ℕ) → K} {b : ℝ}

def monValue (x : σ → K) (m : σ →₀ ℕ) : K :=
  ∏ i ∈ m.support, x i ^ m i

def GridBound (a : (σ →₀ ℕ) → K) (s : Finset (σ →₀ ℕ)) (b : ℝ) : Prop :=
  ∀ x : σ → K, (∀ i, ‖x i‖ ≤ 1) → ‖∑ m ∈ s, a m * monValue x m‖ ≤ b

theorem mon_scale [DecidableEq σ] (x : σ → K) (m : σ →₀ ℕ) (i : σ) (t : K) :
    monValue (fun j => x j * if j = i then t else 1) m = monValue x m * t ^ m i := by
  have h (j : σ) : (if j = i then t else 1:K) ^ m j =
      if j = i then t ^ m j else 1 := by split <;> simp
  simp only [monValue,mul_pow,h,Finset.prod_mul_distrib,Finset.prod_ite_eq']
  split
  · rfl
  next hn => rw [Finsupp.notMem_support_iff.mp hn,pow_zero]

variable [IsUltrametricDist K] [IsAlgClosed K] [CharP K 2]

theorem GridBound.restrict (h : GridBound a s b) (i : σ) (j : ℕ) :
    GridBound a (s.filter fun m => j = m i) b := by
  classical
  intro x hx
  let P : K[X] := ∑ m ∈ s, Polynomial.C (a m * monValue x m) * Polynomial.X^(m i)
  have hh : ∀ t : K, ‖t‖ ≤ 1 → ‖P.eval t‖ ≤ b := by
    intro t ht
    have hy (k : σ) : ‖x k * (if k = i then t else 1)‖ ≤ 1 := by
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hx k)).trans ?_
      split
      · exact ht
      exact norm_one.le
    have hu := h _ hy
    simp only [P,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,mul_assoc]
    simp only [mon_scale] at hu
    exact hu
  have hp := gauss_bound hh j
  rw [Polynomial.coeff_coe,show P = _ from rfl,Polynomial.finsetSum_coeff] at hp
  simp only [Polynomial.coeff_C_mul_X_pow] at hp
  rwa [Finset.sum_filter]

theorem GridBound.select (h : GridBound a s b) (d : σ →₀ ℕ) (D : Finset σ) :
    GridBound a (s.filter fun m => ∀ i ∈ D, d i = m i) b := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa using h
  | @insert i D hi ih =>
    have hh := ih.restrict i (d i)
    rw [filter_filter] at hh
    simpa only [Finset.forall_mem_insert,and_comm] using hh

theorem GridBound.point (h : GridBound a s b) {d : σ →₀ ℕ} (hd : d ∈ s) : ‖a d‖ ≤ b := by
  classical
  let D := s.biUnion (fun m => m.support)
  have hi (m : σ →₀ ℕ) (hm : m ∈ s) (i : σ) (hn : i ∉ D) : m i = 0 :=
    Finsupp.notMem_support_iff.mp (fun h' => hn (mem_biUnion.mpr ⟨m,hm,h'⟩))
  have he : (s.filter fun m => ∀ i ∈ D, d i = m i) = {d} := by
    ext m
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hm,hc⟩
      ext i
      by_cases hn : i ∈ D
      · exact (hc i hn).symm
      rw [hi m hm i hn,hi d hd i hn]
    rintro rfl
    exact ⟨hd,fun _ _ => rfl⟩
  have hh := h.select d D (fun _ => (1:K)) (fun _ => norm_one.le)
  rw [he,sum_singleton] at hh
  simpa [monValue] using hh

end CP20.Tate
