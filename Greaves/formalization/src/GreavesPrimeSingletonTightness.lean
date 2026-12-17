import GreavesPrimeWeakConvergence
import GreavesSingletonTightness

/-! The actual prime averaging factor and resulting one-sided mass control. -/

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Nat.Prime Topology Interval

namespace GreavesMertens

noncomputable def largeSingletonAverage (D v : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ) : ℝ :=
  ∑ p ∈ primeBand (D^(1/2 : ℝ)) (D^(1-v)) \ (S ∪ E),
    θ p * localOddsProduct D (1-primePosition D p) (1/2) (S ∪ E) θ

theorem largeSingletonAverage_tendsto {ι : Type*} {F : Filter ι}
    (D h₀ : ι → ℝ) (S E : ι → Finset ℕ) (θ : ι → ℕ → ℝ)
    (hD : Tendsto D F atTop) {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/2)
    (hvalid : ∀ᶠ j in F, h₀ j ≤ v ∧ S j ⊆ Nat.primesLE ⌊D j ^ h₀ j⌋₊ ∧
      (∀ p ∈ E j, p.Prime) ∧ (∏ p ∈ E j, (p : ℝ)) ≤ D j^(4:ℝ) ∧
      ∀ p ∈ retainedPrimes (D j) (S j) (E j), 1/((p:ℝ)+1) ≤ θ j p ∧ θ j p ≤ 1/(p:ℝ)) :
    Tendsto (fun j => largeSingletonAverage (D j) v (S j) (E j) (θ j))
      F (𝓝 (∫ x in (1/2 : ℝ)..(1-v), (1/(2*(1-x)))/x)) := by
  let a : ℝ := 1/2
  let b : ℝ := 1-v
  let f (x : ℝ) := 1/(2*(1-x))
  let B (j : ι) := primeBand (D j^a) (D j^b) \ (S j ∪ E j)
  let g (j : ι) := ∑ p ∈ B j, θ j p*f (primePosition (D j) p)
  let L := log (b/a)
  have ha : 0 < a := by norm_num [a]
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hb : b ≤ 1 := by dsimp [b]; linarith
  have hL : 0 ≤ L := log_nonneg ((le_div_iff₀ ha).mpr (by simpa using hab))
  have hf : ContinuousOn f (Set.Icc a b) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hn : 2*(1-x) ≠ 0 := by linarith [show x ≤ 1-v from hx.2]
    unfold f
    fun_prop
  have hvalid' := hvalid.mono (fun j hj => And.intro (hj.1.trans hv' : h₀ j ≤ a) hj.2)
  have hT : Tendsto g F (𝓝 (∫ x in a..b, f x/x)) :=
    (retained_prime_atoms_test_tendsto D h₀ S E θ hD ha hab hb hvalid' hf).1
  have hM : Tendsto (fun j => ∑ p ∈ B j, θ j p) F (𝓝 L) := by
    have h := (retained_prime_atoms_test_tendsto D h₀ S E θ hD ha hab hb hvalid'
      (f:=fun _ => 1) continuousOn_const).1
    have hEq : (∫ x in a..b, (1:ℝ)/x) = L := by
      simpa only [L,one_div] using integral_inv_of_pos ha (ha.trans_le hab)
    simpa only [mul_one,hEq] using h
  have hdiff : Tendsto (fun j => largeSingletonAverage (D j) v (S j) (E j) (θ j)-g j) F (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := ε/(2*(L+1))
    have hδ : 0 < δ := by positivity
    filter_upwards [hvalid,hD.eventually (eventually_gt_atTop (1:ℝ)),
      hD.eventually (localOddsProduct_eventually hv hδ),
      hM.eventually (gt_mem_nhds (show L < L+1 by linarith))] with j hj hjD hjProduct hjM
    have hband : ∀ p ∈ B j, a < primePosition (D j) p ∧ primePosition (D j) p ≤ b ∧
        p ∈ retainedPrimes (D j) (S j) (E j) := by
      intro p hp
      change p ∈ primeBand (D j^a) (D j^b) \ (S j ∪ E j) at hp
      rw [← atomBand_retainedPrimes_eq hjD hb] at hp
      exact ⟨(Finset.mem_filter.mp hp).2.1,(Finset.mem_filter.mp hp).2.2,(Finset.mem_filter.mp hp).1⟩
    have hθ₀ (p : ℕ) (hp : p ∈ B j) : 0 ≤ θ j p :=
      (by positivity : 0 ≤ 1/((p:ℝ)+1)).trans (hj.2.2.2.2 p (hband p hp).2.2).1
    have hP (p : ℕ) (hp : p ∈ B j) :
        |localOddsProduct (D j) (1-primePosition (D j) p) (1/2) (S j ∪ E j) (θ j) -
          f (primePosition (D j) p)| ≤ δ := by
      let l := 1-primePosition (D j) p
      have h₁ : v ≤ l := by
        have hh := (hband p hp).2.1
        dsimp only [b] at hh
        dsimp [l]
        linarith
      have h₂ : l ≤ a := by
        have hh := (hband p hp).1
        dsimp only [a] at hh ⊢
        dsimp [l]
        linarith
      have hθ (q : ℕ) (hq : q ∈ primeBand (D j^l) (D j^a) \ (S j ∪ E j)) :
          1/((q:ℝ)+1) ≤ θ j q ∧ θ j q ≤ 1/(q:ℝ) := by
        rw [← atomBand_retainedPrimes_eq hjD (show a ≤ 1 by norm_num [a])] at hq
        exact hj.2.2.2.2 q (Finset.mem_filter.mp hq).1
      have h := hjProduct h₁ h₂ (show a ≤ 1 by norm_num [a]) hj.1 (S j) (E j) hj.2.1
        hj.2.2.1 hj.2.2.2.1 (θ j) hθ
      have he : a/l = f (primePosition (D j) p) := by
        have hn : l ≠ 0 := (hv.trans_le h₁).ne'
        change a/l = 1/(2*l)
        dsimp [a]
        field_simp [hn]
      rw [he] at h
      exact h.le
    rw [Real.dist_eq,sub_zero]
    change |(∑ p ∈ B j, θ j p*localOddsProduct (D j) (1-primePosition (D j) p) (1/2) (S j ∪ E j) (θ j))
      -(∑ p ∈ B j, θ j p * f (primePosition (D j) p))| < ε
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ p ∈ B j, |θ j p * (localOddsProduct (D j) (1-primePosition (D j) p) (1/2)
          (S j ∪ E j) (θ j)-f (primePosition (D j) p))| := by
        simp only [mul_sub]
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ B j, δ*θ j p := Finset.sum_le_sum fun p hp => by
        rw [abs_mul,abs_of_nonneg (hθ₀ p hp),mul_comm δ]
        exact mul_le_mul_of_nonneg_left (hP p hp) (hθ₀ p hp)
      _ ≤ ε/2 := by
        rw [← Finset.mul_sum]
        calc
          _ ≤ δ*(L+1) := mul_le_mul_of_nonneg_left hjM.le hδ.le
          _ = _ := by dsimp [δ]; field_simp [show L+1 ≠ 0 by positivity]
      _ < _ := by linarith
  have hfin := hdiff.add hT
  rw [zero_add] at hfin
  exact hfin.congr (fun j => sub_add_cancel _ _)

/-- Passing a one-sided budget to a lower-end tightness statement.
Mass is estimated before any signed weak limit is taken. -/
theorem singleton_mass_tight_of_budget {ι : Type*} {F : Filter ι}
    (m avg : ι → ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (havg : ∀ v, 0 < v → v ≤ 1/2 → Tendsto (fun j => avg j v) F
      (𝓝 (∫ x in (1/2 : ℝ)..(1-v), (1/(2*(1-x)))/x)))
    (hbud : ∀ v, 0 < v → v ≤ 1/2 → ∀ᶠ j in F, m j (v/2)*avg j v ≤ M) :
    ∀ ε > 0, ∃ u : ℝ, 0 < u ∧ u ≤ 1/4 ∧ ∀ᶠ j in F, m j u < ε := by
  intro ε hε
  have hbig := singleton_tightness_integral_eventually (M/ε)
  have hsmall : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v ∧ v < 1/2 := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨v,hvI,hv₀,hv₁⟩ := (hbig.and hsmall).exists
  have hv' := hv₁.le
  refine ⟨v/2,by positivity,by linarith,?_⟩
  filter_upwards [hbud v hv₀ hv', (havg v hv₀ hv').eventually (lt_mem_nhds hvI)] with j hj hj'
  have hA : 0 < avg j v := (div_nonneg hM hε.le).trans_lt hj'
  apply (lt_of_le_of_lt ((le_div_iff₀ hA).mpr hj))
  exact (div_lt_iff₀ hA).mpr (by
    have hh := (div_lt_iff₀ hε).mp hj'
    linarith only [hh,mul_comm ε (avg j v)])

#print axioms largeSingletonAverage_tendsto
#print axioms singleton_mass_tight_of_budget

end GreavesMertens
