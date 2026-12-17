import GreavesPrimeBandProduct
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Compact-window weak convergence of finite positive atomic measures

Proved by a finite partition and uniform continuity; both the
approximating measures and coordinates may vary. No conclusion about
positive parts of limits of signed measures is used.
-/

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Nat.Prime Topology Interval

namespace GreavesMertens

noncomputable def atomBand {P : Type*} (S : Finset P) (x : P → ℝ) (l r : ℝ) : Finset P :=
  S.filter (fun p => l < x p ∧ x p ≤ r)

private theorem atomBand_split {P : Type*} (S : Finset P) (x : P → ℝ) (q : P → ℝ)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ p ∈ atomBand S x a b, q p) + (∑ p ∈ atomBand S x b c, q p) =
      ∑ p ∈ atomBand S x a c, q p := by
  classical
  have hd : Disjoint (atomBand S x a b) (atomBand S x b c) := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact not_lt_of_ge (Finset.mem_filter.mp hp).2.2 (Finset.mem_filter.mp hp').2.1
  rw [← Finset.sum_union hd]
  congr 1
  ext p
  simp only [Finset.mem_union,atomBand,Finset.mem_filter]
  constructor
  · rintro (⟨hp,h₁,h₂⟩ | ⟨hp,h₁,h₂⟩)
    · exact ⟨hp,h₁,h₂.trans hbc⟩
    · exact ⟨hp,hab.trans_lt h₁,h₂⟩
  · rintro ⟨hp,h₁,h₂⟩
    by_cases h : x p ≤ b
    · exact Or.inl ⟨hp,h₁,h⟩
    · exact Or.inr ⟨hp,lt_of_not_ge h,h₂⟩

private theorem atomBand_partition {P : Type*} (S : Finset P) (x : P → ℝ) (q : P → ℝ)
    (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ p ∈ atomBand S x (t i) (t (i+1)), q p) =
      ∑ p ∈ atomBand S x (t 0) (t n), q p := by
  induction n with
  | zero =>
    have h : atomBand S x (t 0) (t 0) = ∅ := by
      ext p
      simp only [atomBand,Finset.mem_filter,Finset.notMem_empty,iff_false]
      rintro ⟨_,h₁,h₂⟩
      exact (not_lt_of_ge h₂) h₁
    simp [h]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    exact atomBand_split S x q (ht (Nat.zero_le n)) (ht (Nat.le_succ n))

private theorem weighted_interval_integrable {a b l r : ℝ} (ha : 0 < a)
    (hal : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable (fun t => f t/t) volume l r := by
  apply ContinuousOn.intervalIntegrable_of_Icc hlr
  exact (hf.mono (Set.Icc_subset_Icc hal hrb)).div continuousOn_id
    (fun t ht => (ha.trans_le (hal.trans ht.1)).ne')

private theorem continuous_box_test_compare {a b l r τ : ℝ} (ha : 0 < a)
    (hal : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hosc : ∀ t ∈ Set.Icc l r, |f t-f l| ≤ τ) :
    |(∫ t in l..r, f t/t) - f l*log (r/l)| ≤ τ*log (r/l) := by
  have hl₀ := ha.trans_le hal
  have hr₀ := hl₀.trans_le hlr
  have hF := weighted_interval_integrable ha hal hlr hrb hf
  have hI : IntervalIntegrable (fun t : ℝ => 1/t) volume l r :=
    weighted_interval_integrable ha hal hlr hrb continuousOn_const
  have hd : IntervalIntegrable (fun t => (f t-f l)/t) volume l r := by
    simpa only [sub_div, mul_one_div] using hF.sub (hI.const_mul (f l))
  have hZ : (∫ t in l..r, (1:ℝ)/t) = log (r/l) := by
    simpa only [one_div] using integral_inv_of_pos hl₀ hr₀
  have heq : (∫ t in l..r, f t/t) - f l*log (r/l) =
      ∫ t in l..r, (f t-f l)/t := by
    simp_rw [sub_div]
    have he : IntervalIntegrable (fun t : ℝ => f l/t) volume l r := by
      simpa only [mul_one_div] using hI.const_mul (f l)
    rw [intervalIntegral.integral_sub hF he]
    rw [show (fun t : ℝ => f l/t) = (fun t : ℝ => f l*(1/t)) by funext t; rw [mul_one_div],
      intervalIntegral.integral_const_mul,hZ]
  rw [heq]
  calc
    _ ≤ ∫ t in l..r, |(f t-f l)/t| := intervalIntegral.abs_integral_le_integral_abs hlr
    _ ≤ ∫ t in l..r, τ*(1/t) := by
      apply intervalIntegral.integral_mono_on hlr hd.abs (hI.const_mul τ)
      intro t ht
      have ht₀ := hl₀.trans_le ht.1
      rw [abs_div,abs_of_pos ht₀,mul_one_div]
      exact div_le_div_of_nonneg_right (hosc t ht) ht₀.le
    _ = _ := by rw [intervalIntegral.integral_const_mul,hZ]

private theorem finite_box_test_compare {P : Type*} (S : Finset P) (x w : P → ℝ)
    (hw : ∀ p ∈ S, 0 ≤ w p) {l r τ : ℝ} (f : ℝ → ℝ)
    (hosc : ∀ t ∈ Set.Icc l r, |f t-f l| ≤ τ) :
    |(∑ p ∈ atomBand S x l r, w p * f (x p)) -
      f l * ∑ p ∈ atomBand S x l r, w p| ≤ τ * ∑ p ∈ atomBand S x l r, w p := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ atomBand S x l r, |w p*f (x p)-f l*w p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpS,hpl,hpr⟩ := Finset.mem_filter.mp hp
      rw [show w p*f (x p)-f l*w p = |w p| * (f (x p)-f l) by rw [abs_of_nonneg (hw p hpS)]; ring,
        abs_mul,abs_abs,abs_of_nonneg (hw p hpS),mul_comm τ]
      exact mul_le_mul_of_nonneg_left (hosc _ ⟨hpl.le,hpr⟩) (hw p hpS)

theorem atomBand_test_tendsto {ι P : Type*} {F : Filter ι} (S : ι → Finset P)
    (x w : ι → P → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hw : ∀ᶠ j in F, ∀ p ∈ S j, 0 ≤ w j p)
    (hbox : ∀ l r, a ≤ l → l ≤ r → r ≤ b →
      Tendsto (fun j => ∑ p ∈ atomBand (S j) (x j) l r, w j p) F (𝓝 (log (r/l))))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (fun j => ∑ p ∈ atomBand (S j) (x j) a b, w j p * f (x j p))
      F (𝓝 (∫ t in a..b, f t/t)) := by
  classical
  let L := log (b/a)
  have hL : 0 ≤ L := log_nonneg ((le_div_iff₀ ha).mpr (by simpa using hab))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let τ := ε/(4*(2*L+1))
  have ht₀ : 0 < τ := by positivity
  have hmod := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf)) τ ht₀
  obtain ⟨δ,hδ,hmod⟩ := hmod
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/δ)
  let N := n+1
  have hN₀ : (0:ℝ) < N := by exact_mod_cast Nat.succ_pos n
  let t (i : ℕ) := a+(b-a)*((i:ℝ)/N)
  have ht : Monotone t := by
    intro i k hik
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (show (i:ℝ) ≤ (k:ℝ) by exact_mod_cast hik) hN₀.le) (sub_nonneg.mpr hab))
  have ht0 : t 0 = a := by simp [t]
  have htN : t N = b := by
    simp only [t,div_self hN₀.ne',mul_one,add_sub_cancel]
  have hmesh : (b-a)/(N:ℝ) < δ := by
    apply (div_lt_iff₀ hN₀).mpr
    have hnn : ((n:ℝ)) < (N:ℝ) := by exact_mod_cast Nat.lt_succ_self n
    have hh := (div_lt_iff₀ hδ).mp (hn.trans hnn)
    linarith only [hh,mul_comm (N:ℝ) δ]
  have hstep (i : ℕ) : t (i+1)-t i = (b-a)/(N:ℝ) := by
    simp only [t,Nat.cast_add,Nat.cast_one]
    ring
  have hleft i : a ≤ t i := ht0 ▸ ht (Nat.zero_le i)
  have hright {i : ℕ} (hi : i < N) : t (i+1) ≤ b := htN ▸ ht (Nat.succ_le_of_lt hi)
  have hosc {i : ℕ} (hi : i < N) (z : ℝ) (hz : z ∈ Set.Icc (t i) (t (i+1))) :
      |f z-f (t i)| ≤ τ := by
    have hz₁ : z ∈ Set.Icc a b := ⟨(hleft i).trans hz.1,hz.2.trans (hright hi)⟩
    have hi₁ : t i ∈ Set.Icc a b := ⟨hleft i,(ht (Nat.le_succ i)).trans (hright hi)⟩
    have hd : dist z (t i) < δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
      linarith only [hz.2,hstep i,hmesh]
    simpa only [Real.dist_eq] using (hmod z hz₁ (t i) hi₁ hd).le
  let mass (j : ι) (i : ℕ) := ∑ p ∈ atomBand (S j) (x j) (t i) (t (i+1)), w j p
  let calcMass (i : ℕ) := log (t (i+1)/t i)
  have hmass (i : ℕ) (hi : i ∈ Finset.range N) : Tendsto (fun j => mass j i) F (𝓝 (calcMass i)) :=
    hbox _ _ (hleft i) (ht (Nat.le_succ i)) (hright (Finset.mem_range.mp hi))
  have hrealMass : ∑ i ∈ Finset.range N, calcMass i = L := by
    have hI i (hi : i < N) : IntervalIntegrable (fun z : ℝ => z⁻¹) volume (t i) (t (i+1)) := by
      simpa only [one_div] using weighted_interval_integrable ha (hleft i) (ht (Nat.le_succ i))
        (hright hi) (f:=fun _ => 1) continuousOn_const
    have hh := intervalIntegral.sum_integral_adjacent_intervals hI
    simp_rw [integral_inv_of_pos (ha.trans_le (hleft _)) (ha.trans_le (hleft _))] at hh
    rw [ht0,htN] at hh
    exact hh
  have hInt := intervalIntegral.sum_integral_adjacent_intervals
    (fun i (hi : i < N) => weighted_interval_integrable ha (hleft i) (ht (Nat.le_succ i)) (hright hi) hf)
  rw [ht0,htN] at hInt
  have hMassSum : Tendsto (fun j => ∑ i ∈ Finset.range N, mass j i) F (𝓝 L) := by
    rw [← hrealMass]
    exact tendsto_finsetSum _ hmass
  have hTestSum : Tendsto (fun j => ∑ i ∈ Finset.range N, f (t i)*mass j i)
      F (𝓝 (∑ i ∈ Finset.range N, f (t i)*calcMass i)) :=
    tendsto_finsetSum _ (fun i hi => (hmass i hi).const_mul _)
  filter_upwards [hw, hMassSum.eventually (gt_mem_nhds (show L<L+1 by linarith)),
    hTestSum.eventually (Metric.ball_mem_nhds _ (show 0 < ε/2 by positivity))] with j hwj hMj hTj
  have hAtom := atomBand_partition (S j) (x j) (fun p => w j p * f (x j p)) t ht N
  rw [ht0,htN] at hAtom
  have hA : |(∑ p ∈ atomBand (S j) (x j) a b, w j p * f (x j p))-
        ∑ i ∈ Finset.range N, f (t i)*mass j i| ≤ τ*(L+1) := by
    rw [← hAtom,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ Finset.range N, |(∑ p ∈ atomBand (S j) (x j) (t i) (t (i+1)),
            w j p*f (x j p))-f (t i)*mass j i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N, τ*mass j i := Finset.sum_le_sum fun i hi =>
        finite_box_test_compare (S j) (x j) (w j) hwj f (hosc (Finset.mem_range.mp hi))
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hMj.le ht₀.le
  have hB : |(∫ z in a..b, f z/z)-∑ i ∈ Finset.range N, f (t i)*calcMass i| ≤ τ*L := by
    rw [← hInt,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ Finset.range N, |(∫ z in t i..t (i+1), f z/z)-f (t i)*calcMass i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N, τ*calcMass i := Finset.sum_le_sum fun i hi =>
        continuous_box_test_compare ha (hleft i) (ht (Nat.le_succ i))
          (hright (Finset.mem_range.mp hi)) hf (hosc (Finset.mem_range.mp hi))
      _ = _ := by rw [← Finset.mul_sum,hrealMass]
  have hTj' : |(∑ i ∈ Finset.range N, f (t i)*mass j i) -
      ∑ i ∈ Finset.range N, f (t i)*calcMass i| < ε/2 := by
    simpa only [Metric.mem_ball,Real.dist_eq] using hTj
  rw [Real.dist_eq]
  have hbound : τ*(L+1)+τ*L = ε/4 := by
    dsimp [τ]
    field_simp [show 2*L+1 ≠ 0 by positivity]
    <;> ring
  have htot := abs_sub_le
    (∑ p ∈ atomBand (S j) (x j) a b, w j p * f (x j p))
    (∑ i ∈ Finset.range N, f (t i)*mass j i) (∫ z in a..b, f z/z)
  have hmid := abs_sub_le
    (∑ i ∈ Finset.range N, f (t i)*mass j i)
    (∑ i ∈ Finset.range N, f (t i)*calcMass i) (∫ z in a..b, f z/z)
  rw [abs_sub_comm (∑ i ∈ Finset.range N, f (t i)*calcMass i)] at hmid
  linarith only [hA,hB,hTj',hbound,htot,hmid,hε]

#print axioms atomBand_test_tendsto

end GreavesMertens

#print axioms GreavesMertens.atomBand_split

#print axioms GreavesMertens.atomBand_partition

#print axioms GreavesMertens.weighted_interval_integrable

#print axioms GreavesMertens.continuous_box_test_compare

#print axioms GreavesMertens.finite_box_test_compare
