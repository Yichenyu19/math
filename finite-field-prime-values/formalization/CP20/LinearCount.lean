import CP20.PrimeMass

/-!
# A uniform prime-counting consequence in the affine-linear case

A nonasymptotic two-sided error bound valid for every finite field,
every prescribed nonzero leading coefficient, and all n>deg b.
This section does not rely on Proposition 3.1 for nonlinear forms.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Divisor
variable {K : Type} [Field K] [Fintype K]

theorem proper_power_mass (K : Type) [Field K] [Fintype K] (n : ℕ) :
    ∑ Y ∈ monics K n with ¬Irreducible Y, mangoldt Y ≤ 2 * Fintype.card K ^ (n/2) := by
  let T := (monics K n).filter fun Y => ¬Irreducible Y
  let S := T.filter fun Y => mangoldt Y ≠ 0
  have hs : ∑ Y ∈ S, mangoldt Y = ∑ Y ∈ T, mangoldt Y := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro Y hY h
    exact by_contra fun hn => h (Finset.mem_filter.mpr ⟨hY,hn⟩)
  have H : ∀ Y ∈ S, ∃ P : K[X], P.Monic ∧ Irreducible P ∧ P.natDegree ≤ n/2 ∧
      mangoldt Y = mangoldt P ∧ Y = P ^ (n / P.natDegree) := by
    intro Y hY
    obtain ⟨ht,hp⟩ := Finset.mem_filter.mp hY
    obtain ⟨hm,hi⟩ := Finset.mem_filter.mp ht
    obtain ⟨hy,hd⟩ := mem_monics.mp hm
    simpa [hd] using base_of_power hy hi hp
  choose! g hg using H
  have hi : Set.InjOn g ↑S := by
    intro Y hy Z hz he
    exact (hg Y hy).2.2.2.2.trans (by rw [he]; exact (hg Z hz).2.2.2.2.symm)
  have hsub : S.image g ⊆ (Finset.range (n/2+1)).biUnion (monics K) := by
    intro P hP
    obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hm,_,hle,_,_⟩ := hg Y hy
    exact Finset.mem_biUnion.mpr ⟨(g Y).natDegree, Finset.mem_range.mpr
      (Nat.lt_succ_of_le hle),mem_monics.mpr ⟨hm,rfl⟩⟩
  calc
    _ = ∑ P ∈ S.image g, mangoldt P := by
      rw [Finset.sum_image hi, ← hs]
      exact Finset.sum_congr rfl fun Y h => (hg Y h).2.2.2.1
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => Nat.zero_le _)).trans (small_total K _)

def primeCount (K : Type) [Field K] [Fintype K] (n : ℕ) : ℕ :=
  ((monics K n).filter Irreducible).card

theorem prime_count_mass (K : Type) [Field K] [Fintype K] {n : ℕ} (hn : 0 < n) :
    n*primeCount K n + ∑ Y ∈ monics K n with ¬Irreducible Y, mangoldt Y = Fintype.card K ^ n := by
  have he : ∑ Y ∈ monics K n with Irreducible Y, mangoldt Y = n*primeCount K n := by
    rw [primeCount,mul_comm,← smul_eq_mul,← Finset.sum_const]
    refine Finset.sum_congr rfl fun Y hY => ?_
    obtain ⟨hy,hi⟩ := Finset.mem_filter.mp hY
    obtain ⟨hm,hd⟩ := mem_monics.mp hy
    rw [mangoldt_prime hm hi,hd]
  rw [← he,Finset.sum_filter_add_sum_filter_not,total_mass K hn]

def affinePrimeCount (γ a : K) (b : K[X]) (n : ℕ) : ℕ :=
  ((prescribed γ n).filter fun F => Irreducible (affine a b F)).card

theorem affine_count_eq {n : ℕ} {γ a : K} (hγ : γ ≠ 0) (ha : a ≠ 0)
    {b : K[X]} (hb : b.natDegree < n) :
    affinePrimeCount γ a b n = primeCount K n := by
  have h := affine_sum hγ ha hb (fun P => if Irreducible P then (1:ℕ) else 0)
  simp_rw [fun F => (affine_associated hγ ha b F).irreducible_iff] at h
  rw [← Finset.sum_filter,← Finset.sum_filter] at h
  simpa [affinePrimeCount,primeCount] using h

theorem affine_uniform {n : ℕ} {γ a : K} (hγ : γ ≠ 0) (ha : a ≠ 0)
    {b : K[X]} (hb : b.natDegree < n) :
    n * affinePrimeCount γ a b n ≤ Fintype.card K ^ n ∧
    Fintype.card K ^ n ≤ n * affinePrimeCount γ a b n + 2 * Fintype.card K ^ (n/2) := by
  have hn : 0 < n := by omega
  rw [affine_count_eq hγ ha hb]
  have := proper_power_mass K n
  have := prime_count_mass K hn
  omega

theorem affine_prime_bound {n : ℕ} {γ a : K} (hγ : γ ≠ 0) (ha : a ≠ 0)
    {b : K[X]} (hb : b.natDegree < n) :
    |(affinePrimeCount γ a b n:ℚ) - (Fintype.card K:ℚ)^n / n| ≤
      2 * (Fintype.card K:ℚ)^(n/2) / n := by
  obtain ⟨hle,hge⟩ := affine_uniform hγ ha hb
  have hn : 0 < (n:ℚ) := Nat.cast_pos.mpr (show 0 < n by omega)
  have hi : (affinePrimeCount γ a b n:ℚ) ≤ (Fintype.card K:ℚ)^n / n := by
    rw [le_div_iff₀ hn,mul_comm]
    exact_mod_cast hle
  rw [abs_of_nonpos (sub_nonpos.mpr hi),neg_sub,sub_le_iff_le_add,
    div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne',add_comm,
    mul_comm (affinePrimeCount γ a b n:ℚ)]
  exact_mod_cast hge

end CP20.Divisor
