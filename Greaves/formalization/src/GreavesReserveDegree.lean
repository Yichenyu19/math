import GreavesGlobalDegree
import GreavesReserves

/-! Convert the verified reserve output into the lower edge-count bound
and package the dependent global incidence calculation. -/
noncomputable section
open scoped BigOperators
open Finset
open GreavesLabels

namespace GreavesReserves

theorem reserve_slot_total_lower {τ : Type*} [Fintype τ]
    (S H : Finset ℕ) (ξ M : ℕ → ℕ) (K : ℕ)
    (m : τ → ℕ) (k : NewRows S H ξ M → ℕ) (P E : ℝ)
    (h1 : 1 ∈ S) (hK : 1 ≤ K) (hE : E ≤ P/2)
    (hξ : |(ξ 1 : ℝ)-P| ≤ E)
    (hKS : ∀ a : Copies S ξ, k (.inl a) = K ∨ k (.inl a) = K+1)
    (hTot : (∑ i, k i) = ∑ p, m p) :
    P/2 ≤ ((∑ p, m p : ℕ) : ℝ) := by
  classical
  have hU : ξ 1 ≤ Fintype.card (Copies S ξ) := by
    rw [card_copies]
    exact single_le_sum (fun a _ => Nat.zero_le (ξ a)) h1
  have hslots : K * ξ 1 ≤ ∑ p, m p := by
    rw [← hTot, Fintype.sum_sum_type]
    calc
      _ ≤ K * Fintype.card (Copies S ξ) := Nat.mul_le_mul_left _ hU
      _ = ∑ _ : Copies S ξ, K := by simp [mul_comm]
      _ ≤ (∑ i : Copies S ξ, k (.inl i)) := by
        apply sum_le_sum
        intro a _
        rcases hKS a with h | h <;> omega
      _ ≤ _ := Nat.le_add_right _ _
  have hKξ : ξ 1 ≤ K*ξ 1 := by simpa using Nat.mul_le_mul_right (ξ 1) hK
  have hh : (ξ 1 : ℝ) ≤ ((∑ p, m p : ℕ) : ℝ) := by exact_mod_cast hKξ.trans hslots
  have hξ' := (abs_le.mp hξ).1
  linarith

/-- Alternative directly from exact m=M-B and the already exposed
free-label errors in bulk_and_reserve_plans. Its original upper capacity
margin supplies the needed strict error bound, so the removed numerical
bottom error is not required. -/
theorem reserve_demand_total_lower {τ : Type*} [Fintype τ]
    (S : Finset ℕ) (M B : ℕ → ℕ) (val : τ ↪ ℕ) (m : τ → ℕ) (b : τ → ℝ)
    (Dst K : ℕ) (P C₂ E Cf bmin G : ℝ)
    (h1 : 1 ∈ S) (hP : 0 ≤ P) (hK : 1 ≤ K)
    (hval : ∀ p, 0 < val p ∧ val p ≤ Dst)
    (hC₂ : 0 ≤ C₂) (hE : 0 ≤ E) (hG : 0 ≤ G)
    (hb : ∀ p, bmin / (val p : ℝ) ≤ b p)
    (hrec : (∑ p : τ, (1 : ℝ) / (val p : ℝ)) ≤ Cf)
    (hsum : (∑ p, b p) = (K : ℝ) + 1/2)
    (hm : ∀ p, B (val p) + m p = M (val p))
    (hErr : ∀ p, |(((M (val p) : ℤ) - (B (val p) : ℤ) : ℤ) : ℝ) -
      reserveMass S P * b p| ≤ C₂ * (E / (val p : ℝ) + 1))
    (hroom : C₂*(E+(Dst : ℝ)) < reserveMass S P*bmin)
    (hmargin : G + C₂*(E*Cf+(Dst : ℝ)) < reserveMass S P/2) :
    P/2 ≤ ((∑ p, m p : ℕ) : ℝ) := by
  classical
  have hUP := reserve_mass_ge_base S P h1 hP
  obtain ⟨n, hn, hsumerr⟩ := positive_free_demands val Dst K
    (fun p => (M (val p) : ℤ) - (B (val p) : ℤ)) b
    (reserveMass S P) C₂ E Cf bmin hval (hP.trans hUP) hC₂ hE hb hrec hsum hErr hroom
  have he : m = n := by
    funext p
    have ha := (hn p).1
    have hb' := hm p
    omega
  subst n
  have habs := (abs_le.mp hsumerr).1
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hmul := mul_le_mul_of_nonneg_right hKR (hP.trans hUP)
  nlinarith only [habs, hUP, hG, hmargin, hmul, hP]

/-- Count global occurrences in dependent reserve classes by summing exact
base-value divisibility in each class. hHit follows for prime-factor sets
of positive bases, including the unit base, and no rounded weight enters. -/
theorem sigma_appear_eq_sum_base_hits {γ π : Type*} [Fintype γ] [DecidableEq π]
    {Row : γ → Type*} [∀ g, Fintype (Row g)]
    (base : (Σ g, Row g) → Finset π)
    (value : (g : γ) → Row g → ℕ) (val : π → ℕ) (p : π)
    (hHit : ∀ g (i : Row g), p ∈ base ⟨g,i⟩ ↔ val p ∣ value g i) :
    (appear base p).card = ∑ g, divisorCountOn (univ : Finset (Row g)) (value g) (val p) := by
  classical
  unfold appear divisorCountOn
  simp only [card_eq_sum_ones, sum_filter]
  rw [Fintype.sum_sigma]
  simp only [hHit]

#print axioms reserve_slot_total_lower
#print axioms reserve_demand_total_lower
#print axioms sigma_appear_eq_sum_base_hits


/-- Fully dependent adaptor to label_reserve_plans, in its notation. Only
the local reserve count equality/bounds, prime sizes, and the per-class
mass lower bound remain as inputs. The global degree hypotheses themselves
are not assumed. -/
theorem R37_dependent_label_budget (Bmax : ℕ) {t a ρ c : ℝ}
    (ht : 0 < t) (htmax : t ≤ 2/3) (ha : a < t/2) (hρ : 0 < ρ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in Filter.atTop,
    ∀ (beta tau U Y : ℕ) (tag : Bool) (classes : Finset ℕ)
      {π : Type*} [Fintype π] [DecidableEq π]
      (free : Finset π) (val : π ↪ ℕ)
      {Row : ↥classes → Type*} [∀ g, Fintype (Row g)]
      (m : ↥classes → ↥free → ℕ) (base : (Σ g, Row g) → Finset π)
      (value : (g : ↥classes) → Row g → ℕ) (V : ℝ),
      (∀ p ∈ free, 0 < val p ∧ (X : ℝ)^(1-t/2) ≤ (val p : ℝ)) →
      (∀ p, 0 < val p ∧ (X : ℝ)^t ≤ (val p : ℝ)) →
      (∀ g (p : ↥free), m g p ≤ GreavesFinite.actualClassM beta tau U X Y tag g.val (val p.val)) →
      (∀ g p, divisorCountOn univ (value g) (val p) ≤ GreavesFinite.actualClassM beta tau U X Y tag g.val (val p)) →
      (∀ g (i : Row g) p, p ∈ base ⟨g,i⟩ ↔ val p ∣ value g i) →
      (∀ g : ↥classes, 0 < g.val ∧ (g.val : ℝ) ≤ (X : ℝ)^a ∧
        ρ * ((X : ℝ)*V/g.val) / 2 ≤ (thresholdClassTotal free m g : ℝ)) →
      c / Real.log (X : ℝ) ≤ V →
      ∃ D M : ℕ, 1 ≤ M ∧ D ≤ M ∧
        (∀ p : ↥free, (∑ g, m g p) ≤ D) ∧
        (∀ p, (appear base p).card ≤ M) ∧
        ∀ g : ↥classes, 2*Bmax^2*D*M < thresholdClassTotal free m g := by
  classical
  filter_upwards [GreavesFinite.R37_original_class_switch_budget Bmax ht htmax ha hρ hc]
    with X hX
  intro beta tau U Y tag classes π _ _ free val Row _ m base value V hf hr hm hbase hHit hN hV
  let f : Finset ℕ := free.map val
  let r : Finset ℕ := (univ : Finset π).map val
  let W (u p : ℕ) : ℕ :=
    if hu : u ∈ classes then prescribedFreeCount val free m ⟨u,hu⟩ p else 0
  let Q (u p : ℕ) : ℕ :=
    if hu : u ∈ classes then
      if p ∈ r then divisorCountOn univ (value ⟨u,hu⟩) p else 0
    else 0
  let N (u : ℕ) : ℕ := if hu : u ∈ classes then thresholdClassTotal free m ⟨u,hu⟩ else 0
  have hw (p : ↥free) (g : ↥classes) : W g.val (val p.val) = m g p := by
    simp only [W, dite_eq_left g.property, prescribedFreeCount]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q hq hne
      have hn : val q.val ≠ val p.val := fun h => hne (Subtype.ext (val.injective h))
      simp [hn]
    · simp
  have hrmem (p : π) : val p ∈ r := mem_map.mpr ⟨p,mem_univ p,rfl⟩
  have hq (p : π) (g : ↥classes) : Q g.val (val p) = divisorCountOn univ (value g) (val p) := by
    simp [Q, g.property, hrmem]
  have hn (g : ↥classes) : N g.val = thresholdClassTotal free m g := by
    simp [N, g.property]
  obtain ⟨D,M,hM,hDM,hDW,hMQ,hNW⟩ := hX beta tau U Y tag classes f r W Q N V
    (fun p hp => by
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      exact hf q hq)
    (fun p hp => by
      obtain ⟨q,_,rfl⟩ := mem_map.mp hp
      exact hr q)
    (fun u hu p hp => by
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      rw [hw ⟨q,hq⟩ ⟨u,hu⟩]
      exact hm ⟨u,hu⟩ ⟨q,hq⟩)
    (fun u hu p hp => by
      obtain ⟨q,_,rfl⟩ := mem_map.mp hp
      rw [hq q ⟨u,hu⟩]
      exact hbase ⟨u,hu⟩ q)
    (fun p hp u hu => by simp [Q, hu, hp])
    (fun u hu => by simpa only [hn ⟨u,hu⟩] using hN ⟨u,hu⟩)
    hV
  refine ⟨D,M,hM,hDM,?_,?_,?_⟩
  · intro p
    have hmem : val p.val ∈ f := mem_map.mpr ⟨p.val,p.property,rfl⟩
    have hh := hDW (val p.val) hmem
    rw [← Finset.sum_coe_sort classes (fun u => W u (val p.val))] at hh
    simpa only [hw] using hh
  · intro p
    have hh := hMQ (val p)
    rw [← Finset.sum_coe_sort classes (fun u => Q u (val p))] at hh
    simp_rw [hq] at hh
    rw [sigma_appear_eq_sum_base_hits base value val p (fun g i => hHit g i p)]
    exact hh
  · intro g
    exact hn g ▸ hNW g.val g.property

#print axioms R37_dependent_label_budget

end GreavesReserves
