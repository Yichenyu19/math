import GreavesStrictSplitTightness

/-! Pointwise finite averaging behind the R36 negative-correction estimate. -/

open Set Finset Real
open scoped BigOperators Nat.Prime

namespace GreavesMertens

noncomputable def posPart (x : ℝ) := max x 0
noncomputable def negPart (x : ℝ) := max (-x) 0

private theorem union_sum_bound {P : Type*} [DecidableEq P] (A B : Finset P) (θ : P → ℝ)
    (hθ : ∀ p ∈ B, 0 ≤ θ p) : (∑ p ∈ A ∪ B, θ p) ≤ (∑ p ∈ A, θ p)+(∑ p ∈ B, θ p) := by
  have hd : Disjoint A (B \ A) := Finset.disjoint_left.mpr fun p hp hpa => (Finset.mem_sdiff.mp hpa).2 hp
  have hu : A ∪ (B \ A) = A ∪ B := by ext p; simp
  rw [← hu,Finset.sum_union hd]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun p hp _ => hθ p hp))

private theorem mass_nonneg {P : Type*} (J : Finset P) (θ : P → ℝ) (hθ : ∀ q ∈ J, 0 ≤ θ q) :
    0 ≤ ∑ q ∈ J, θ q := Finset.sum_nonneg hθ

private theorem bad_weight_le_half {P : Type*} (J : Finset P) (θ f : P → ℝ)
    (hθ : ∀ q ∈ J, 0 ≤ θ q) (hf : ∀ q ∈ J, 0 ≤ f q)
    {a : ℝ} (ha : 0 < a) :
    let M := ∑ q ∈ J, θ q*f q
    (∑ q ∈ J.filter (fun q => 2/a*M < f q), θ q) ≤ a/2 := by
  classical
  let M := ∑ q ∈ J, θ q*f q
  let R := J.filter (fun q => 2/a*M < f q)
  change (∑ q ∈ R, θ q) ≤ a/2
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ hq => mul_nonneg (hθ _ hq) (hf _ hq)
  have hbound : ∑ q ∈ R, θ q*f q ≤ M :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ =>
      mul_nonneg (hθ _ hq) (hf _ hq)
  by_cases hM₀ : M = 0
  · have hzero : (∑ q ∈ R, θ q) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      obtain ⟨hqJ,hqf⟩ := Finset.mem_filter.mp hq
      have hh := Finset.single_le_sum (f:=fun q => θ q*f q)
        (fun _ hq => mul_nonneg (hθ _ hq) (hf _ hq)) hqJ
      rw [show (∑ q ∈ J, θ q*f q) = M from rfl,hM₀] at hh
      have hqf' : 0 < f q := by simpa only [hM₀,mul_zero] using hqf
      by_contra hn
      exact (not_lt_of_ge hh) (mul_pos ((hθ _ hqJ).lt_of_ne' hn) hqf')
    rw [hzero]
    positivity
  · have hK : 0 < 2/a*M := mul_pos (by positivity) (hM.lt_of_ne' hM₀)
    apply le_of_mul_le_mul_left ?_ hK
    have he : 2/a*M*(a/2)=M := by field_simp [ha.ne']
    rw [he,Finset.mul_sum]
    refine (Finset.sum_le_sum ?_).trans hbound
    intro q hq
    obtain ⟨hqJ,hqf⟩ := Finset.mem_filter.mp hq
    rw [mul_comm (2/a*M)]
    exact mul_le_mul_of_nonneg_left hqf.le (hθ _ hqJ)

theorem four_low_correction_choices {P : Type*} [DecidableEq P]
    (J : Finset P) (θ f : P → ℝ) (q : P)
    {a e : ℝ} (ha : 0 < a) (he : e ≤ a/16)
    (hθ : ∀ q ∈ J, 0 ≤ θ q ∧ θ q ≤ e) (hf : ∀ q ∈ J, 0 ≤ f q)
    (hmass : a ≤ ∑ q ∈ J, θ q) :
    ∃ K : Finset P, K ⊆ J ∧ q ∉ K ∧ K.card = 4 ∧
      ∑ z ∈ K, f z ≤ (8/a)*(∑ z ∈ J, θ z*f z) := by
  classical
  let M := ∑ p ∈ J, θ p*f p
  let Bad := J.filter (fun p => 2/a*M < f p)
  let G := (J.erase q).filter (fun p => f p ≤ 2/a*M)
  have hB : (∑ p ∈ Bad, θ p) ≤ a/2 := bad_weight_le_half J θ f (fun p hp => (hθ p hp).1) hf ha
  have hGJ : G ⊆ J := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hGmass : a/4 ≤ ∑ p ∈ G, θ p := by
    have hcut : J ⊆ (G ∪ Bad) ∪ (J ∩ {q}) := by
      intro p hp
      by_cases pq : p = q
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp,Finset.mem_singleton.mpr pq⟩)
      · apply Finset.mem_union_left
        by_cases hb : 2/a*M < f p
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,hb⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨pq,hp⟩,le_of_not_gt hb⟩)
    have hj₀ (p : P) (hp : p ∈ (G ∪ Bad) ∪ (J ∩ {q})) : 0 ≤ θ p := by
      rcases Finset.mem_union.mp hp with h|h
      · rcases Finset.mem_union.mp h with g|b
        · exact (hθ _ (hGJ g)).1
        · exact (hθ _ (Finset.mem_filter.mp b).1).1
      · exact (hθ _ (Finset.mem_inter.mp h).1).1
    have hh₀ := (Finset.sum_le_sum_of_subset_of_nonneg (f:=θ) hcut (fun p hp _ => hj₀ p hp))
    have hUnion : ∑ p ∈ (G ∪ Bad) ∪ (J ∩ {q}), θ p ≤
        (∑ p ∈ G, θ p)+(∑ p ∈ Bad, θ p)+(∑ p ∈ J ∩ {q}, θ p) := by
      have hul := union_sum_bound (G∪Bad) (J∩{q}) θ
        (fun p hp => hj₀ p (Finset.mem_union_right _ hp))
      have hur := union_sum_bound G Bad θ
        (fun p hp => hj₀ p (Finset.mem_union_left _ (Finset.mem_union_right _ hp)))
      linarith only [hul,hur]
    have hq : ∑ p ∈ J ∩ {q}, θ p ≤ a/16 := by
      by_cases hq : q ∈ J
      · have heq : J ∩ {q} = {q} := by ext p; simp [hq]
        rw [heq,Finset.sum_singleton]
        exact (hθ q hq).2.trans he
      · have heq : J ∩ {q} = ∅ := by ext p; simp [hq]
        rw [heq,Finset.sum_empty]
        positivity
    linarith only [hmass,hh₀,hUnion,hB,hq,ha]
  have hcard : 4 ≤ G.card := by
    by_contra nh
    have hc : G.card ≤ 3 := by omega
    have hm : (∑ p ∈ G, θ p) ≤ (G.card:ℝ)*(a/16) := by
      calc
        _ ≤ ∑ p ∈ G, a/16 := Finset.sum_le_sum fun p hp => (hθ p (hGJ hp)).2.trans he
        _ = _ := by simp [nsmul_eq_mul]
    have hc' : (G.card:ℝ) ≤ 3 := by exact_mod_cast hc
    have hcm := mul_le_mul_of_nonneg_right hc' (show 0 ≤ a/16 by positivity)
    linarith only [hm,hGmass,hcm,ha]
  obtain ⟨K,hKG,hK₄⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨K,hKG.trans hGJ,fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hKG h)).1).1 rfl,hK₄,?_⟩
  calc
    _ ≤ ∑ _p ∈ K, 2/a*M := Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp (hKG hp)).2
    _ = _ := by simp [nsmul_eq_mul,hK₄,M]; ring

/-- Exact, pointwise bound on the large-prime negative correction.
The two sign tests respectively come from adding q and four medium
large atoms, and from adding any m large atoms above the cutoff. -/
theorem negative_correction_mass_bound {P : Type*} [DecidableEq P]
    (L J Z : Finset P) (θ C : P → ℝ) (U : ℝ) (m : ℕ) {a e H z : ℝ}
    (hJ : J ⊆ L) (hZ : Z ⊆ L) (ha : 0 < a) (he : 0 ≤ e) (hea : e ≤ a/16)
    (hm : 0 < m) (hθ : ∀ q ∈ L, 0 ≤ θ q ∧ θ q ≤ e)
    (hJmass : a ≤ ∑ q ∈ J, θ q) (hMass : (∑ q ∈ L, θ q) ≤ H)
    (hZmass : (∑ q ∈ Z, θ q) ≤ z)
    (hFour : ∀ q ∈ L, ∀ K ⊆ J, q ∉ K → K.card = 4 → U ≤ C q+∑ p ∈ K, C p)
    (hMany : ∀ K ⊆ L \ Z, K.card = m → U ≤ ∑ p ∈ K, C p) :
    (∑ q ∈ L, θ q*negPart (C q)) ≤
      (H/(m:ℝ))*negPart U +
      (z+(m:ℝ)*e)*(negPart U+(8/a)*∑ p ∈ J, θ p*posPart (C p)) := by
  classical
  let A := negPart U+(8/a)*∑ p ∈ J, θ p*posPart (C p)
  let Bad := (L \ Z).filter (fun q => negPart U/(m:ℝ) < negPart (C q))
  let X := Z ∪ Bad
  let g := negPart U/(m:ℝ)
  have hm₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hg : 0 ≤ g := div_nonneg (le_max_right _ _) hm₀.le
  have hA : 0 ≤ A := add_nonneg (le_max_right _ _) (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun p hp => mul_nonneg (hθ p (hJ hp)).1 (le_max_right _ _)))
  have henv (q : P) (hq : q ∈ L) : negPart (C q) ≤ A := by
    obtain ⟨K,hK,hqK,hK₄,hKsum⟩ := four_low_correction_choices J θ (fun q => posPart (C q)) q ha hea
      (fun p hp => hθ p (hJ hp)) (fun _ _ => le_max_right _ _) hJmass
    have hu := hFour q hq K hK hqK hK₄
    have hpos : (∑ p ∈ K,C p) ≤ ∑ p ∈ K,posPart (C p) :=
      Finset.sum_le_sum fun _ _ => le_max_left _ _
    have hU : -U ≤ negPart U := le_max_left _ _
    apply max_le _ hA
    dsimp [A]
    linarith only [hu,hpos,hKsum,hU]
  have hBad : Bad.card < m := by
    by_contra hn
    have hc : m ≤ Bad.card := Nat.le_of_not_gt hn
    obtain ⟨K,hK,hKm⟩ := Finset.exists_subset_card_eq hc
    have hsubset : K ⊆ L \ Z := hK.trans (Finset.filter_subset _ _)
    have hs := hMany K hsubset hKm
    have hne : K.Nonempty := Finset.card_pos.mp (hKm ▸ hm)
    have hq (q : P) (hq : q ∈ K) : C q < -g := by
      have hh := (Finset.mem_filter.mp (hK hq)).2
      change g < max (-C q) 0 at hh
      have hh' := (lt_max_iff.mp hh).resolve_right (not_lt_of_ge hg)
      linarith only [hh']
    have hh : (∑ q ∈ K,C q) < ∑ _q ∈ K, -g :=
      Finset.sum_lt_sum_of_nonempty hne hq
    have hEq : ∑ _q ∈ K, -g = -(negPart U) := by
      simp only [Finset.sum_const,nsmul_eq_mul,hKm,g]
      field_simp [hm₀.ne']
    rw [hEq] at hh
    have hu : -U ≤ negPart U := le_max_left _ _
    linarith only [hs,hh,hu]
  have hX : X ⊆ L := Finset.union_subset hZ ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hXmass : (∑ q ∈ X, θ q) ≤ z+(m:ℝ)*e := by
    have hb : (∑ q ∈ Bad, θ q) ≤ (m:ℝ)*e := by
      calc
        _ ≤ ∑ _q ∈ Bad, e := Finset.sum_le_sum fun q hq =>
          (hθ q ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1)).2
        _ = (Bad.card:ℝ)*e := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (show (Bad.card:ℝ) ≤ (m:ℝ) by exact_mod_cast hBad.le) he
    have hUnion : ∑ q ∈ X, θ q ≤ (∑ q ∈ Z, θ q)+(∑ q ∈ Bad, θ q) :=
      union_sum_bound Z Bad θ (fun q hq => (hθ q (hX (Finset.mem_union_right _ hq))).1)
    linarith only [hUnion,hb,hZmass]
  have hcut q (hq : q ∈ L) (hqx : q ∉ X) : negPart (C q) ≤ g := by
    have hz := fun hz => hqx (Finset.mem_union_left _ hz)
    have hb : q ∉ Bad := fun hb => hqx (Finset.mem_union_right _ hb)
    apply le_of_not_gt
    intro hv
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hq,hz⟩,hv⟩)
  calc
    _ ≤ ∑ q ∈ L, θ q*(g + (if q ∈ X then A else 0)) := by
      apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (hθ q hq).1
      by_cases hqx : q ∈ X
      · rw [ite_eq_left hqx]
        exact (henv q hq).trans (le_add_of_nonneg_left hg)
      · rw [ite_eq_right hqx,add_zero]
        exact hcut q hq hqx
    _ = (∑ q ∈ L, θ q)*g+(∑ q ∈ X, θ q)*A := by
      have hsep : L.filter (fun q => q ∈ X) = X := by
        ext q
        exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨hX h,h⟩⟩
      simp_rw [mul_add,Finset.sum_add_distrib]
      rw [← Finset.sum_mul]
      congr 1
      simp_rw [mul_ite,mul_zero,← Finset.sum_filter,hsep,Finset.sum_mul]
    _ ≤ _ := by
      have h := add_le_add (mul_le_mul_of_nonneg_right hMass hg) (mul_le_mul_of_nonneg_right hXmass hA)
      simpa only [g,A,div_mul_eq_mul_div,mul_div_assoc] using h

#print axioms four_low_correction_choices
#print axioms negative_correction_mass_bound
end GreavesMertens

#print axioms GreavesMertens.union_sum_bound

#print axioms GreavesMertens.mass_nonneg

#print axioms GreavesMertens.bad_weight_le_half
