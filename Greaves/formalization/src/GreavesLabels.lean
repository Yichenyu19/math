import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
Finite degree assignment for R37, labels.tex, first switching lemma.
The graph is presented as a natural matrix; simplicity is the bound m ≤ 1.
-/

namespace GreavesLabels

open Finset
open scoped BigOperators

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- The row and column marginals of an integral bipartite multigraph. -/
def HasDegrees (m : ι → τ → ℕ) (k : ι → ℕ) (q : τ → ℕ) : Prop :=
  (∀ i, ∑ p, m i p = k i) ∧ (∀ p, ∑ i, m i p = q p)

private theorem positive_entry {α : Type*} [Fintype α] (f : α → ℕ)
    (h : 0 < ∑ i, f i) : ∃ i, 0 < f i := by
  classical
  by_contra! hn
  have hzero : ∑ i, f i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hn i)
  omega

/-- Integral transportation with no individual edge caps: existence follows
just from equality between the two totals, even for empty vertex sets. -/
theorem multigraph_of_equal_totals (k : ι → ℕ) (q : τ → ℕ)
    (ht : ∑ i, k i = ∑ p, q p) :
    ∃ m : ι → τ → ℕ, HasDegrees m k q := by
  classical
  generalize he : (∑ i, k i) = N
  induction N using Nat.strong_induction_on generalizing k q with
  | h n ih =>
    by_cases hn : 0 < n
    · obtain ⟨i₀, hi⟩ := positive_entry k (he.symm ▸ hn)
      obtain ⟨p₀, hp⟩ := positive_entry q (ht ▸ (he.symm ▸ hn))
      let k' : ι → ℕ := fun i => if i = i₀ then k i - 1 else k i
      let q' : τ → ℕ := fun p => if p = p₀ then q p - 1 else q p
      have hk (i : ι) : k' i + (if i = i₀ then 1 else 0) = k i := by
        by_cases h : i = i₀
        · subst i
          simp [k']; omega
        · simp [k', h]
      have hq (p : τ) : q' p + (if p = p₀ then 1 else 0) = q p := by
        by_cases h : p = p₀
        · subst p
          simp [q']; omega
        · simp [q', h]
      have hK : (∑ i, k' i) + 1 = ∑ i, k i := by
        simpa [Finset.sum_add_distrib] using
          (Finset.sum_congr rfl fun i (_ : i ∈ (univ : Finset ι)) => hk i)
      have hQ : (∑ p, q' p) + 1 = ∑ p, q p := by
        simpa [Finset.sum_add_distrib] using
          (Finset.sum_congr rfl fun p (_ : p ∈ (univ : Finset τ)) => hq p)
      obtain ⟨m, hm⟩ := ih (∑ i, k' i) (by omega) k' q' (by omega) rfl
      let W : ι → τ → ℕ := fun i p => m i p + if i = i₀ ∧ p = p₀ then 1 else 0
      refine ⟨W, ?_, ?_⟩
      · intro i
        unfold W
        rw [Finset.sum_add_distrib, hm.1 i, ← hk i]
        by_cases hi' : i = i₀ <;> simp [hi']
      · intro p
        unfold W
        rw [Finset.sum_add_distrib, hm.2 p, ← hq p]
        by_cases hp' : p = p₀ <;> simp [hp']
    · have hk : ∀ i, k i = 0 := fun i => by
        have hle : k i ≤ ∑ j, k j := Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (mem_univ i)
        omega
      have hq : ∀ p, q p = 0 := fun p => by
        have hle : q p ≤ ∑ j, q j := Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (mem_univ p)
        omega
      exact ⟨fun _ _ => 0, fun i => by simp [hk i], fun p => by simp [hq p]⟩

private def excess (m : ι → τ → ℕ) : ℕ := ∑ i, ∑ p, (m i p - 1)

private def oneAt {α : Type*} [DecidableEq α] (a b : α) : ℤ :=
  if a = b then 1 else 0

/-- A rectangle switch does not change either marginal. It strictly decreases
the number of excess copies when a parallel edge is switched into empty cells. -/
private theorem lower_excess {m : ι → τ → ℕ} {k : ι → ℕ} {q : τ → ℕ}
    (hm : HasDegrees m k q) {i j : ι} {p r : τ}
    (h_ip : 1 < m i p) (h_jr : 0 < m j r) (h_ir : m i r = 0) (h_jp : m j p = 0) :
    ∃ m' : ι → τ → ℕ, HasDegrees m' k q ∧ excess m' < excess m := by
  classical
  have hij : i ≠ j := by
    intro h
    subst j
    omega
  have hpr : p ≠ r := by
    intro h
    subst r
    omega
  let z : ι → τ → ℤ := fun a b =>
    (m a b : ℤ) + (oneAt a i - oneAt a j) * (oneAt b r - oneAt b p)
  let m' : ι → τ → ℕ := fun a b => (z a b).toNat
  have hz (a : ι) (b : τ) : 0 ≤ z a b := by
    by_cases ha : a = i
    · subst a
      by_cases hb : b = p
      · subst b
        simp [z, oneAt, hij, hpr]
        omega
      · by_cases hc : b = r <;> simp [z, oneAt, hij, hpr.symm, hb, hc] <;> omega
    · by_cases hc : a = j
      · subst a
        by_cases hb : b = r
        · subst b
          simp [z, oneAt, hij.symm, hpr.symm]
          omega
        · by_cases hc : b = p <;> simp [z, oneAt, hij.symm, hpr, hb, hc] <;> omega
      · simp [z, oneAt, ha, hc]
  have hm' (a : ι) (b : τ) : (m' a b : ℤ) = z a b := Int.toNat_of_nonneg (hz a b)
  have hrows : ∀ a, (∑ b, m' a b) = k a := by
    intro a
    have hzero : ∑ b : τ, (oneAt b r - oneAt b p) = 0 := by
      simp [Finset.sum_sub_distrib, oneAt]
    apply Int.ofNat_inj.mp
    push_cast
    simp_rw [hm']
    unfold z
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero]
    exact_mod_cast hm.1 a
  have hcols : ∀ b, (∑ a, m' a b) = q b := by
    intro b
    have hzero : ∑ a : ι, (oneAt a i - oneAt a j) = 0 := by
      simp [Finset.sum_sub_distrib, oneAt]
    apply Int.ofNat_inj.mp
    push_cast
    simp_rw [hm']
    unfold z
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hzero, zero_mul, add_zero]
    exact_mod_cast hm.2 b
  have hdec (a : ι) (b : τ) : m' a b - 1 ≤ m a b - 1 := by
    have h := hm' a b
    dsimp [z] at h
    by_cases ha : a = i
    · subst a
      by_cases hb : b = p
      · subst b
        simp [oneAt, hij, hpr] at h
        omega
      · by_cases hc : b = r
        · subst b
          simp [oneAt, hij, hb, h_ir] at h
          omega
        · simp [oneAt, hij, hb, hc] at h
          omega
    · by_cases hc : a = j
      · subst a
        by_cases hb : b = r
        · subst b
          simp [oneAt, hij.symm, hpr.symm] at h
          omega
        · by_cases hc : b = p
          · subst b
            simp [oneAt, hij.symm, hb, h_jp] at h
            omega
          · simp [oneAt, hij.symm, hb, hc] at h
            omega
      · simp [oneAt, ha, hc] at h
        omega
  have hdec' : m' i p - 1 < m i p - 1 := by
    have h := hm' i p
    simp [z, oneAt, hij, hpr] at h
    omega
  refine ⟨m', ⟨hrows, hcols⟩, ?_⟩
  unfold excess
  apply Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun b _ => hdec a b)
  exact ⟨i, mem_univ i,
    Finset.sum_lt_sum (fun b _ => hdec i b) ⟨p, mem_univ p, hdec'⟩⟩

/-- A positive edge exists outside both forbidden neighborhoods as soon as
the total exceeds twice the product of the two maximum degrees. -/
private theorem candidate {m : ι → τ → ℕ} {k : ι → ℕ} {q : τ → ℕ}
    (hm : HasDegrees m k q) (K D : ℕ) (hk : ∀ i, k i ≤ K) (hq : ∀ p, q p ≤ D)
    (ht : 2 * K * D < ∑ i, k i) (i : ι) (p : τ) :
    ∃ j r, 0 < m j r ∧ m i r = 0 ∧ m j p = 0 := by
  classical
  by_contra! h
  let J : Finset ι := univ.filter (fun j => 0 < m j p)
  let P : Finset τ := univ.filter (fun r => 0 < m i r)
  have hJ : J.card ≤ D := by
    calc
      J.card = ∑ _j ∈ J, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ J, m j p :=
        Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
      _ ≤ ∑ j, m j p := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = q p := hm.2 p
      _ ≤ D := hq p
  have hP : P.card ≤ K := by
    calc
      P.card = ∑ _r ∈ P, (1 : ℕ) := by simp
      _ ≤ ∑ r ∈ P, m i r :=
        Finset.sum_le_sum (fun r hr => (Finset.mem_filter.mp hr).2)
      _ ≤ ∑ r, m i r := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = k i := hm.1 i
      _ ≤ K := hk i
  have hentry (j : ι) (r : τ) :
      m j r ≤ (if j ∈ J then m j r else 0) + (if r ∈ P then m j r else 0) := by
    by_cases hj : j ∈ J
    · by_cases hr : r ∈ P <;> simp [hj, hr]
    · by_cases hr : r ∈ P
      · simp [hj, hr]
      · have hj' : m j p = 0 := by simpa [J, Nat.pos_iff_ne_zero] using hj
        have hr' : m i r = 0 := by simpa [P, Nat.pos_iff_ne_zero] using hr
        have hz := h j r
        simp [hr', hj', hj, hr] at hz ⊢
        omega
  have hsum : (∑ j, k j) ≤ (∑ j ∈ J, k j) + (∑ r ∈ P, q r) := by
    calc
      (∑ j, k j) = ∑ j, ∑ r, m j r := Finset.sum_congr rfl (fun j _ => (hm.1 j).symm)
      _ ≤ ∑ j, ∑ r, ((if j ∈ J then m j r else 0) + (if r ∈ P then m j r else 0)) :=
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun r _ => hentry j r))
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · symm
          calc
            (∑ j ∈ J, k j) = ∑ j : ι, if j ∈ J then k j else 0 := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            _ = _ := by
              apply Finset.sum_congr rfl
              intro j _
              by_cases hj : j ∈ J
              · simpa [hj] using (hm.1 j).symm
              · simp [hj]
        · rw [Finset.sum_comm]
          symm
          calc
            (∑ r ∈ P, q r) = ∑ r : τ, if r ∈ P then q r else 0 := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            _ = _ := by
              apply Finset.sum_congr rfl
              intro r _
              by_cases hr : r ∈ P
              · simpa [hr] using (hm.2 r).symm
              · simp [hr]
  have hJs : (∑ j ∈ J, k j) ≤ J.card * K := by
    calc
      _ ≤ ∑ _j ∈ J, K := Finset.sum_le_sum (fun j _ => hk j)
      _ = _ := by simp
  have hPs : (∑ r ∈ P, q r) ≤ P.card * D := by
    calc
      _ ≤ ∑ _r ∈ P, D := Finset.sum_le_sum (fun r _ => hq r)
      _ = _ := by simp
  have hj' := hJs.trans (Nat.mul_le_mul_right K hJ)
  have hr' := hPs.trans (Nat.mul_le_mul_right D hP)
  have hh : (∑ i, k i) ≤ 2 * K * D := calc
    _ ≤ D * K + K * D := hsum.trans (Nat.add_le_add hj' hr')
    _ = _ := by ring
  exact (not_le_of_gt ht) hh

/-- The simple graph existence part of the switching lemma in R37. Under
N > 2KD an exact-degree bipartite graph exists, with no parallel edges. -/
theorem simple_of_equal_totals (k : ι → ℕ) (q : τ → ℕ) (K D : ℕ)
    (hK : ∀ i, k i ≤ K) (hD : ∀ p, q p ≤ D)
    (hEq : ∑ i, k i = ∑ p, q p) (hTot : 2 * K * D < ∑ i, k i) :
    ∃ m : ι → τ → ℕ, HasDegrees m k q ∧ ∀ i p, m i p ≤ 1 := by
  classical
  have hex : ∃ n : ℕ, ∃ m : ι → τ → ℕ, HasDegrees m k q ∧ excess m = n := by
    obtain ⟨m, hm⟩ := multigraph_of_equal_totals k q hEq
    exact ⟨excess m, m, hm, rfl⟩
  obtain ⟨m, hm, hmin⟩ := Nat.find_spec hex
  refine ⟨m, hm, ?_⟩
  intro i p
  by_contra! hp
  obtain ⟨j, r, hjr, hir, hjp⟩ := candidate hm K D hK hD hTot i p
  obtain ⟨m', hm', hlt⟩ := lower_excess hm hp hjr hir hjp
  have hj' := Nat.find_min' hex (show ∃ n : ι → τ → ℕ, HasDegrees n k q ∧ excess n = excess m' from
    ⟨m', hm', rfl⟩)
  omega

#print axioms multigraph_of_equal_totals
#print axioms simple_of_equal_totals

variable {γ : Type*} [DecidableEq γ] [DecidableEq τ]

private def rowClass (cls : ι → γ) (g : γ) : Finset ι :=
  univ.filter fun i => cls i = g

/-- Simultaneously select a simple graph in each nonempty class, with
every requested row and column degree. Empty classes require no N bound. -/
theorem simple_labels_in_classes (cls : ι → γ) (k : ι → ℕ) (q : γ → τ → ℕ)
    (K D : ℕ) (hK : ∀ i, k i ≤ K) (hD : ∀ g p, q g p ≤ D)
    (hEq : ∀ g, (∑ i ∈ (univ : Finset ι).filter (fun i => cls i = g), k i) = ∑ p, q g p)
    (hTot : ∀ g, 0 < (∑ p, q g p) → 2 * K * D < ∑ p, q g p) :
    ∃ A : ι → Finset τ, (∀ i, (A i).card = k i) ∧
      ∀ g p, ((univ : Finset ι).filter fun i => cls i = g ∧ p ∈ A i).card = q g p := by
  classical
  have hsum (g : γ) : (∑ i : ↥(rowClass cls g), k i.val) = ∑ p, q g p := by
    rw [Finset.sum_coe_sort]
    exact hEq g
  have he (g : γ) : ∃ m : ↥(rowClass cls g) → τ → ℕ,
      HasDegrees m (fun i => k i.val) (q g) ∧ ∀ i p, m i p ≤ 1 := by
    by_cases h : 0 < (∑ p, q g p)
    · exact simple_of_equal_totals (fun i : ↥(rowClass cls g) => k i.val) (q g)
        K D (fun i => hK i.val) (hD g) (hsum g) (by rw [hsum g]; exact hTot g h)
    · obtain ⟨m, hm⟩ := multigraph_of_equal_totals (fun i : ↥(rowClass cls g) => k i.val) (q g) (hsum g)
      refine ⟨m, hm, ?_⟩
      intro i p
      have hp : q g p ≤ ∑ r, q g r := single_le_sum (fun r _ => Nat.zero_le (q g r)) (mem_univ p)
      have hmp : m i p ≤ ∑ j, m j p := single_le_sum (fun j _ => Nat.zero_le (m j p)) (mem_univ i)
      rw [hm.2 p] at hmp
      omega
  choose m hm hm₁ using he
  let ix (i : ι) : ↥(rowClass cls (cls i)) := ⟨i, by simp [rowClass]⟩
  let A : ι → Finset τ := fun i => univ.filter fun p => m (cls i) (ix i) p = 1
  have hf : ∀ (g : γ) (i : ↥(rowClass cls g)) (p : τ),
      (if m g i p = 1 then (1 : ℕ) else 0) = m g i p := by
    intro g i p
    have hh := hm₁ g i p
    split <;> omega
  refine ⟨A, ?_, ?_⟩
  · intro i
    calc
      (A i).card = ∑ p ∈ A i, (1 : ℕ) := by simp
      _ = ∑ p : τ, (if m (cls i) (ix i) p = 1 then 1 else 0) := by simp [A]
      _ = k i := by simp_rw [hf]; exact (hm (cls i)).1 (ix i)
  · intro g p
    have hgen (a : ι) (g' : γ) (hg : cls a = g') (v : ↥(rowClass cls g')) (hv : v.val = a) :
        (p ∈ A a) ↔ m g' v p = 1 := by
      subst g'
      have hv' : v = ix a := Subtype.ext hv
      simp [A, hv']
    have hloc (i : ↥(rowClass cls g)) : (p ∈ A i.val) ↔ m g i p = 1 :=
      hgen i.val g (mem_filter.mp i.property).2 i rfl
    have hh : ((univ : Finset ι).filter fun i => cls i = g ∧ p ∈ A i) =
        (rowClass cls g).filter fun i => p ∈ A i := by
      ext i
      simp [rowClass]
    rw [hh, card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_attach]
    change (∑ i : ↥(rowClass cls g), if p ∈ A i.val then (1 : ℕ) else 0) = q g p
    simp_rw [hloc, hf]
    exact (hm g).2 p

#print axioms simple_labels_in_classes

end GreavesLabels

#print axioms GreavesLabels.positive_entry

#print axioms GreavesLabels.lower_excess

#print axioms GreavesLabels.candidate
