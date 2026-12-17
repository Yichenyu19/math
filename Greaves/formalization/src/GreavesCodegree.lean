import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! Deterministic bounded-codegree switching for R37, labels.tex.
All counts are across the whole threshold, while switches stay in one class. -/

namespace GreavesLabels

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {ι π : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq π]

/-- All rows containing the specified label. -/
def appear (A : ι → Finset π) (p : π) : Finset ι :=
  univ.filter (fun i => p ∈ A i)

/-- Closed co-occurrence neighborhood: labels on rows containing p. -/
def neighbors (A : ι → Finset π) (p : π) : Finset π :=
  (appear A p).biUnion A

private lemma neighbors_mem {A : ι → Finset π} {p q : π} {i : ι}
    (hp : p ∈ A i) (hq : q ∈ A i) : q ∈ neighbors A p :=
  mem_biUnion.mpr ⟨i, by simp [appear, hp], hq⟩

/-- The free-labeled edges emanating from a specified family of rows. -/
def fromRows (A : ι → Finset π) (free : Finset π) (I : Finset ι) : Finset (ι × π) :=
  I.biUnion (fun i => ({i} : Finset ι) ×ˢ (A i ∩ free))

private lemma mem_fromRows (A : ι → Finset π) (free : Finset π) (I : Finset ι) (e : ι × π) :
    e ∈ fromRows A free I ↔ e.1 ∈ I ∧ e.2 ∈ A e.1 ∧ e.2 ∈ free := by
  rcases e with ⟨i, p⟩
  simp [fromRows, Finset.mem_biUnion, and_assoc, eq_comm]

private lemma neighbor_bound (A : ι → Finset π) (B : ℕ) (hB : ∀ i, (A i).card ≤ B) (p : π) :
    (neighbors A p).card ≤ (appear A p).card * B := by
  calc
    _ ≤ ∑ i ∈ appear A p, (A i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ appear A p, B := sum_le_sum fun i _ => hB i
    _ = _ := by simp

private lemma fromRows_bound (A : ι → Finset π) (free : Finset π) (I : Finset ι)
    (B : ℕ) (hB : ∀ i, (A i).card ≤ B) : (fromRows A free I).card ≤ I.card * B := by
  calc
    _ ≤ ∑ i ∈ I, (({i} : Finset ι) ×ˢ (A i ∩ free)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ I, B := by
      apply sum_le_sum
      intro i _
      simpa using (card_le_card (s := A i ∩ free) (t := A i) inter_subset_left).trans (hB i)
    _ = _ := by simp

private def toLabels (A : ι → Finset π) (L : Finset π) : Finset (ι × π) :=
  L.biUnion (fun p => appear A p ×ˢ ({p} : Finset π))

private lemma mem_toLabels {A : ι → Finset π} {L : Finset π} {i : ι} {p : π}
    (hp : p ∈ L) (h : p ∈ A i) : (i, p) ∈ toLabels A L := by
  apply mem_biUnion.mpr
  exact ⟨p, hp, by simp [appear, h]⟩

private lemma toLabels_bound (A : ι → Finset π) (L : Finset π)
    (D : ℕ) (hD : ∀ p ∈ L, (appear A p).card ≤ D) : (toLabels A L).card ≤ L.card * D := by
  calc
    _ ≤ ∑ p ∈ L, (appear A p ×ˢ ({p} : Finset π)).card := card_biUnion_le
    _ ≤ ∑ _p ∈ L, D := by
      apply sum_le_sum
      intro p hp
      simpa using hD p hp
    _ = _ := by simp

/-- A switching edge exists in the same designated class, avoiding both
neighborhoods. N > 2·B²·D·M suffices, with B the row-size cap,
D the free-label degree cap, and M the all-label degree cap. -/
theorem codegree_switch_candidate (A : ι → Finset π) (free : Finset π) (I : Finset ι)
    (B D M : ℕ) (hB : ∀ i, (A i).card ≤ B)
    (hD : ∀ p ∈ free, (appear A p).card ≤ D)
    (hM : ∀ p, (appear A p).card ≤ M)
    (hsize : 2 * B^2 * D * M < (fromRows A free I).card)
    {i : ι} {p : π} (hip : p ∈ A i) (hpf : p ∈ free) :
    ∃ j ∈ I, ∃ r ∈ A j ∩ free,
      (∀ q ∈ A j, q ∉ neighbors A p) ∧
      (∀ q ∈ A i, r ∉ neighbors A q) ∧ i ≠ j ∧ p ≠ r := by
  classical
  let badI : Finset ι := (neighbors A p).biUnion (appear A)
  let badL : Finset π := ((A i).biUnion (neighbors A)) ∩ free
  have hI : badI.card ≤ D * B * M := by
    calc
      _ ≤ ∑ q ∈ neighbors A p, (appear A q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ neighbors A p, M := sum_le_sum fun q _ => hM q
      _ = (neighbors A p).card * M := by simp
      _ ≤ _ := Nat.mul_le_mul_right M ((neighbor_bound A B hB p).trans (Nat.mul_le_mul_right B (hD p hpf)))
  have hL : badL.card ≤ B * (M * B) := by
    calc
      _ ≤ ((A i).biUnion (neighbors A)).card := card_le_card inter_subset_left
      _ ≤ ∑ q ∈ A i, (neighbors A q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ A i, (M * B) :=
        sum_le_sum fun q _ => (neighbor_bound A B hB q).trans (Nat.mul_le_mul_right B (hM q))
      _ = (A i).card * (M * B) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (hB i)
  let W : Finset (ι × π) := fromRows A free badI ∪ toLabels A badL
  have hW : W.card ≤ 2 * B^2 * D * M := by
    calc
      _ ≤ (fromRows A free badI).card + (toLabels A badL).card := card_union_le _ _
      _ ≤ badI.card * B + badL.card * D := Nat.add_le_add
        (fromRows_bound A free badI B hB)
        (toLabels_bound A badL D fun r hr => hD r (mem_inter.mp hr).2)
      _ ≤ (D * B * M) * B + (B * (M * B)) * D :=
        Nat.add_le_add (Nat.mul_le_mul_right B hI) (Nat.mul_le_mul_right D hL)
      _ = _ := by ring
  obtain ⟨⟨j, r⟩, hjr, hnW⟩ := exists_mem_notMem_of_card_lt_card (hW.trans_lt hsize)
  obtain ⟨hjI, hjr', hrf⟩ := (mem_fromRows A free I (j, r)).mp hjr
  have hjbad : j ∉ badI :=
    fun h => hnW (mem_union_left _ ((mem_fromRows A free badI (j, r)).mpr ⟨h, hjr', hrf⟩))
  have hrbad : r ∉ badL :=
    fun h => hnW (mem_union_right _ (mem_toLabels h hjr'))
  have hleft (q : π) (hq : q ∈ A j) : q ∉ neighbors A p := by
    intro h
    exact hjbad (mem_biUnion.mpr ⟨q, h, by simp [appear, hq]⟩)
  have hright (q : π) (hq : q ∈ A i) : r ∉ neighbors A q := by
    intro h
    exact hrbad (mem_inter.mpr ⟨mem_biUnion.mpr ⟨q, hq, h⟩, hrf⟩)
  refine ⟨j, hjI, r, mem_inter.mpr ⟨hjr', hrf⟩, hleft, hright, ?_, ?_⟩
  · intro hh
    subst j
    exact hleft p hip (neighbors_mem hip hip)
  · intro hh
    subst r
    exact hright p hip (neighbors_mem hip hip)

#print axioms codegree_switch_candidate

/-- Exchange two free labels between two rows. -/
def swapLabels (A : ι → Finset π) (i j : ι) (p r : π) (a : ι) : Finset π :=
  if a = i then insert r ((A a).erase p)
  else if a = j then insert p ((A a).erase r)
  else A a

omit [Fintype ι] in
private lemma swap_unchanged {A : ι → Finset π} {i j a : ι} {p r q : π}
    (hp : q ≠ p) (hr : q ≠ r) : q ∈ swapLabels A i j p r a ↔ q ∈ A a := by
  by_cases hi : a = i
  · simp [swapLabels, hi, hp, hr]
  · by_cases hj : a = j
    · simp only [swapLabels, ite_eq_right hi, ite_eq_left hj]
      simp [hp, hr]
    · simp [swapLabels, hi, hj]

omit [Fintype ι] in
private lemma swap_row_card {A : ι → Finset π} {i j : ι} {p r : π}
    (hip : p ∈ A i) (hjr : r ∈ A j)
    (hir : r ∉ A i) (hjp : p ∉ A j) (a : ι) :
    (swapLabels A i j p r a).card = (A a).card := by
  by_cases hi : a = i
  · subst a
    simp only [swapLabels, ite_true]
    rw [card_insert_of_notMem (fun h => hir (mem_erase.mp h).2), card_erase_of_mem hip]
    have h0 := card_pos.mpr (show (A i).Nonempty from ⟨p, hip⟩)
    omega
  · by_cases hj : a = j
    · subst a
      simp only [swapLabels, ite_eq_right hi, ite_true]
      rw [card_insert_of_notMem (fun h => hjp (mem_erase.mp h).2), card_erase_of_mem hjr]
      have h0 := card_pos.mpr (show (A j).Nonempty from ⟨r, hjr⟩)
      omega
    · simp [swapLabels, hi, hj]

omit [Fintype ι] in
private lemma swap_free_card {A : ι → Finset π} {i j : ι} {p r : π} {free : Finset π}
    (hip : p ∈ A i) (hjr : r ∈ A j)
    (hir : r ∉ A i) (hjp : p ∉ A j) (hp : p ∈ free) (hr : r ∈ free) (a : ι) :
    (swapLabels A i j p r a ∩ free).card = (A a ∩ free).card := by
  have hh : swapLabels A i j p r a ∩ free = swapLabels (fun a => A a ∩ free) i j p r a := by
    ext q
    by_cases hi : a = i
    · by_cases hq : q = r
      · subst q; simp [swapLabels, hi, hr]
      · simp [swapLabels, hi, hq, and_assoc]
    · by_cases hj : a = j
      · simp only [swapLabels, ite_eq_right hi, ite_eq_left hj]
        by_cases hq : q = p
        · subst q; simp [hp]
        · simp [hq, and_assoc]
      · simp [swapLabels, hi, hj]
  rw [hh]
  exact swap_row_card (A := fun x => A x ∩ free) (i := i) (j := j) (p := p) (r := r)
    (mem_inter.mpr ⟨hip, hp⟩) (mem_inter.mpr ⟨hjr, hr⟩)
    (fun h => hir (mem_inter.mp h).1) (fun h => hjp (mem_inter.mp h).1) a

private lemma fromRows_card (A : ι → Finset π) (free : Finset π) (I : Finset ι) :
    (fromRows A free I).card = ∑ i ∈ I, (A i ∩ free).card := by
  unfold fromRows
  rw [card_biUnion]
  · simp
  · intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro ⟨a, p⟩ hi hj
    exact hij ((mem_singleton.mp (mem_product.mp hi).1).symm.trans
      (mem_singleton.mp (mem_product.mp hj).1))

/-- Number of appearances of a label in a given class of rows. -/
def inClass (A : ι → Finset π) (I : Finset ι) (p : π) : Finset ι :=
  I.filter fun i => p ∈ A i

omit [Fintype ι] in
private lemma swap_inClass_card {A : ι → Finset π} {i j : ι} {p r : π} {I : Finset ι}
    (hij : i ≠ j) (hpr : p ≠ r) (hI : i ∈ I ↔ j ∈ I)
    (hip : p ∈ A i) (hjr : r ∈ A j) (hir : r ∉ A i) (hjp : p ∉ A j) (q : π) :
    (inClass (swapLabels A i j p r) I q).card = (inClass A I q).card := by
  let B := swapLabels A i j p r
  by_cases hq : q = p
  · subst q
    by_cases hi : i ∈ I
    · have hj := hI.mp hi
      have hh : inClass B I p = insert j ((inClass A I p).erase i) := by
        ext a
        by_cases ha : a = i
        · subst a; simp [B, inClass, swapLabels, hij, hpr]
        · by_cases hb : a = j
          · subst a; simp [B, inClass, swapLabels, hij.symm, hj]
          · simp [B, inClass, swapLabels, ha, hb]
      change (inClass B I p).card = _
      rw [hh, card_insert_of_notMem]
      · have hmem : i ∈ inClass A I p := by simp [inClass, hi, hip]
        rw [card_erase_of_mem hmem]
        have h0 := card_pos.mpr (show (inClass A I p).Nonempty from ⟨i, hmem⟩)
        omega
      · simp [inClass, hjp]
    · have hj : j ∉ I := fun h => hi (hI.mpr h)
      congr 1
      ext a
      by_cases ha : a = i
      · subst a; simp [inClass, hi]
      · by_cases hb : a = j
        · subst a; simp [inClass, hj]
        · simp only [inClass, mem_filter]
          simp [swapLabels, ha, hb]
  · by_cases hr : q = r
    · subst q
      by_cases hi : i ∈ I
      · have hj := hI.mp hi
        have hh : inClass B I r = insert i ((inClass A I r).erase j) := by
          ext a
          by_cases ha : a = i
          · subst a; simp [B, inClass, swapLabels, hi]
          · by_cases hb : a = j
            · subst a; simp [B, inClass, swapLabels, hij.symm, hpr.symm]
            · simp [B, inClass, swapLabels, ha, hb]
        change (inClass B I r).card = _
        rw [hh, card_insert_of_notMem]
        · have hmem : j ∈ inClass A I r := by simp [inClass, hj, hjr]
          rw [card_erase_of_mem hmem]
          have h0 := card_pos.mpr (show (inClass A I r).Nonempty from ⟨j, hmem⟩)
          omega
        · simp [inClass, hir]
      · have hj : j ∉ I := fun h => hi (hI.mpr h)
        congr 1
        ext a
        by_cases ha : a = i
        · subst a; simp [inClass, hi]
        · by_cases hb : a = j
          · subst a; simp [inClass, hj]
          · simp only [inClass, mem_filter]
            simp [swapLabels, ha, hb]
    · congr 1
      ext a
      simp only [inClass, mem_filter, swap_unchanged hq hr]

omit [Fintype ι] in
private lemma new_mem_old_or_moved {A : ι → Finset π} {i j a : ι} {p r q : π}
    (h : q ∈ swapLabels A i j p r a) :
    q ∈ A a ∨ (a = i ∧ q = r) ∨ (a = j ∧ q = p) := by
  by_cases ha : a = i
  · simp only [swapLabels, ha, ite_true, mem_insert, mem_erase] at h
    rcases h with h|h
    · exact Or.inr (Or.inl ⟨ha, h⟩)
    · exact Or.inl (ha.symm ▸ h.2)
  · by_cases hj : a = j
    · simp only [swapLabels, ite_eq_right ha, ite_eq_left hj, mem_insert, mem_erase] at h
      rcases h with h|h
      · exact Or.inr (Or.inr ⟨hj, h⟩)
      · exact Or.inl h.2
    · exact Or.inl (by simpa [swapLabels, ha, hj] using h)

omit [Fintype ι] in
private lemma removed_from_first {A : ι → Finset π} {i j : ι} {p r : π}
    (hpr : p ≠ r) : p ∉ swapLabels A i j p r i := by
  simp [swapLabels, hpr]

omit [Fintype ι] in
private lemma removed_from_second {A : ι → Finset π} {i j : ι} {p r : π}
    (hij : i ≠ j) (hpr : p ≠ r) : r ∉ swapLabels A i j p r j := by
  simp [swapLabels, hij.symm, hpr.symm]

private lemma cooccurrence_mem_old {A : ι → Finset π} {i j : ι} {p r : π}
    (hij : i ≠ j) (hpr : p ≠ r)
    (hleft : ∀ q ∈ A j, q ∉ neighbors A p)
    (hright : ∀ q ∈ A i, r ∉ neighbors A q)
    {a b : ι} {x y : π} (hab : a ≠ b) (hxy : x ≠ y)
    (hax : x ∈ swapLabels A i j p r a) (hay : y ∈ swapLabels A i j p r a)
    (hbx : x ∈ swapLabels A i j p r b) (hby : y ∈ swapLabels A i j p r b) :
    x ∈ A a := by
  rcases new_mem_old_or_moved hax with h|⟨ha, hx⟩|⟨ha,hx⟩
  · exact h
  · subst a; subst x
    have hbj : b ≠ j := fun e => (removed_from_second (A := A) hij hpr) (e ▸ hbx)
    have hbi := hab.symm
    have hy : y ∈ A i := by
      have hy' : y ∈ insert r ((A i).erase p) := by simpa [swapLabels] using hay
      exact (mem_erase.mp ((mem_insert.mp hy').resolve_left hxy.symm)).2
    have hxr : r ∈ A b := by simpa [swapLabels, hbi, hbj] using hbx
    have hyr : y ∈ A b := by simpa [swapLabels, hbi, hbj] using hby
    exact False.elim (hright y hy (neighbors_mem hyr hxr))
  · subst a; subst x
    have hbi : b ≠ i := fun e => (removed_from_first (A := A) (j := j) hpr) (e ▸ hbx)
    have hbj := hab.symm
    have hy : y ∈ A j := by
      have hy' : y ∈ insert p ((A j).erase r) := by simpa [swapLabels, hij.symm] using hay
      exact (mem_erase.mp ((mem_insert.mp hy').resolve_left hxy.symm)).2
    have hxp : p ∈ A b := by simpa [swapLabels, hbi, hbj] using hbx
    have hyp : y ∈ A b := by simpa [swapLabels, hbi, hbj] using hby
    exact False.elim (hleft y hy (neighbors_mem hxp hyp))

variable [Fintype π]

private def collisions (A : ι → Finset π) (free : Finset π) :
    Finset (ι × ι × π × π) :=
  univ.filter fun e =>
    let ⟨a, b, x, y⟩ := e
    a ≠ b ∧ x ≠ y ∧ (x ∈ free ∨ y ∈ free) ∧ x ∈ A a ∧ y ∈ A a ∧ x ∈ A b ∧ y ∈ A b

private lemma decrease_collisions {A : ι → Finset π} {i j b : ι} {p r s : π} {free : Finset π}
    (hij : i ≠ j) (hpr : p ≠ r)
    (hleft : ∀ q ∈ A j, q ∉ neighbors A p)
    (hright : ∀ q ∈ A i, r ∉ neighbors A q)
    (hold : (i, b, p, s) ∈ collisions A free) :
    (collisions (swapLabels A i j p r) free).card < (collisions A free).card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro ⟨a, b, x, y⟩ h
    simp only [collisions, mem_filter, mem_univ, true_and] at h ⊢
    obtain ⟨hab, hxy, hf, hax, hay, hbx, hby⟩ := h
    exact ⟨hab, hxy, hf,
      cooccurrence_mem_old hij hpr hleft hright hab hxy hax hay hbx hby,
      cooccurrence_mem_old hij hpr hleft hright hab hxy.symm hay hax hby hbx,
      cooccurrence_mem_old hij hpr hleft hright hab.symm hxy hbx hby hax hay,
      cooccurrence_mem_old hij hpr hleft hright hab.symm hxy.symm hby hbx hay hax⟩
  · intro e
    have hh : (i, b, p, s) ∈ collisions (swapLabels A i j p r) free := e.symm ▸ hold
    simp only [collisions, mem_filter, mem_univ, true_and] at hh
    exact (removed_from_first hpr) hh.2.2.2.1


variable {γ : Type*} [DecidableEq γ]

def classRows (cls : ι → γ) (g : γ) : Finset ι :=
  univ.filter fun a => cls a = g

private def valid (A A₀ : ι → Finset π) (free : Finset π) (cls : ι → γ) : Prop :=
  (∀ a, (A a).card = (A₀ a).card) ∧
  (∀ a, A a \ free = A₀ a \ free) ∧
  (∀ a, (A a ∩ free).card = (A₀ a ∩ free).card) ∧
  (∀ p, (appear A p).card = (appear A₀ p).card) ∧
  (∀ g p, (inClass A (classRows cls g) p).card = (inClass A₀ (classRows cls g) p).card)

/-- Deterministic refinement to maximum codegree one for pairs that contain
a free label. It keeps the initial simple assignment's row sizes, labels
outside the free family, and each label's degree within every class.
The transversality condition N > 2·B²·D·M is used only to find a switch. -/
theorem maximum_codegree_one (A₀ : ι → Finset π) (free : Finset π) (cls : ι → γ)
    (B D M : ℕ) (hB : ∀ i, (A₀ i).card ≤ B)
    (hD : ∀ p ∈ free, (appear A₀ p).card ≤ D)
    (hM : ∀ p, (appear A₀ p).card ≤ M)
    (hsize : ∀ i, 2 * B^2 * D * M < (fromRows A₀ free (classRows cls (cls i))).card) :
    ∃ A : ι → Finset π,
      (∀ a, (A a).card = (A₀ a).card ∧ A a \ free = A₀ a \ free) ∧
      (∀ g p, (inClass A (classRows cls g) p).card = (inClass A₀ (classRows cls g) p).card) ∧
      ∀ a b p s, p ≠ s → (p ∈ free ∨ s ∈ free) →
        p ∈ A a → s ∈ A a → p ∈ A b → s ∈ A b → a = b := by
  classical
  have hex : ∃ n : ℕ, ∃ A : ι → Finset π, valid A A₀ free cls ∧ (collisions A free).card = n :=
    ⟨_, A₀, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, rfl⟩
  obtain ⟨A, hA, hN⟩ := Nat.find_spec hex
  have hmB (a : ι) : (A a).card ≤ B := (hA.1 a).le.trans (hB a)
  have hmD (p : π) (hp : p ∈ free) : (appear A p).card ≤ D := (hA.2.2.2.1 p).le.trans (hD p hp)
  have hmM (p : π) : (appear A p).card ≤ M := (hA.2.2.2.1 p).le.trans (hM p)
  refine ⟨A, fun a => ⟨hA.1 a, hA.2.1 a⟩, hA.2.2.2.2, ?_⟩
  have exclude (i b : ι) (p s : π) (hp : p ∈ free)
      (hib : i ≠ b) (hps : p ≠ s) (hip : p ∈ A i) (his : s ∈ A i)
      (hbp : p ∈ A b) (hbs : s ∈ A b) : False := by
    have hold : (i, b, p, s) ∈ collisions A free := by
      simp [collisions, hib, hps, hp, hip, his, hbp, hbs]
    let I := classRows cls (cls i)
    have hclass : (fromRows A free I).card = (fromRows A₀ free I).card := by
      rw [fromRows_card, fromRows_card]
      exact sum_congr rfl (fun a _ => hA.2.2.1 a)
    obtain ⟨j, hjI, r, hjr, hleft, hright, hij, hpr⟩ := codegree_switch_candidate A free I
      B D M hmB hmD hmM (hclass.symm ▸ hsize i) hip hp
    have hjr' := (mem_inter.mp hjr).1
    have hrf := (mem_inter.mp hjr).2
    have hir : r ∉ A i := fun h => hright r h (neighbors_mem h h)
    have hjp : p ∉ A j := fun h => hleft p h (neighbors_mem h h)
    have hcl : cls j = cls i := (mem_filter.mp hjI).2
    let A' := swapLabels A i j p r
    have hA' : valid A' A₀ free cls := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro a
        exact (swap_row_card hip hjr' hir hjp a).trans (hA.1 a)
      · intro a
        rw [← hA.2.1 a]
        ext q
        simp only [mem_sdiff]
        by_cases hf : q ∈ free
        · simp [hf]
        · have hqp : q ≠ p := fun he => hf (he.symm ▸ hp)
          have hqr : q ≠ r := fun he => hf (he.symm ▸ hrf)
          simp only [A', swap_unchanged hqp hqr]
      · intro a
        exact (swap_free_card hip hjr' hir hjp hp hrf a).trans (hA.2.2.1 a)
      · intro q
        change (inClass A' univ q).card = (inClass A₀ univ q).card
        exact (swap_inClass_card hij hpr (by simp) hip hjr' hir hjp q).trans (hA.2.2.2.1 q)
      · intro g q
        have hI : i ∈ classRows cls g ↔ j ∈ classRows cls g := by simp [classRows, hcl]
        exact (swap_inClass_card hij hpr hI hip hjr' hir hjp q).trans (hA.2.2.2.2 g q)
    have hmin := Nat.find_min' hex (show ∃ A : ι → Finset π,
        valid A A₀ free cls ∧ (collisions A free).card = (collisions A' free).card from
      ⟨A', hA', rfl⟩)
    have hlt : (collisions A' free).card < (collisions A free).card :=
      decrease_collisions hij hpr hleft hright hold
    omega
  intro i b p s hps hf hip his hbp hbs
  by_contra hib
  rcases hf with hp|hs
  · exact exclude i b p s hp hib hps hip his hbp hbs
  · exact exclude i b s p hs hib hps.symm his hip hbs hbp

#print axioms maximum_codegree_one

end GreavesLabels

#print axioms GreavesLabels.neighbors_mem

#print axioms GreavesLabels.mem_fromRows

#print axioms GreavesLabels.neighbor_bound

#print axioms GreavesLabels.fromRows_bound

#print axioms GreavesLabels.mem_toLabels

#print axioms GreavesLabels.toLabels_bound

#print axioms GreavesLabels.swap_unchanged

#print axioms GreavesLabels.swap_row_card

#print axioms GreavesLabels.swap_free_card

#print axioms GreavesLabels.fromRows_card

#print axioms GreavesLabels.swap_inClass_card

#print axioms GreavesLabels.new_mem_old_or_moved

#print axioms GreavesLabels.removed_from_first

#print axioms GreavesLabels.removed_from_second

#print axioms GreavesLabels.cooccurrence_mem_old

#print axioms GreavesLabels.decrease_collisions
