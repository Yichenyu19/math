import GreavesBulkRows
import GreavesClassAssembly
import GreavesCanonicalGeometry
import GreavesClassBridge

/-! Serialize labelled dependent reserve rows and rounded bulk columns
as genuine lists of numbers, without collapsing duplicate values. -/
noncomputable section
open Finset GreavesFinite GreavesLabels GreavesBulk
open scoped BigOperators

namespace GreavesSerialize

private theorem divisorCount_eq_countP (xs : List ℕ) (d : ℕ) :
    divisorCount xs id d = xs.countP (fun n => decide (d ∣ n)) := by
  unfold divisorCount
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hi : tally (fun n : ℕ => decide (d ∣ n)) xs = xs.countP (fun n => decide (d ∣ n)) := ih
    simp only [List.countP_cons, tally, id_eq, hi]
    split <;> omega

variable {γ : Type*} [Fintype γ] [DecidableEq γ]
  {Row : γ → Type*} [∀ g, Fintype (Row g)]
  {G : Finset ℕ}

def labeledRows (value : (Σ g, Row g) → ℕ) (g : γ) : List ℕ :=
  (classRows Sigma.fst g).toList.map value

theorem labeledRows_mem (value : (Σ g, Row g) → ℕ) (g : γ) {n : ℕ} :
    n ∈ labeledRows value g ↔ ∃ i : Row g, value ⟨g,i⟩ = n := by
  classical
  constructor
  · intro h
    obtain ⟨⟨g',i⟩,hi,he⟩ := List.mem_map.mp h
    have hg' : g' = g := by simpa [classRows] using hi
    subst g'
    exact ⟨i,he⟩
  · rintro ⟨i,rfl⟩
    exact List.mem_map.mpr ⟨⟨g,i⟩,by simp [classRows],rfl⟩

theorem labeledRows_count (value : (Σ g, Row g) → ℕ) (g : γ) (d : ℕ) :
    divisorCount (labeledRows value g) id d = divisorCountOn (classRows Sigma.fst g) value d := by
  classical
  rw [divisorCount_eq_countP]
  unfold labeledRows divisorCountOn
  rw [List.countP_map, List.countP_eq_length_filter]
  let S : Finset (Σ g, Row g) := classRows Sigma.fst g
  let L := S.toList.filter (fun i => decide (d ∣ value i))
  change L.length = (S.filter (fun i => d ∣ value i)).card
  have he : L.toFinset = S.filter (fun i => d ∣ value i) := by
    ext i
    simp [L]
  rw [← he, List.toFinset_card_of_nodup (List.filter_sublist.nodup S.nodup_toList)]

def classReplacementRows (u : γ → ↥G → ℕ) (value : (Σ g, Row g) → ℕ) (g : γ) : List ℕ :=
  bulkRows u g ++ labeledRows value g

theorem classReplacementRows_count (u : γ → ↥G → ℕ) (value : (Σ g, Row g) → ℕ) (g : γ) (d : ℕ) :
    divisorCount (classReplacementRows u value g) id d =
      countIn u g d + divisorCountOn (classRows Sigma.fst g) value d := by
  rw [classReplacementRows, interval_divisorCount_append, labeledRows_count, divisorCount_eq_countP,
    bulkRows_count]

theorem label_rows_count_sum (value : (Σ g, Row g) → ℕ) (d : ℕ) :
    (∑ g, divisorCountOn (classRows Sigma.fst g) value d) =
      divisorCountOn univ value d := by
  classical
  let S : Finset (Σ g, Row g) := univ.filter (fun i => d ∣ value i)
  have hh := Finset.sum_card_fiberwise_eq_card_filter S (univ : Finset γ) Sigma.fst
  simp only [mem_univ, filter_true] at hh
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro g _
  apply congrArg Finset.card
  ext i
  simp [classRows, S, and_comm]

private theorem actualClasses_nodup (beta U : ℕ) (tag : Bool) :
    (r05Classes beta U tag).Nodup := by
  cases tag
  · simp [r05Classes]
  · simp only [r05Classes, ite_true]
    unfold r05TauLabels
    exact List.filter_sublist.nodup List.nodup_range

private def afterClass {beta U : ℕ} {tag : Bool} {G : Finset ℕ}
    {Row : ↥((r05Classes beta U tag).toFinset) → Type*}
    [∀ g, Fintype (Row g)] (u : ↥((r05Classes beta U tag).toFinset) → ↥G → ℕ)
    (value : (Σ g, Row g) → ℕ) (g : ℕ) : List ℕ :=
  if h : g ∈ (r05Classes beta U tag).toFinset then
    classReplacementRows u value ⟨g,h⟩
  else []

private theorem afterClass_true {beta U : ℕ} {tag : Bool} {G : Finset ℕ}
    {Row : ↥((r05Classes beta U tag).toFinset) → Type*}
    [∀ g, Fintype (Row g)] (u : ↥((r05Classes beta U tag).toFinset) → ↥G → ℕ)
    (value : (Σ g, Row g) → ℕ) (g : ↥((r05Classes beta U tag).toFinset)) :
    afterClass u value g.val = classReplacementRows u value g := by
  simp [afterClass, g.property]

private theorem actual_class_count_sum {beta U : ℕ} {tag : Bool}
    (f : ℕ → List ℕ) (d : ℕ) :
    divisorCount ((r05Classes beta U tag).flatMap f) id d =
      ∑ g ∈ (r05Classes beta U tag).toFinset, divisorCount (f g) id d := by
  rw [divisorCount_eq_countP, List.countP_flatMap]
  rw [List.sum_toFinset (fun g => divisorCount (f g) id d) (actualClasses_nodup beta U tag)]
  congr 2
  funext g
  exact (divisorCount_eq_countP (f g) d).symm

theorem concrete_threshold_rows (beta tau U X Y : ℕ) (tag : Bool) (θ : ℝ)
    (Kbulk Klabel : ℕ) {G : Finset ℕ}
    {Row : ↥((r05Classes beta U tag).toFinset) → Type*}
    [∀ g, Fintype (Row g)]
    (u : ↥((r05Classes beta U tag).toFinset) → ↥G → ℕ) (value : (Σ g, Row g) → ℕ)
    (hCut : ⌊(X : ℝ)^θ⌋₊ = r05Cut beta tau tag)
    (hShort : ∀ g d, d ≤ X → GreavesReserves.Rough (actualRoughPrimes X θ) d →
      countIn u g d + divisorCountOn (classRows Sigma.fst g) value d =
        actualClassM beta tau U X Y tag g.val d)
    (hBulkLong : ∀ d, X < d → (∑ g, countIn u g d) ≤ Kbulk)
    (hLabelLong : ∀ d, X < d → divisorCountOn univ value d ≤ Klabel) :
    ∃ after : ℕ → List ℕ,
      (∀ g : ↥((r05Classes beta U tag).toFinset), after g.val = classReplacementRows u value g) ∧
      (∀ g ∈ r05Classes beta U tag, ∀ d, 0 < d → d ≤ X →
        IntervalRoughPacket (r05Cut beta tau tag) X d →
        divisorCount (after g) id d = divisorCount (r05Before beta tau U X Y tag g) id d) ∧
      (∀ d, X < d → divisorCount ((r05Classes beta U tag).flatMap after) id d ≤ Kbulk+Klabel) := by
  classical
  let after := afterClass u value
  refine ⟨after,afterClass_true u value,?_,?_⟩
  · intro g hg d hd hdX hp
    let g' : ↥((r05Classes beta U tag).toFinset) := ⟨g,List.mem_toFinset.mpr hg⟩
    change divisorCount (afterClass u value g'.val) id d = _
    rw [afterClass_true u value g', classReplacementRows_count]
    refine hShort g' d hdX ((actualRough_packet_iff (t := θ) hd).mpr ?_)
    rwa [hCut]
  · intro d hd
    rw [actual_class_count_sum, ← Finset.sum_coe_sort ((r05Classes beta U tag).toFinset)
      (fun g => divisorCount (after g) id d)]
    dsimp only [after]
    simp_rw [afterClass_true u value, classReplacementRows_count, sum_add_distrib, label_rows_count_sum]
    exact Nat.add_le_add (hBulkLong d hd) (hLabelLong d hd)

#print axioms labeledRows_mem
#print axioms labeledRows_count
#print axioms classReplacementRows_count
#print axioms label_rows_count_sum
#print axioms concrete_threshold_rows

/-- A reconstituted row satisfies exactly the existing separate support
certificates of (integer) bulk columns and labelled rows. -/
theorem classReplacementRows_support (u : γ → ↥G → ℕ) (value : (Σ g, Row g) → ℕ)
    (g : γ) (Q : ℕ → Prop) (hBulk : ∀ n ∈ G, Q n)
    (hLabels : ∀ i : Row g, Q (value ⟨g,i⟩))
    (n : ℕ) (hn : n ∈ classReplacementRows u value g) :
    Q n := by
  rcases List.mem_append.mp hn with hb|hl
  · exact hBulk n (bulkRows_mem u g hb)
  · obtain ⟨i,rfl⟩ := (labeledRows_mem value g).mp hl
    exact hLabels i

/-- Inputs from the two independently reconstructed thresholds, with each
per-threshold long count capped by one common C. No assumptions about
reordering or uniqueness of replacement values enter. -/
theorem concrete_two_thresholds_class_replacements (beta tau U X Y A C : ℕ) (δ : ℝ)
    (θ : Bool → ℝ)
    (hCut : ∀ t, ⌊(X : ℝ)^(θ t)⌋₊ = r05Cut beta tau t)
    (hInputs : ∀ t : Bool, ∃ (G : Finset ℕ)
      (Row : ↥((r05Classes beta U t).toFinset) → Type)
      (fRow : ∀ g, Fintype (Row g))
      (u : ↥((r05Classes beta U t).toFinset) → ↥G → ℕ)
      (value : (Σ g, Row g) → ℕ) (Kbulk Klabel : ℕ),
      letI := fRow
      (∀ n ∈ G, IntervalRoughPacket (r05Cut beta tau t) X n ∧
        0 < n ∧ n ≤ X^A ∧ GreavesBridge.rowHeight X n + 1 + 2*δ ≤ (GreavesBridge.omega n : ℝ)) ∧
      (∀ i, IntervalRoughPacket (r05Cut beta tau t) X (value i) ∧
        0 < value i ∧ value i ≤ X^A ∧
        GreavesBridge.rowHeight X (value i) + 1 + 2*δ ≤ (GreavesBridge.omega (value i) : ℝ)) ∧
      (∀ g d, d ≤ X → GreavesReserves.Rough (actualRoughPrimes X (θ t)) d →
        countIn u g d + divisorCountOn (classRows Sigma.fst g) value d =
          actualClassM beta tau U X Y t g.val d) ∧
      (∀ d, X < d → (∑ g, countIn u g d) ≤ Kbulk) ∧
      (∀ d, X < d → divisorCountOn univ value d ≤ Klabel) ∧ Kbulk+Klabel ≤ C) :
    ∃ after : Bool → ℕ → List ℕ,
      GreavesBridge.ClassReplacements X Y beta tau U A C δ after := by
  classical
  have hEach (t : Bool) : ∃ after : ℕ → List ℕ,
      (∀ g ∈ r05Classes beta U t, ∀ n ∈ after g, IntervalRoughPacket (r05Cut beta tau t) X n ∧
        0 < n ∧ n ≤ X^A ∧ GreavesBridge.rowHeight X n + 1 + 2*δ ≤ (GreavesBridge.omega n : ℝ)) ∧
      (∀ g ∈ r05Classes beta U t, ∀ d, 0 < d → d ≤ X →
        IntervalRoughPacket (r05Cut beta tau t) X d →
        divisorCount (after g) id d = divisorCount (r05Before beta tau U X Y t g) id d) ∧
      ∀ d, X < d → divisorCount ((r05Classes beta U t).flatMap after) id d ≤ C := by
    obtain ⟨G,Row,fRow,u,value,Kbulk,Klabel,hG,hV,hShort,hB,hL,hC⟩ := hInputs t
    let fRowLocal := fRow
    obtain ⟨after,hAfter,hS,hT⟩ :=
      concrete_threshold_rows beta tau U X Y t (θ t) Kbulk Klabel u value (hCut t) hShort hB hL
    refine ⟨after,?_,hS,fun d hd => (hT d hd).trans hC⟩
    intro g hg n hn
    let i : ↥((r05Classes beta U t).toFinset) := ⟨g,List.mem_toFinset.mpr hg⟩
    have hni : n ∈ classReplacementRows u value i := by
      rw [← hAfter i]
      exact hn
    exact classReplacementRows_support u value i _ hG (fun a => hV ⟨i,a⟩) n hni
  choose after hs ht hl using hEach
  exact ⟨after,⟨hs,ht,fun t d hd _ => hl t d hd⟩⟩

#print axioms classReplacementRows_support
#print axioms concrete_two_thresholds_class_replacements

end GreavesSerialize

#print axioms GreavesSerialize.divisorCount_eq_countP

#print axioms GreavesSerialize.actualClasses_nodup

#print axioms GreavesSerialize.afterClass_true

#print axioms GreavesSerialize.actual_class_count_sum
