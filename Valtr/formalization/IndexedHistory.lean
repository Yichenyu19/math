import HistoryScan
import IndexedDelete

/- A single site array, ordered by its external index. The state before site
zero is z. Nondecreasing abscissae are not required for the logical identity;
strict inequalities of abscissae are used only for the later area estimates. -/
noncomputable section
open Set MeasureTheory
namespace FX014.Indexed
open FX013 FX013.Cross FX014.History

abbrev Sites := ℕ → ℝ × ℝ

def edge (p : Sites) (i : ℕ) : List Action :=
  [.site (p i).2, .flight ((p (i+1)).1-(p i).1)]

def word (p : Sites) (l : ℕ) : ℕ → List Action
  | 0 => []
  | d+1 => word p l d ++ edge p (l+d)

theorem word_add (p : Sites) (l a b : ℕ) :
    word p l (a+b) = word p l a ++ word p (l+a) b := by
  induction b with
  | zero => simp [word]
  | succ b ih =>
    change word p l (a+b) ++ edge p (l+(a+b)) =
      word p l a ++ (word p (l+a) b ++ edge p ((l+a)+b))
    rw [ih, List.append_assoc, Nat.add_assoc]

def state (p : Sites) (e j : ℝ) (i : ℕ) (z : Phase) : Phase :=
  incoming e j (word p 0 i) z

theorem next_state (p : Sites) (e j : ℝ) (l d : ℕ) (z : Phase) :
    incoming e j (word p l d) (state p e j l z) = state p e j (l+d) z := by
  unfold state incoming
  rw [word_add p 0 l d, Nat.zero_add, List.map_append, run_cat]

theorem head_step (p : Sites) (e j : ℝ) (i : ℕ) (z : Phase) :
    flight ((p (i+1)).1-(p i).1) (kick (p i).2 e j (state p e j i z)) =
      state p e j (i+1) z := by
  simpa [word, edge, incoming, ev, step, run] using next_state p e j i 1 z

theorem active_append (e j : ℝ) (a b : List Action) (z : Phase) :
    z ∈ active e j (a++b) ↔ z ∈ active e j a ∨ incoming e j a z ∈ active e j b := by
  induction a generalizing z with
  | nil => simp [active, incoming, run]
  | cons a as ih =>
    change (_ ∨ step (ev e j a) z ∈ active e j (as++b)) ↔ (_ ∨ _) ∨ _
    rw [ih]
    exact or_assoc.symm

/-- The sites counted within a contiguous word are exactly the globally
indexed sites in its half-open range at which the full trajectory hits. -/
theorem active_word (p : Sites) (e j : ℝ) (l d : ℕ) (z : Phase) :
    state p e j l z ∈ active e j (word p l d) ↔
      ∃ k, l ≤ k ∧ k < l+d ∧ state p e j k z ∈ hitRect (p k).2 e := by
  induction d with
  | zero =>
    constructor
    · intro h; exact h.elim
    · rintro ⟨k,h₀,h₁,_⟩; omega
  | succ d ih =>
    rw [word, active_append, ih, next_state]
    have hlast : state p e j (l+d) z ∈ active e j (edge p (l+d)) ↔
        state p e j (l+d) z ∈ hitRect (p (l+d)).2 e := by
      simp [edge, active, counted]
    rw [hlast]
    constructor
    · rintro (⟨k,h₀,h₁,hk⟩ | h)
      · exact ⟨k,h₀,by omega,hk⟩
      · exact ⟨l+d,by omega,by omega,h⟩
    · rintro ⟨k,h₀,h₁,hk⟩
      by_cases h : k = l+d
      · right; simpa [h] using hk
      · exact Or.inl ⟨k,h₀,by omega,hk⟩

/-- Flights and intervening sites strictly after i's own kick and before
the next endpoint at index k. It is used only when i < k. -/
def middle (p : Sites) (i k : ℕ) : List Action :=
  .flight ((p (i+1)).1-(p i).1) :: word p (i+1) (k-(i+1))

theorem middle_exit (p : Sites) (e j : ℝ) (i k : ℕ) (hik : i < k) (z : Phase) :
    incoming e j (middle p i k) (kick (p i).2 e j (state p e j i z)) =
      state p e j k z := by
  change incoming e j (word p (i+1) (k-(i+1)))
    (flight _ (kick _ _ _ (state p e j i z))) = _
  rw [head_step, next_state, show i+1+(k-(i+1))=k by omega]

theorem middle_active (p : Sites) (e j : ℝ) (i k : ℕ) (hik : i < k) (z : Phase) :
    kick (p i).2 e j (state p e j i z) ∈ active e j (middle p i k) ↔
      ∃ a, i < a ∧ a < k ∧ state p e j a z ∈ hitRect (p a).2 e := by
  change (_ ∈ (∅ : Set Phase) ∨ flight _ (kick _ _ _ (state p e j i z)) ∈
    active e j (word p (i+1) (k-(i+1)))) ↔ _
  rw [head_step, active_word, show i+1+(k-(i+1))=k by omega]
  simp only [Set.notMem_empty, false_or]
  rfl

def hitSet (p : Sites) (N : ℕ) (e j : ℝ) (z : Phase) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun a => state p e j a z ∈ hitRect (p a).2 e

theorem mem_hitSet (p : Sites) (N : ℕ) (e j : ℝ) (z : Phase) (a : ℕ) :
    a ∈ hitSet p N e j z ↔ a < N ∧ state p e j a z ∈ hitRect (p a).2 e := by
  classical
  simp [hitSet]

def pairEvent (p : Sites) (e j : ℝ) (i k : ℕ) : Set Phase :=
  (state p e j i) ⁻¹' consecutive (p i).2 (p k).2 e j (middle p i k)

/-- The interface to sparse finite-index deletion on A = hitSet p N e j z. -/
theorem pairEvent_iff (p : Sites) (N : ℕ) (e j : ℝ) (i k : ℕ)
    (hik : i < k) (hkN : k < N) (z : Phase) :
    z ∈ pairEvent p e j i k ↔ i ∈ hitSet p N e j z ∧ k ∈ hitSet p N e j z ∧
      ∀ a ∈ hitSet p N e j z, ¬(i < a ∧ a < k) := by
  have hiN : i < N := by omega
  have he := middle_exit p e j i k hik z
  have hm := middle_active p e j i k hik z
  change (_ ∧ _ ∉ active e j (middle p i k) ∧
    incoming e j (middle p i k) _ ∈ hitRect (p k).2 e) ↔ _
  rw [he, hm]
  constructor
  · rintro ⟨hi,hn,hk⟩
    refine ⟨(mem_hitSet ..).mpr ⟨hiN,hi⟩,(mem_hitSet ..).mpr ⟨hkN,hk⟩,?_⟩
    rintro a ha ⟨hia,hak⟩
    exact hn ⟨a,hia,hak,((mem_hitSet ..).mp ha).2⟩
  · rintro ⟨hi,hk,hn⟩
    refine ⟨((mem_hitSet ..).mp hi).2, ?_, ((mem_hitSet ..).mp hk).2⟩
    rintro ⟨a,hia,hak,ha⟩
    exact hn a ((mem_hitSet ..).mpr ⟨by omega,ha⟩) ⟨hia,hak⟩

theorem travel_append (a b : List Action) : travel (a++b) = travel a + travel b := by
  induction a with
  | nil => simp [travel]
  | cons x xs ih => cases x <;> simp [travel, ih, add_assoc]

theorem word_travel (p : Sites) (l d : ℕ) : travel (word p l d) =
    (p (l+d)).1 - (p l).1 := by
  induction d with
  | zero => simp [word,travel]
  | succ d ih => simp [word, edge, travel_append, travel, ih, Nat.add_assoc]

theorem middle_travel (p : Sites) (i k : ℕ) (hik : i < k) :
    travel (middle p i k) = (p k).1 - (p i).1 := by
  simp only [middle, travel, word_travel, show i+1+(k-(i+1))=k by omega]
  ring

/-- Sparse short-edge membership and the physical event are the same test
pointwise, on the actual trajectory from z. -/
theorem shortNext_iff (p : Sites) (N : ℕ) (e j h : ℝ) (i k : ℕ)
    (hik : i < k) (hkN : k < N) (z : Phase) :
    FX014.IndexedDelete.shortNext (hitSet p N e j z) (fun a => (p a).1) h (i,k) ↔
      z ∈ pairEvent p e j i k ∧ (p k).1-(p i).1 < h := by
  rw [pairEvent_iff p N e j i k hik hkN]
  unfold FX014.IndexedDelete.shortNext
  constructor
  · rintro ⟨hi,hk,_,hgap,hn⟩
    exact ⟨⟨hi,hk,fun a ha H => hn a ha H.1 H.2⟩,hgap⟩
  · rintro ⟨⟨hi,hk,hn⟩,hg⟩
    exact ⟨hi,hk,hik,hg,fun a ha hx hy => hn a ha ⟨hx,hy⟩⟩

#print axioms shortNext_iff

#print axioms pairEvent_iff
#print axioms middle_travel
end FX014.Indexed
