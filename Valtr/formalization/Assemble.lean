import Exposure
import Params
import IndexedDelete

/- FX014. One interface, one fixed ambient index set, one orbit, one single
set of retained physical sites. The numerical, combinatorial, and convex
witnesses cannot be taken independently in this theorem. -/
noncomputable section
open Set MeasureTheory FX013 FX013.Cross FX014.Exposure FX014.History
open scoped ENNReal
namespace FX014.Assemble

theorem one_witness (N : ℕ) (D t e h j : ℝ) (x y : ℕ → ℝ) (A : Phase → Finset ℕ)
    (Y s : Phase → ℕ → ℝ) (E : Set Phase) (hE : MeasurableSet E)
    (hD : 0 < D) (ht : 0 < t) (hn : (N:ℝ) = D*t^3)
    (het : e*t=1/262144) (heh : e*h=1/32768) (hj : 0 ≤ j) (hm : 4*e < h*j)
    (hA : ∀ z, A z ⊆ Finset.range N) (h0 : ∀ z ∉ E, A z = ∅)
    (hx : ∀ i < N, ∀ k < N, i < k → x i < x k)
    (hy : ∀ z i, i ∈ A z → |y i-Y z i| ≤ e)
    (hw : ∀ z i, i ∈ A z → ∀ k, k ∈ A z → i < k → ∃ xs : List Action,
     forward xs ∧ travel xs = x k-x i ∧
        run (xs.map (ev e j)) (Y z i,s z i+j) = (Y z k,s z k))
    (mB : Measurable (fun z => ((IndexedDelete.edges (Finset.range N) (A z) x h).card : ℝ≥0∞)))
    (hits : (∫⁻ z, ((A z).card : ℝ≥0∞) ∂phaseMeasure) = ENNReal.ofReal (2*((N:ℝ)*e)))
    (bad : (∫⁻ z, ((IndexedDelete.edges (Finset.range N) (A z) x h).card : ℝ≥0∞) ∂phaseMeasure)
      ≤ ENNReal.ofReal (864*(N:ℝ)*e^2*h))
    (support : phaseMeasure E ≤ ENNReal.ofReal (5*D)) :
    ∃ T : Finset ℕ, T ⊆ Finset.range N ∧ t^2/(5*262144) ≤ (T.card : ℝ) ∧
      ConvexIndependent ℝ (fun i : T => (x i,y i)) := by
  classical
  let U := Finset.range N
  let B := fun z => IndexedDelete.edges U (A z) x h
  let K := fun z => IndexedDelete.keep U (A z) x h
  have hp (z : Phase) (_ : z ∈ E) :
      ((A z).card : ℝ≥0∞) ≤ (B z).card + (B z).card + ENNReal.ofReal (K z).card := by
    have c : (A z).card ≤ (B z).card + (B z).card + (K z).card := by
      have cc := IndexedDelete.count U (A z) x h
      change (A z).card ≤ (K z).card + 2*(B z).card at cc
      omega
    rw [ENNReal.ofReal_natCast]
    exact_mod_cast c
  obtain ⟨z, _, hK⟩ := FX014.Final.cube_witness phaseMeasure E hE
    (fun z => (A z).card) (fun z => (B z).card) mB (fun z => (K z).card)
    N D t e h hD ht hn het heh (fun z hz => by simp [h0 z hz]) hp hits bad support
  have inc : K z ⊆ A z := Finset.sdiff_subset
  have ind (i : K z) : (i : ℕ) < N := Finset.mem_range.mp (hA z (inc i.2))
  have ord (i k : ℕ) (hi : i ∈ A z) (hk : k ∈ A z) (le : i ≤ k) : x i ≤ x k := by
    rcases le.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact (hx _ (Finset.mem_range.mp (hA z hi)) _ (Finset.mem_range.mp (hA z hk)) lt).le
  refine ⟨K z, fun _ hi => hA z (inc hi), hK, ?_⟩
  apply centers_convex (fun i : K z => x i) (fun i : K z => y i)
    (fun i : K z => Y z i) (fun i : K z => s z i) h e j hj hm
  · intro i
    exact hy z i (inc i.2)
  · intro i k hl
    have hik : (i : ℕ) < k := lt_of_not_ge fun hh =>
      (not_le_of_gt hl) (ord k i (inc k.2) (inc i.2) hh)
    obtain ⟨xs,hfor,hxa,hr⟩ := hw z i (inc i.2) k (inc k.2) hik
    have hgap := IndexedDelete.separated U (A z) x h (hA z)
      (fun a ha b hb => ord a b ha hb) i.2 k.2 hik
    exact ⟨xs,hfor,hxa,hgap,hr⟩
  · intro i k heq
    apply Subtype.ext
    rcases lt_trichotomy (i : ℕ) k with hi | hi | hi
    · exact False.elim (ne_of_lt (hx _ (ind i) _ (ind k) hi) heq)
    · exact hi
    · exact False.elim (ne_of_gt (hx _ (ind k) _ (ind i) hi) heq)

#print axioms one_witness
end FX014.Assemble
