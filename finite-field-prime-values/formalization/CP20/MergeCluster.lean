import CP20.MergeSheet

/-!
# The merged-sign formula on all sheets simultaneously (paper §7)
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
namespace CP20.Tate
open CP20.Wild CP20.Roots
open CP20.Disc (theta)
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {A : ℕ → PowerSeries K} {m : ℕ} {g δ : K} {Y : ι → PowerSeries K} {H : Finset ι}

def mergedStatistic (A : ℕ → PowerSeries K) (Y : ι → PowerSeries K) (H : Finset ι)
    (m : ℕ) (δ g : K) :=
  mergeMain (headPoly A 0 m) (headPoly A 1 m) m δ g (D (J Y 1) H)
    (V (J Y 0) (J Y 1) H) (coeff 2 (Vseries Y H))

theorem paper_merged_sign (hA : ∀ k ≤ m, Cap (A k) 1) (ht : ‖coeff 0 (A m)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 2 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1) :
    let R := fun i => mergedRoots g δ A m (Y i)
    (∀ i ∈ H, (R i).card = 4*m ∧ (R i).Nodup ∧
      ∀ x, x ∈ R i ↔ ‖x‖ ≤ 1 ∧
        (∑ k ∈ range (m+1), value (A k) ((g*x)^2)*((x^2)^2+δ^2*x^2)^k) =
          value (Y i) (g*x)) ∧
    ∀ l : ι → List K, (∀ i ∈ H, ↑(l i) = R i) →
      (let Z := ∑ i ∈ H, orient (l i)
       ‖Z^2+Z-mergedStatistic A Y H m δ g‖ ≤ ‖g‖^2 ∧
       (∀ i ∈ H, ‖theta (l i)‖ ≤ ‖g‖) ∧
       ∀ a r : K, ‖a‖ ≤ 1 → r ≠ 0 →
         (‖∑ i ∈ H, orient ((l i).map (fun z => r*(z+a)))‖ < 1 ↔ ‖Z‖ < 1)) := by
  have h (i) (hi : i ∈ H) := merged_sheet hA ht (hy i hi) (hc i hi) hm he hg hg' hδ
  refine ⟨fun i hi => ⟨(h i hi).1,(h i hi).2.1,(h i hi).2.2.1⟩,?_⟩
  intro l hl
  have h1 (i) (hi : i ∈ H) := (h i hi).2.2.2 (l i) (hl i hi)
  have h2 (i) (hi : i ∈ H) := (h1 i hi).2
  have h3 := norm_sum_le_of_forall_le_of_nonneg hg.le h2
  refine ⟨?_,h2,fun a r ha hr => tube_translate (h3.trans_lt hg') ha hr⟩
  have hc' (i) (hi : i ∈ H) : J Y 1 i ≠ 0 :=
    norm_ne_zero_iff.mp ((hc i hi).trans_ne one_ne_zero)
  have hs : (∑ i ∈ H, orient (l i))^2 = ∑ i ∈ H, orient (l i)^2 :=
    map_sum (frobenius K 2) _ _
  rw [hs,← Finset.sum_add_distrib,mergedStatistic,← merged_sum _ _ _ _ _ _ _ hc']
  exact near_sum (sq_nonneg _) (fun i hi => (h1 i hi).1)

end CP20.Tate
