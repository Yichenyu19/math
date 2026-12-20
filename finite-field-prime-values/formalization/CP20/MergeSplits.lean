import CP20.WeightLine
import CP20.ArtinPerturb

/-!
# Analytic Artin–Schreier splittings on the coefficient test curves
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι : Type} [NontriviallyNormedField K]

def MergeSplits (A : K → ℕ → PowerSeries K) (Y : ι → PowerSeries K)
    (H : Finset ι) (m : ℕ) (δ g : K) : Prop :=
  ∃ f : PowerSeries K, Fades f ∧ ∀ x : K, ‖x‖ ≤ 1 →
    ∃ l : ι → List K, (∀ i ∈ H, (↑(l i) : Multiset K) = mergedRoots g δ (A x) m (Y i)) ∧
      value f x^2 + value f x = (∑ i ∈ H, orient (l i))^2 + ∑ i ∈ H, orient (l i)

variable [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K 2]
variable {A : K → ℕ → PowerSeries K} {Y : ι → PowerSeries K} {H : Finset ι}
variable {a : PowerSeries K} {m : ℕ} {δ g : K}

theorem MergeSplits.approximate (h : MergeSplits A Y H m δ g)
    (hA : LocalTest A a m) (ht : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 2 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1) :
    ∃ f : PowerSeries K, Fades f ∧ ∀ x, ‖x‖ ≤ 1 →
      Near (‖g‖^2) (value f x^2+value f x) (mergedStatistic (A x) Y H m δ g) := by
  obtain ⟨f,hf,hl⟩ := h
  refine ⟨f,hf,?_⟩
  intro x hx
  obtain ⟨l,hr,hz⟩ := hl x hx
  rw [hz]
  have ht' : ‖coeff 0 (A x m)‖ = 1 := by rw [hA.leading,ht]
  exact ((paper_merged_sign (hA.bounded x hx) ht' hy hc hm he hg hg' hδ).2 l hr).1

theorem merged_principal (hA : LocalTest A a m) (ht : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 2 ∣ m) {x : K} (hx : ‖x‖ ≤ 1) (δ g : K) :
    Near (‖δ‖^4) (mergedStatistic (A x) Y H m δ g)
      ((δ^3/g*D (J Y 1) H*S (rev m (headPoly (A x) 0 m)) m)^2) := by
  have hu := hA.bounded x hx
  have hf := head_peak hu (by rw [hA.leading,ht]) hm
  have hc' (i) (hi : i ∈ H) : J Y 1 i ≠ 0 :=
    norm_ne_zero_iff.mp ((hc i hi).trans_ne one_ne_zero)
  obtain ⟨hd,hv⟩ := bounded_moments hy hc
  have hb := merge_rest hf he (head_degree (A x) 1 m) (head_integral hu 1) hd (hv 0) (hv 2)
  rw [Near,mergedStatistic,mergeMain,V_second hc',add_sub_cancel_left,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hb

end CP20.Tate
