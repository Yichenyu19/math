import CP20.SeparatedSheet

/-!
# The full separated expansion on one end, exact infinite series and strict error
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild CP20.Roots
open CP20.Disc (theta)
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {A : ℕ → PowerSeries K} {m : ℕ} {g τ : K} {Y : ι → PowerSeries K} {H : Finset ι}

def clusterTrace (F : K[X]) (Y : ι → PowerSeries K) (H : Finset ι) (τ : K) :=
  ∑ i ∈ H, chartTrace F (J Y 0 i) τ / J Y 1 i

def jumpTrace (F : K[X]) (Y : ι → PowerSeries K) (H : Finset ι) (j : ℕ) :=
  ∑ i ∈ H, Tjump F (J Y 0 i) j / J Y 1 i

def separatedStatistic (A : ℕ → PowerSeries K) (Y : ι → PowerSeries K) (H : Finset ι)
    (m : ℕ) (g τ : K) :=
  singleStatistic A Y H m g + g⁻¹*clusterTrace (headPoly A 0 m) Y H τ

omit [CharP K 2] in
theorem cluster_series {F : K[X]} (hf : PeakLevel F m)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hτ : ‖τ‖ < 1) :
    HasSum (fun j => τ^(expQ j)*jumpTrace F Y H j) (clusterTrace F Y H τ) := by
  have h (i) (hi : i ∈ H) :=
    (chart_hasSum hf (y:=J Y 0 i) (hy i hi 0) hτ).div_const (J Y 1 i)
  simpa only [jumpTrace,clusterTrace,Finset.mul_sum,mul_div_assoc] using
    (hasSum_sum (s:=H) h)

theorem paper_separated_sign (hA : ∀ k ≤ m, Cap (A k) 1) (ht : ‖coeff 0 (A m)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 4 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ < 1) :
    let R := fun i => separatedRoots g τ A m (Y i)
    let r := max ‖g‖ ‖τ‖
    let F := headPoly A 0 m
    (∀ i ∈ H, (R i).card = 2*m ∧ (R i).Nodup ∧
      ∀ x, x ∈ R i ↔ ‖x‖ ≤ 1 ∧
        (∑ k ∈ range (m+1), value (A k) ((g*chartInverse τ x)^2)*(x^2)^k) =
          value (Y i) (g*chartInverse τ x)) ∧
    HasSum (fun j => τ^(expQ j)*jumpTrace F Y H j) (clusterTrace F Y H τ) ∧
    ∀ l : ι → List K, (∀ i ∈ H, ↑(l i) = R i) →
      (let Z := ∑ i ∈ H, orient (l i)
       ‖Z^2+Z-separatedStatistic A Y H m g τ‖ ≤ r^2 ∧
       Near r (∑ i ∈ H, theta (l i)) (g⁻¹*(D (J Y 1) H*S (rev m F) m))) := by
  have h (i) (hi : i ∈ H) := separated_sheet hA ht (hy i hi) (hc i hi) hm he hg hg' hτ
  refine ⟨fun i hi => ⟨(h i hi).1,(h i hi).2.1,(h i hi).2.2.1⟩,
    cluster_series (head_peak hA ht hm) hy hτ,?_⟩
  intro l hl
  have h1 (i) (hi : i ∈ H) := (h i hi).2.2.2 (l i) (hl i hi)
  have hc' (i) (hi : i ∈ H) : J Y 1 i ≠ 0 :=
    norm_ne_zero_iff.mp ((hc i hi).trans_ne one_ne_zero)
  constructor
  · have hs : (∑ i ∈ H, orient (l i))^2 = ∑ i ∈ H, orient (l i)^2 :=
      map_sum (frobenius K 2) _ _
    rw [hs,← Finset.sum_add_distrib,separatedStatistic,singleStatistic,clusterTrace,
      ← single_sum _ _ _ _ _ _ hc',Finset.mul_sum,← Finset.sum_add_distrib]
    exact near_sum (sq_nonneg _) (fun i hi => (h1 i hi).1)
  rw [D,Finset.sum_mul,Finset.mul_sum]
  exact near_sum (le_max_of_le_left hg.le) (fun i hi => (h1 i hi).2)

end CP20.Tate
