import CP20.SingleSheet

/-!
# The singleton sign formula of §7, summed on arbitrary subsets of sheets
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
open CP20.Disc (theta)
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {A : ℕ → PowerSeries K} {m : ℕ} {g : K} {Y : ι → PowerSeries K} {H : Finset ι}

def singleStatistic (A : ℕ → PowerSeries K) (Y : ι → PowerSeries K) (H : Finset ι)
    (m : ℕ) (g : K) :=
  singleMain (headPoly A 0 m) (headPoly A 1 m) m g (D (J Y 1) H)
    (V (J Y 0) (J Y 1) H) (coeff 2 (Vseries Y H))

theorem paper_single_sign (hA : ∀ k ≤ m, Cap (A k) 1) (ht : ‖coeff 0 (A m)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 4 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) :
    let R := fun i => singleRoots g A m (Y i)
    (∀ i ∈ H, (R i).card = 2*m ∧ (R i).Nodup ∧
      ∀ x, x ∈ R i ↔ ‖x‖ ≤ 1 ∧
        (∑ k ∈ range (m+1), value (A k) ((g*x)^2)*(x^2)^k) =
          value (Y i) (g*x)) ∧
    ∀ l : ι → List K, (∀ i ∈ H, ↑(l i) = R i) →
      (let Z := ∑ i ∈ H, orient (l i)
       ‖Z^2+Z-singleStatistic A Y H m g‖ ≤ ‖g‖^2 ∧
       Near ‖g‖ (∑ i ∈ H, theta (l i)) (g⁻¹*(D (J Y 1) H*S (rev m (headPoly A 0 m)) m))) := by
  have h (i) (hi : i ∈ H) := single_sheet hA ht (hy i hi) (hc i hi) hm he hg hg'
  refine ⟨fun i hi => ⟨(h i hi).1,(h i hi).2.1,(h i hi).2.2.1⟩,?_⟩
  intro l hl
  have h1 (i) (hi : i ∈ H) := (h i hi).2.2.2 (l i) (hl i hi)
  have hc' (i) (hi : i ∈ H) : J Y 1 i ≠ 0 :=
    norm_ne_zero_iff.mp ((hc i hi).trans_ne one_ne_zero)
  constructor
  · have hs : (∑ i ∈ H, orient (l i))^2 = ∑ i ∈ H, orient (l i)^2 :=
      map_sum (frobenius K 2) _ _
    rw [hs,← Finset.sum_add_distrib,singleStatistic,← single_sum _ _ _ _ _ _ hc']
    exact near_sum (sq_nonneg _) (fun i hi => (h1 i hi).1)
  rw [D,Finset.sum_mul,Finset.mul_sum]
  exact near_sum hg.le (fun i hi => (h1 i hi).2)

end CP20.Tate
