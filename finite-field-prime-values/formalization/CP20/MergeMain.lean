import CP20.MergeTrace

/-!
# Summation of the merged identity, exact in the residue coordinate
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K ι : Type} [NormedField K] [CharP K 2]
variable {F L : K[X]} {m : ℕ} {δ g y u : K}

def mergeMain (F L : K[X]) (m : ℕ) (δ g d v w : K) :=
  (δ^3/g*d*S (rev m F) m)^2 + δ^4*(d^2*dotP F L + v*dotS F L + w*S (rev m F) m)

theorem merged_sum (F L : K[X]) (m : ℕ) (δ g : K) (H : Finset ι) (Y : ι → PowerSeries K)
    (hc : ∀ i ∈ H, J Y 1 i ≠ 0) :
    (∑ i ∈ H, mergeMain F L m δ g (J Y 1 i)⁻¹
      (J Y 0 i/(J Y 1 i)^2) (J Y 2 i/(J Y 1 i)^2)) =
    mergeMain F L m δ g (D (J Y 1) H) (V (J Y 0) (J Y 1) H) (coeff 2 (Vseries Y H)) := by
  have h (f : ι → K) : (∑ i ∈ H, f i)^2 = ∑ i ∈ H, f i^2 := map_sum (frobenius K 2) _ _
  rw [V_second hc]
  simp only [mergeMain,D,V,Finset.mul_sum,Finset.sum_mul,h,Finset.sum_add_distrib,mul_add]

variable [IsAlgClosed K] [IsUltrametricDist K] [CompleteSpace K]

theorem merge_both (h : PeakLevel (mergeBase F δ y u) (2*m)) (hu : u ≠ 0)
    (hf : F.natDegree = m) (hm : 0 < m) (he : 2 ∣ m) (hd : L.natDegree ≤ m+1)
    (hg : g ≠ 0) (b : K) (M : K[X]) :
    (g⁻¹)^2*(discP (mergeBase F δ y u:PowerSeries K) (2*m) +
      discResponse (mergeBase F δ y u:PowerSeries K)
        (mergeCorrection F L M δ y u (g^2) b:PowerSeries K) (2*m)) =
    mergeMain F L m δ g u (y*u^2) (b*u^2) := by
  rw [merge_P h hu hf hm he,merge_response h hu hf hm he hd,mergeMain,CharTwo.sub_eq_add]
  field_simp

end CP20.Tate
