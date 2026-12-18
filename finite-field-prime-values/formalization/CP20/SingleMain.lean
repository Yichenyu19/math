import CP20.SingleTrace

/-!
# Main terms for the separated sign, including the non-scalar derivative
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K ι : Type} [NormedField K] [CharP K 2]
variable {F L : K[X]} {m : ℕ} {g y u : K}

def leadingPart (F : K[X]) (m : ℕ) (g d v : K) :=
  (g⁻¹)^2 * (d^2*P (rev m F) m + v*S (rev m F) m)

def singleRest (F L : K[X]) (m : ℕ) (d v w : K) :=
  d^2*dotP F (Polynomial.X*L) + v*dotS F (Polynomial.X*L) + w*Tzero (rev m F) m

def singleMain (F L : K[X]) (m : ℕ) (g d v w : K) :=
  leadingPart F m g d v + singleRest F L m d v w

theorem single_sum (F L : K[X]) (m : ℕ) (g : K) (H : Finset ι) (Y : ι → PowerSeries K)
    (hc : ∀ i ∈ H, J Y 1 i ≠ 0) :
    (∑ i ∈ H, singleMain F L m g (J Y 1 i)⁻¹
      (J Y 0 i/(J Y 1 i)^2) (J Y 2 i/(J Y 1 i)^2)) =
    singleMain F L m g (D (J Y 1) H) (V (J Y 0) (J Y 1) H) (coeff 2 (Vseries Y H)) := by
  have h (f : ι → K) : (∑ i ∈ H, f i)^2 = ∑ i ∈ H, f i^2 := map_sum (frobenius K 2) _ _
  rw [V_second hc]
  simp only [singleMain,leadingPart,singleRest,D,V,Finset.mul_sum,Finset.sum_mul,h,
    Finset.sum_add_distrib,mul_add]

variable [IsAlgClosed K] [IsUltrametricDist K] [CompleteSpace K]

theorem single_both (h : PeakLevel (singleBase F y u) m) (hu : u ≠ 0)
    (hf : PeakLevel F m) (hy : ‖y‖ ≤ 1) (he : 2 ∣ m) (hd : L.natDegree ≤ m)
    (hg : g ≠ 0) (b : K) (M : K[X]) :
    (g⁻¹)^2*(discP (singleBase F y u:PowerSeries K) m +
      discResponse (singleBase F y u:PowerSeries K)
        (singleCorrection F L M y u (g^2) b:PowerSeries K) m) =
    singleMain F L m g u (y*u^2) (b*u^2) := by
  rw [single_P h hu hf hy he,single_response h hu hf.degree hf.positive he hd,
    singleMain,leadingPart,singleRest,CharTwo.sub_eq_add]
  field_simp

end CP20.Tate
