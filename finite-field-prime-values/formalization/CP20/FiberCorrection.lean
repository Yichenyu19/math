import CP20.AffineFiber

/-!
# Applying the first variation to an affine fibre model

The arbitrary multiple of the level polynomial drops out at *every*
root of the model, with the same multiplicities in all traces.
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2] {F G : K[X]} {d : ℕ} {y x z : K}

def correctionPoly (F G M : K[X]) (y z : K) :=
  G + Polynomial.C z*Polynomial.X + M*(F-Polynomial.C y)

theorem PeakLevel.correction (h : PeakLevel F d) (he : 2 ∣ d) (hy : ‖y‖ ≤ 1)
    (G M : K[X]) (z : K) :
    discResponse ((F-Polynomial.C y:K[X]):PowerSeries K)
      (correctionPoly F G M y z:PowerSeries K) d =
    evalSum (discRoots ((F-Polynomial.C y:K[X]):PowerSeries K) d)
      (G*Polynomial.derivative F) + z*Tzero (rev d F) d := by
  let Q := F-Polynomial.C y
  let l := discRoots (Q:PowerSeries K) d
  have hl : (↑l : Multiset K) = Q.roots := (h.fiber hy).actual
  obtain ⟨p⟩ := (h.fiber hy).shape.factor
  rw [← Tzero_trace hl h.degree h.positive he,discResponse,variationList,evalSum,
    ← List.sum_map_mul_left,← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  have hh := p.root_unit hr
  have hz : (F-Polynomial.C y).eval r = 0 := Polynomial.isRoot_of_mem_roots
    (by rw [← hl];exact Multiset.mem_coe.mpr hr)
  rw [derivative_coe,value_poly _ hh,value_poly _ hh,Polynomial.derivative_sub,
    Polynomial.derivative_C,sub_zero,correctionPoly,Polynomial.eval_add,Polynomial.eval_mul,
    hz,mul_zero,add_zero,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_mul]
  ring

theorem PeakLevel.affine_response (h : PeakLevel F d) (he : 2 ∣ d)
    (hg : G.natDegree ≤ d+1) (hy : ‖y‖ ≤ 1) (z : K) (M : K → K[X]) :
    ∃ a c : K, ∀ x : K, ‖x‖ ≤ 1 →
      discResponse ((F-Polynomial.C (x*y):K[X]):PowerSeries K)
        (correctionPoly F G (M x) (x*y) (x*z):PowerSeries K) d = a+c*x := by
  obtain ⟨a,c,hc⟩ := Tate.affine_response h.degree he h.positive hg
  refine ⟨a,y*c+z*Tzero (rev d F) d,?_⟩
  intro x hx
  have hu : ‖x*y‖ ≤ 1 := by rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  rw [h.correction he hu,hc _ _ (h.fiber hu).actual]
  ring

end CP20.Tate
