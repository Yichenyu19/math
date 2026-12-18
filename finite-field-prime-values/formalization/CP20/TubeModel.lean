import CP20.FiberCorrection

/-!
# The input to the whole-tube comparison, stated in terms of coefficient errors

No hypothesis on trace variation, approximate linearity of a trace or
monodromy is part of this input.
-/
noncomputable section
open PowerSeries IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] {A E : PowerSeries K} {d : ℕ} {δ : ℝ} {x : K}

def levelSeries (F : K[X]) (y x : K) : PowerSeries K := ((F-Polynomial.C (x*y):K[X]):PowerSeries K)

structure TubeApprox (A E : PowerSeries K) (d : ℕ) (δ : ℝ) where
  F : K[X]
  G : K[X]
  M : K → K[X]
  y : K
  z : K
  peak : PeakLevel F d
  even : 2 ∣ d
  degree : G.natDegree ≤ d+1
  unit : ‖y‖ ≤ 1
  small : δ < 1
  base : Fades A
  direction : Fades E
  near : ∀ x : K, ‖x‖ ≤ 1 → Cap (A+C x*E-levelSeries F y x) δ
  second : ∀ x : K, ‖x‖ ≤ 1 → Cap (A+C x*E-levelSeries F y x -
    (correctionPoly F G (M x) (x*y) (x*z):PowerSeries K)) (δ^2)

theorem TubeApprox.nonneg (h : TubeApprox A E d δ) : 0 ≤ δ := (h.near 0 (by simp)).nonneg

theorem TubeApprox.shift (h : TubeApprox A E d δ) (hx : ‖x‖ ≤ 1) : ‖x*h.y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans h.unit

theorem TubeApprox.diff_fades (h : TubeApprox A E d δ) (x : K) :
    Fades (A+C x*E-levelSeries h.F h.y x) :=
  (h.base.add (h.direction.scale x)).sub (fades_poly _)

variable [IsUltrametricDist K]

theorem TubeApprox.shape (h : TubeApprox A E d δ) (hx : ‖x‖ ≤ 1) : Shape (A+C x*E) d δ := by
  have hs : Shape (levelSeries h.F h.y x) d 0 := (h.peak.fiber (h.shift hx)).shape
  have ht := hs.perturbed (h.diff_fades x) (h.near x hx) h.small
  rwa [add_sub_cancel,max_eq_right h.nonneg] at ht

theorem TubeApprox.origin (h : TubeApprox A E d δ) : Shape A d δ := by
  simpa only [map_zero,zero_mul,add_zero] using h.shape (x:=0) (by simp)

theorem TubeApprox.control (h : TubeApprox A E d δ) :
    Cap E 1 ∧ ∀ n, d ≤ n → ‖coeff n E‖ ≤ δ := by
  have h1 : Shape (A+E) d δ := by
    simpa only [map_one,one_mul] using h.shape (x:=1) norm_one.le
  have hb := h1.bounded.sub h.origin.bounded
  rw [add_sub_cancel_left,max_self] at hb
  refine ⟨hb,?_⟩
  have hh := (h.near 1 norm_one.le).sub (h.near 0 (by simp))
  simp only [levelSeries,Polynomial.coe_sub,Polynomial.coe_C,one_mul,zero_mul,map_zero,
    map_one,add_zero,sub_zero,max_self] at hh
  intro n hn
  have he := hh n
  have hn' := h.peak.positive.trans_le hn
  simp only [map_sub,map_add,coeff_C,ite_eq_right hn'.ne',sub_zero] at he
  rwa [sub_sub_sub_cancel_right,add_sub_cancel_left] at he

end CP20.Tate
