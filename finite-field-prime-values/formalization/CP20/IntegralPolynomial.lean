import CP20.ParameterAnalytic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# A concrete integral analytic ring: uniform approximation by integral polynomials
-/
noncomputable section
open PowerSeries IsUltrametricDist
namespace CP20.Tate
variable {K T σ : Type} [NormedField K] [IsUltrametricDist K]

def integers (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x : K | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by intro x hx;change ‖-x‖ ≤ 1;rw [norm_neg];exact hx
  add_mem' := by intro x y hx hy;exact (norm_add_le_max x y).trans (max_le hx hy)
  mul_mem' := by
    intro x y hx hy
    change ‖x*y‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

def evalIntegral (z : σ → integers K) : MvPolynomial σ (integers K) →+* K :=
  (integers K).subtype.comp (MvPolynomial.eval z)

def PolyApprox (z : T → σ → integers K) (f : T → K) : Prop :=
  ∀ ε > (0:ℝ), ∃ P : MvPolynomial σ (integers K), ∀ x, Near ε (f x) (evalIntegral (z x) P)

variable {z : T → σ → integers K} {f g : T → K}

theorem evalIntegral_bound (y : σ → integers K) (P : MvPolynomial σ (integers K)) :
    ‖evalIntegral y P‖ ≤ 1 := (MvPolynomial.eval y P).property

theorem PolyApprox.poly (z : T → σ → integers K) (P : MvPolynomial σ (integers K)) :
    PolyApprox z (fun x => evalIntegral (z x) P) :=
  fun _ h => ⟨P,fun _ => Near.refl h.le _⟩

theorem PolyApprox.coordinate (z : T → σ → integers K) (i : σ) :
    PolyApprox z (fun x => (z x i : K)) := by
  have h := PolyApprox.poly z (MvPolynomial.X i)
  simp only [evalIntegral,RingHom.comp_apply,MvPolynomial.eval_X] at h
  exact h

theorem PolyApprox.const (z : T → σ → integers K) (a : K) (ha : ‖a‖ ≤ 1) :
    PolyApprox z (fun _ => a) := by
  have h := PolyApprox.poly z (MvPolynomial.C ⟨a,ha⟩)
  simp only [evalIntegral,RingHom.comp_apply,MvPolynomial.eval_C] at h
  exact h

theorem PolyApprox.bound (h : PolyApprox z f) (x : T) : ‖f x‖ ≤ 1 := by
  obtain ⟨P,hp⟩ := h 1 zero_lt_one
  rw [← sub_add_cancel (f x) (evalIntegral (z x) P)]
  exact (norm_add_le_max _ _).trans (max_le (hp x) (evalIntegral_bound _ _))

theorem PolyApprox.add (hf : PolyApprox z f) (hg : PolyApprox z g) :
    PolyApprox z (fun x => f x + g x) := by
  intro ε hε
  obtain ⟨P,hp⟩ := hf ε hε
  obtain ⟨Q,hq⟩ := hg ε hε
  refine ⟨P+Q,fun x => ?_⟩
  rw [map_add]
  exact (hp x).add (hq x)

theorem PolyApprox.sub (hf : PolyApprox z f) (hg : PolyApprox z g) :
    PolyApprox z (fun x => f x - g x) := by
  intro ε hε
  obtain ⟨P,hp⟩ := hf ε hε
  obtain ⟨Q,hq⟩ := hg ε hε
  refine ⟨P-Q,fun x => ?_⟩
  rw [map_sub]
  exact (hp x).sub (hq x)

theorem PolyApprox.mul (hf : PolyApprox z f) (hg : PolyApprox z g) :
    PolyApprox z (fun x => f x * g x) := by
  intro ε hε
  obtain ⟨P,hp⟩ := hf ε hε
  obtain ⟨Q,hq⟩ := hg ε hε
  refine ⟨P*Q,fun x => ?_⟩
  rw [map_mul]
  exact (hp x).prod (hq x) (evalIntegral_bound _ _) (hg.bound _)

theorem PolyApprox.limit (h : ∀ ε > (0:ℝ), ∃ g, PolyApprox z g ∧ ∀ x, Near ε (f x) (g x)) :
    PolyApprox z f := by
  intro ε hε
  obtain ⟨g,hg,hs⟩ := h ε hε
  obtain ⟨P,hp⟩ := hg ε hε
  exact ⟨P,fun x => (hs x).trans (hp x)⟩

def analyticRing (z : T → σ → integers K) : UniformRing T K where
  Mem := PolyApprox z
  constant := PolyApprox.const z
  add := PolyApprox.add
  sub := PolyApprox.sub
  mul := PolyApprox.mul
  limit := PolyApprox.limit

end CP20.Tate
