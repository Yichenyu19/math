import History
import Mathlib.Analysis.Convex.Independent

/- FX014. Real chronological flight words bracket every secant between its
post-kick starting slope and its pre-kick terminal slope. A strictly positive
margin transfers each supporting line to the physical centers; the conclusion
is mathlib's ConvexIndependent ℝ, not an unconnected boolean predicate. -/
noncomputable section
open FX013 FX013.Cross FX014.History Set
namespace FX014.Exposure

def forward : List Action → Prop
  | [] => True
  | .flight t :: xs => 0 ≤ t ∧ forward xs
  | .site _ :: xs => forward xs

theorem travel_nonneg (xs : List Action) (hf : forward xs) : 0 ≤ travel xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    cases a with
    | site _ => exact ih hf
    | flight t => exact add_nonneg hf.1 (ih hf.2)

theorem flight_bracket (e j : ℝ) (hj : 0 ≤ j) (xs : List Action) (hf : forward xs)
    (z : Phase) : let q := run (xs.map (ev e j)) z
      z.1 + travel xs * z.2 ≤ q.1 ∧ q.1 ≤ z.1 + travel xs * q.2 := by
  induction xs generalizing z with
  | nil => simp [run, travel]
  | cons a xs ih =>
    cases a with
    | flight t =>
      have hi := ih hf.2 (flight t z)
      have hs := slope_run e j hj xs (flight t z)
      have hmul := mul_le_mul_of_nonneg_left hs hf.1
      change z.1 + (t+travel xs)*z.2 ≤ (run (xs.map (ev e j)) (flight t z)).1 ∧
        (run (xs.map (ev e j)) (flight t z)).1 ≤
          z.1 + (t+travel xs)*(run (xs.map (ev e j)) (flight t z)).2
      constructor
      · have hlo : z.1 + t*z.2 + travel xs*z.2 ≤ (run (xs.map (ev e j)) (flight t z)).1 := hi.1
        linarith only [hlo, add_mul t (travel xs) z.2]
      · have hhi : (run (xs.map (ev e j)) (flight t z)).1 ≤
            z.1 + t*z.2 + travel xs*(run (xs.map (ev e j)) (flight t z)).2 := hi.2
        change t*z.2 ≤ t*(run (xs.map (ev e j)) (flight t z)).2 at hmul
        linarith only [hhi,hmul,add_mul t (travel xs) (run (xs.map (ev e j)) (flight t z)).2]
    | site y =>
      let z' := kick y e j z
      have hi := ih hf z'
      have hs : z.2 ≤ z'.2 := slope_step e j hj (.site y) z
      have hmul := mul_le_mul_of_nonneg_left hs (travel_nonneg xs hf)
      change z.1 + travel xs*z.2 ≤ (run (xs.map (ev e j)) z').1 ∧
        (run (xs.map (ev e j)) z').1 ≤ z.1 + travel xs*(run (xs.map (ev e j)) z').2
      exact ⟨(add_le_add_left hmul z.1).trans hi.1, hi.2⟩

/-- Perturbing a longitudinally spaced scattering chain by vertical errors
of at most e preserves every strictly supporting midpoint slope. -/
theorem centers_convex {ι : Type*} (x y Y s : ι → ℝ) (h e j : ℝ)
    (hj : 0 ≤ j) (margin : 4*e < h*j)
    (herr : ∀ i, |y i-Y i| ≤ e)
    (word : ∀ i k, x i < x k → ∃ xs : List Action, forward xs ∧
      travel xs = x k-x i ∧ h ≤ x k-x i ∧
      run (xs.map (ev e j)) (Y i,s i+j) = (Y k,s k))
    (distinct : Function.Injective x) :
    ConvexIndependent ℝ (fun i => (x i,y i)) := by
  classical
  have sec (i k : ι) (hlt : x i < x k) :
      h ≤ x k-x i ∧ Y i + (x k-x i)*(s i+j) ≤ Y k ∧
      Y k ≤ Y i + (x k-x i)*s k := by
    obtain ⟨xs,hf,hd,hgap,horbit⟩ := word i k hlt
    have hh := flight_bracket e j hj xs hf (Y i,s i+j)
    dsimp only at hh
    rw [horbit, hd] at hh
    exact ⟨hgap,hh⟩
  let L (i : ι) : (ℝ×ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.snd ℝ ℝ ℝ - (s i+j/2) • LinearMap.fst ℝ ℝ ℝ
  have exposed (i k : ι) (hne : k ≠ i) :
      L i (x i,y i) < L i (x k,y k) := by
    change y i - (s i+j/2)*x i < y k - (s i+j/2)*x k
    obtain ⟨hi0,hi1⟩ := abs_le.mp (herr i)
    obtain ⟨hk0,hk1⟩ := abs_le.mp (herr k)
    rcases lt_or_gt_of_ne (fun eq : x i = x k => hne (distinct eq).symm) with hlt | hgt
    · obtain ⟨hg,hl,_⟩ := sec i k hlt
      nlinarith [mul_le_mul_of_nonneg_right hg hj]
    · obtain ⟨hg,_,hu⟩ := sec k i hgt
      nlinarith [mul_le_mul_of_nonneg_right hg hj]
  intro A i hi
  by_contra hn
  let U := {p : ℝ×ℝ | L i (x i,y i) < L i p}
  have hU : Convex ℝ U := convex_halfSpace_gt (L i).isLinear _
  have hsub : (fun i => (x i,y i)) '' A ⊆ U := by
    rintro _ ⟨k,hk,rfl⟩
    exact exposed i k (fun h => hn (h ▸ hk))
  exact (lt_irrefl (L i (x i,y i))) ((convexHull_min hsub hU) hi)

#print axioms flight_bracket
#print axioms centers_convex
end FX014.Exposure
