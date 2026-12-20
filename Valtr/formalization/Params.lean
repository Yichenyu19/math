import Endgame
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- FX014. A single explicit choice works for the whole (nontrivial) regime
D >= 1, n >= D. This is honest real arithmetic, including extraction of a
positive cube root and the 2/3 exponent in its usual real-power notation. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace FX014.Params
def t (n D : ℝ) := (n/D)^((1:ℝ)/3)
def eps (t : ℝ) := 1/(262144*t)
def gap (t : ℝ) := 8*t
def jump (t : ℝ) := 1/(262144*t^2)

theorem root_spec (n D : ℝ) (hD : 1 ≤ D) (hn : D ≤ n) :
    1 ≤ t n D ∧ n = D*(t n D)^3 ∧ (t n D)^2 = (n/D)^((2:ℝ)/3) := by
  have hd : 0 < D := by linarith
  have hx : 1 ≤ n/D := (one_le_div hd).mpr hn
  have h0 : 0 ≤ n/D := by linarith
  have hcube : t n D ^ (3:ℕ) = n/D := by
    rw [t, ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  refine ⟨Real.one_le_rpow hx (by norm_num), ?_, ?_⟩
  · rw [hcube]
    field_simp
  · rw [t, ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num

theorem data (n D t : ℝ) (hD : 1 ≤ D) (ht : 1 ≤ t) (hcube : n = D*t^3) :
    0 < eps t ∧ eps t ≤ 1/8 ∧ 1 ≤ gap t ∧ 0 ≤ jump t ∧
    4*eps t < gap t*jump t ∧ eps t*t = 1/262144 ∧
    eps t*gap t = 1/32768 ∧ 2*D+2*eps t + 2*n*eps t*jump t ≤ 5*D := by
  have ht' : 0 < t := by linarith
  have hd : 0 ≤ D := by linarith
  have he : 0 < eps t := by dsimp [eps]; positivity
  have heu : eps t ≤ 1/8 := by
    unfold eps
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith
  have hm : gap t*jump t = 8*eps t := by
    dsimp [gap,jump,eps]
    field_simp
  have hne : n*eps t*jump t = D/(262144^2) := by
    rw [hcube]
    dsimp [jump,eps]
    field_simp
  refine ⟨he,heu,by dsimp [gap]; linarith,by dsimp [jump]; positivity,?_,?_,?_,?_⟩
  · rw [hm]; linarith
  · dsimp [eps]; field_simp
  · dsimp [eps,gap]; field_simp; norm_num
  · linarith only [show 2*n*eps t*jump t = 2*(n*eps t*jump t) by ring,
      hne, heu, hD, hd]

#print axioms root_spec
#print axioms data
end FX014.Params
