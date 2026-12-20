import Mathlib.Algebra.Lie.Basic
import Mathlib.Tactic.Ring

/-! 四个坐标上的可解李代数。关系向量是中心元，最后坐标为零。 -/

noncomputable section
namespace Cohn

variable {K : Type*} [CommRing K] (α β γ : K)

def W (_α _β _γ : K) := K × K × K × K

namespace W

instance : AddCommGroup (W α β γ) := inferInstanceAs (AddCommGroup (K × K × K × K))
instance : Module K (W α β γ) := inferInstanceAs (Module K (K × K × K × K))

lemma add_coords (x y : W α β γ) :
    x + y = (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2) := rfl

lemma sub_coords (x y : W α β γ) :
    x - y = (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2) := rfl

lemma scale_coords (r : K) (x : W α β γ) :
    r • x = (r * x.1, r * x.2.1, r * x.2.2.1, r * x.2.2.2) := rfl

def E (z : K) : W α β γ := (0, 0, 0, z)

def form (u v : W α β γ) : K :=
  γ * (u.2.1 * v.1 - u.1 * v.2.1) +
  α * (u.2.2.1 * v.1 - u.1 * v.2.2.1) -
  β * (u.2.2.1 * v.2.1 - u.2.1 * v.2.2.1) -
  (γ * u.2.1 + α * u.2.2.1) * v.2.2.2 +
  (γ * v.2.1 + α * v.2.2.1) * u.2.2.2

lemma E_zero : E α β γ 0 = 0 := rfl

lemma E_add (z t : K) : E α β γ (z + t) = E α β γ z + E α β γ t := by
  change ((0, 0, 0, z + t) : K × K × K × K) = (0, 0, 0, z) + (0, 0, 0, t)
  simp [Prod.mk_add_mk]

lemma smul_E (r z : K) : r • E α β γ z = E α β γ (r * z) := by
  change r • ((0, 0, 0, z) : K × K × K × K) = (0, 0, 0, r * z)
  simp

instance : Bracket (W α β γ) (W α β γ) := ⟨fun u v ↦ E α β γ (form α β γ u v)⟩

lemma bracket (u v : W α β γ) : ⁅u, v⁆ = E α β γ (form α β γ u v) := rfl

instance : LieRing (W α β γ) where
  add_lie x y z := by
    rw [bracket, bracket, bracket, ← E_add]
    congr 1
    rw [add_coords]
    simp only [form]
    ring
  lie_add x y z := by
    rw [bracket, bracket, bracket, ← E_add]
    congr 1
    rw [add_coords]
    simp only [form]
    ring
  lie_self x := by
    rw [bracket, ← E_zero α β γ]
    congr 1
    unfold form
    ring
  leibniz_lie x y z := by
    simp only [bracket, ← E_add]
    congr 1
    simp only [form, E]
    ring

instance : LieAlgebra K (W α β γ) where
  lie_smul r x y := by
    rw [bracket, bracket, smul_E]
    congr 1
    rw [scale_coords]
    simp only [form]
    ring


def q1 : W α β γ := (1, 0, 0, 0)
def q2 : W α β γ := (0, 1, 0, 0)
def q3 : W α β γ := (0, 0, 1, 0)

def rel : W α β γ := γ • q3 α β γ - (α • q2 α β γ + β • q1 α β γ)

lemma rel_eq : rel α β γ = (-β, -α, γ, 0) := by
  simp [rel, scale_coords, add_coords, sub_coords, q1, q2, q3]

lemma central (x : W α β γ) : ⁅x, rel α β γ⁆ = 0 := by
  rw [bracket, ← E_zero α β γ]
  congr 1
  rw [rel_eq]
  simp only [form]
  ring

def A := α • q2 α β γ
def B := β • q1 α β γ

lemma BA : ⁅B α β γ, A α β γ⁆ = E α β γ (-(α * β * γ)) := by
  rw [bracket]
  congr 1
  simp only [A, B, scale_coords, q1, q2, form]
  ring

lemma AE (z : K) : ⁅A α β γ, E α β γ z⁆ = E α β γ (-(α * γ) * z) := by
  rw [bracket]
  congr 1
  simp only [A, scale_coords, q2, form, E]
  ring

lemma BE (z : K) : ⁅B α β γ, E α β γ z⁆ = 0 := by
  rw [bracket, ← E_zero α β γ]
  congr 1
  simp [B, scale_coords, q1, form, E]

end W
end Cohn

