import CP20.Separators
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# An elementary point bound via divided differences

The entries in the divided-difference matrix can be vector valued.
A left inverse at a given point compresses any rectangular system to
a square matrix. Its determinant is a polynomial separator. The method
requires no intersection multiplicities or algebraic closure.
-/
noncomputable section
open scoped Classical
open MvPolynomial
namespace CP20.Separation
variable {K ι α V : Type} [Field K] [Fintype ι] [Fintype α]
variable [AddCommGroup V] [Module K V]

theorem det_degree {M : Matrix ι ι (MvPolynomial ι K)} {d : ℕ}
    (h : ∀ i j, (M i j).totalDegree ≤ d) :
    (M.det).totalDegree ≤ Fintype.card ι*d := by
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : K →+* MvPolynomial ι K),totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ
    (fun i => (M (σ i) i).totalDegree) d (fun i _ => h (σ i) i)

/-- The rectangular secant map has independent columns on the
diagonal. It kills the displacement vector to every other solution. -/
theorem secant_bound (x : α → ι → K) (hx : Function.Injective x)
    (s : α → ι → α → V) {d : ℕ}
    (hd : ∀ a j, ∀ ℓ : V →ₗ[K] K, ∃ f : MvPolynomial ι K,
      f.totalDegree ≤ d ∧ ∀ b, eval (x b) f = ℓ (s a j b))
    (hi : ∀ a, ∀ v : ι → K, (∑ j, v j • s a j a) = 0 → v = 0)
    (hz : ∀ a b, (∑ j, (x b j-x a j) • s a j b) = 0) :
    Fintype.card α ≤ 2^(Fintype.card ι+2*(Fintype.card ι*d)) := by
  let L := fun a => Fintype.linearCombination K (fun j => s a j a)
  have hker (a : α) : (L a).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    exact hi a v (by rwa [← Fintype.linearCombination_apply])
  choose g hg using fun a => LinearMap.exists_leftInverse_of_injective (L a) (hker a)
  let ℓ := fun a i => (LinearMap.proj i).comp (g a)
  choose f hf he using fun a i j => hd a j (ℓ a i)
  let M (a : α) : Matrix ι ι (MvPolynomial ι K) := Matrix.of (f a)
  have hm (a b : α) (v : ι → K) :
      ((eval (x b)).mapMatrix (M a)).mulVec v = g a (∑ j, v j • s a j b) := by
    ext i
    rw [Matrix.mulVec,dotProduct,map_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,show M a i j = f a i j from rfl,
      he,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
    rfl
  refine separator_bound x (fun a => (M a).det)
    (fun a => det_degree (fun i j => hf a i j)) ?_ ?_
  · intro a hh
    rw [RingHom.map_det,← Matrix.exists_mulVec_eq_zero_iff] at hh
    obtain ⟨v,hv,hv'⟩ := hh
    have hh := LinearMap.congr_fun (hg a) v
    change g a (L a v) = v at hh
    rw [hm,← Fintype.linearCombination_apply] at hv'
    exact hv (hh.symm.trans hv')
  · intro a b hab
    rw [RingHom.map_det,← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨x b-x a,sub_ne_zero.mpr (hx.ne (Ne.symm hab)),?_⟩
    rw [hm]
    simp only [Pi.sub_apply,hz,map_zero]

end CP20.Separation
