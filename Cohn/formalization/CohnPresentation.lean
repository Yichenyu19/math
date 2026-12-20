import CohnEvaluation
import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.CharP.Basic

/-! 单关系李代数及非零核元。直接用中心直线的原像控制关系生成的整个李理想。 -/
noncomputable section
namespace Cohn

variable {K : Type*} [CommRing K] (α β γ : K)

abbrev F (K : Type*) [CommRing K] := FreeLieAlgebra K (Fin 3)
abbrev x (K : Type*) [CommRing K] (i : Fin 3) : F K := FreeLieAlgebra.of K i

def relation : F K := γ • x K 2 - (α • x K 1 + β • x K 0)

def relations : LieIdeal K (F K) :=
  LieSubmodule.lieSpan K (F K) {relation α β γ}

abbrev Presented := F K ⧸ relations α β γ

def proj : F K →ₗ⁅K⁆ Presented α β γ where
  toLinearMap := (relations α β γ).toSubmodule.mkQ
  map_lie' := fun {x y} ↦ LieSubmodule.Quotient.mk_bracket (relations α β γ) x y

lemma proj_zero (z : F K) : proj α β γ z = 0 ↔ z ∈ relations α β γ :=
  LieSubmodule.Quotient.mk_eq_zero' (N := relations α β γ) (m := z)

def gen (i : Fin 3) : Presented α β γ := proj α β γ (x K i)

lemma equation : γ • gen α β γ 2 = α • gen α β γ 1 + β • gen α β γ 0 := by
  have h : proj α β γ (relation α β γ) = 0 := by
    apply (proj_zero α β γ _).mpr
    exact LieSubmodule.subset_lieSpan (Set.mem_singleton _)
  unfold relation at h
  rw [LieHom.map_sub, LieHom.map_add, LieHom.map_smul, LieHom.map_smul, LieHom.map_smul] at h
  exact sub_eq_zero.mp h

open W

def values (i : Fin 3) : W α β γ :=
  if i = 0 then q1 α β γ else if i = 1 then q2 α β γ else q3 α β γ

def evaluate : F K →ₗ⁅K⁆ W α β γ := FreeLieAlgebra.lift K (values α β γ)

lemma evaluate_x (i : Fin 3) : evaluate α β γ (x K i) = values α β γ i :=
  FreeLieAlgebra.lift_of_apply (R := K) (values α β γ) i

lemma evaluate_relation : evaluate α β γ (relation α β γ) = rel α β γ := by
  simp only [relation, LieHom.map_sub, LieHom.map_add, LieHom.map_smul, evaluate_x]
  rfl

private def preimageLine : LieIdeal K (F K) where
  carrier := {u | ∃ c : K, evaluate α β γ u = c • rel α β γ}
  zero_mem' := ⟨0, by rw [LieHom.map_zero, zero_smul]⟩
  add_mem' := by
    rintro u v ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, by rw [LieHom.map_add, hc, hd, add_smul]⟩
  smul_mem' := by
    rintro r u ⟨c, hc⟩
    exact ⟨r * c, by rw [LieHom.map_smul, hc, mul_smul]⟩
  lie_mem := by
    rintro u v ⟨c, hc⟩
    exact ⟨0, by rw [LieHom.map_lie, hc, lie_smul, central, smul_zero, zero_smul]⟩

lemma fourth_vanishes {z : F K} (hz : proj α β γ z = 0) :
    (evaluate α β γ z).2.2.2 = 0 := by
  have hi : relations α β γ ≤ preimageLine α β γ := by
    apply LieSubmodule.lieSpan_le.mpr
    rintro u (rfl : u = relation α β γ)
    exact ⟨1, by rw [evaluate_relation, one_smul]⟩
  obtain ⟨c, hc⟩ := hi ((proj_zero α β γ z).mp hz)
  rw [hc, scale_coords, rel_eq]
  exact mul_zero c

def element (w : ℕ → K) (p : ℕ) : Presented α β γ :=
  jac w p (α • gen α β γ 1) (β • gen α β γ 0)

lemma element_ne_zero (w : ℕ → K) (p : ℕ) (hp : 2 ≤ p) (hc : (p : K) = 0)
    (hw : ∀ i, i + 1 < p → w i * ((i + 1 : ℕ) : K) = 1)
    (hm : α ^ (p - 1) * β * γ ^ (p - 1) ≠ 0) :
    element α β γ w p ≠ 0 := by
  intro h
  let z := jac w p (α • x K 1) (β • x K 0)
  have hz : proj α β γ z = 0 := by
    dsimp only [z]
    rw [map_jac, LieHom.map_smul, LieHom.map_smul]
    exact h
  have e := fourth_vanishes α β γ hz
  have he : evaluate α β γ z = jac w p (A α β γ) (B α β γ) := by
    dsimp only [z]
    rw [map_jac, LieHom.map_smul, LieHom.map_smul, evaluate_x, evaluate_x]
    rfl
  rw [he, model_jac α β γ w p hp hc hw] at e
  change (-1 : K) ^ (p - 2) * (α ^ (p - 1) * β * γ ^ (p - 1)) = 0 at e
  exact hm ((isUnit_one.neg.pow (p - 2)).mul_right_eq_zero.mp e)


theorem killed {T : Type*} [Ring T] [Algebra K T] (w : ℕ → K) (p : ℕ)
    [hp : Fact p.Prime] (hc : (p : K) = 0)
    (hw : ∀ i, i + 1 < p → w i * ((i + 1 : ℕ) : K) = 1)
    (hα : α ^ p = 0) (hβ : β ^ p = 0) (hγ : γ ^ p = 0)
    (f : Presented α β γ →ₗ⁅K⁆ T) : f (element α β γ w p) = 0 := by
  nontriviality T
  letI : CharP T p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (algebraMap K T) p, hc, map_zero])
  unfold element
  rw [map_jac]
  have h := jac_expansion (f (α • gen α β γ 1)) (f (β • gen α β γ 0)) p w hw
  rw [← LieHom.map_add, ← equation] at h
  simp only [LieHom.map_smul, smul_pow, hα, hβ, hγ, zero_smul, add_zero] at h
  simpa only [LieHom.map_smul] using h

end Cohn

