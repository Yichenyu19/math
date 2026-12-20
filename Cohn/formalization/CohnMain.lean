import CohnPresentation
import CohnTruncated

/-! Cohn 猜想。外层没有额外的非零假设、有限范围上界或待证引理。 -/
noncomputable section
namespace Cohn

variable (k : Type*) [Field k] (p : ℕ) [hc : CharP k p]

abbrev L := Presented (y k p 1) (y k p 0) (y k p 2)

def obstruction : L k p := element (y k p 1) (y k p 0) (y k p 2) (weights k p) p

include hc

theorem nonzero (hp : p.Prime) : obstruction k p ≠ 0 :=
  element_ne_zero _ _ _ (weights k p) p hp.two_le (p_zero k p) (weights_spec k p)
    (monomial_survives k p hp.two_le)

theorem all_maps_kill (hp : p.Prime) {T : Type*} [Ring T] [Algebra (Trunc k p) T]
    (f : L k p →ₗ⁅Trunc k p⁆ T) : f (obstruction k p) = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  exact killed _ _ _ (weights k p) p (p_zero k p) (weights_spec k p)
    (y_pow k p 1) (y_pow k p 0) (y_pow k p 2) f

theorem no_embedding (hp : p.Prime) {T : Type*} [Ring T] [Algebra (Trunc k p) T]
    (f : L k p →ₗ⁅Trunc k p⁆ T) : ¬ Function.Injective f :=
  fun h ↦ nonzero k p hp (h ((all_maps_kill k p hp f).trans f.map_zero.symm))

theorem conjecture (hp : p.Prime) :
    obstruction k p ≠ 0 ∧
    UniversalEnvelopingAlgebra.ι (Trunc k p) (obstruction k p) = 0 ∧
    ¬ Function.Injective (UniversalEnvelopingAlgebra.ι (Trunc k p) (L := L k p)) :=
  ⟨nonzero k p hp, all_maps_kill k p hp _, no_embedding k p hp _⟩

end Cohn

