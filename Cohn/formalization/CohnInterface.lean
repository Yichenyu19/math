import CohnMain

/-! 独立核对接口。证明表示的泛性质，并把李同态改写为普通线性映射和交换子。 -/
noncomputable section
namespace Cohn

section Presentation

variable {K : Type*} [CommRing K] (α β γ : K)
variable {M : Type*} [LieRing M] [LieAlgebra K M]

theorem presentation_universal (v : Fin 3 → M) (hv : γ • v 2 = α • v 1 + β • v 0) :
    ∃! f : Presented α β γ →ₗ⁅K⁆ M, ∀ i, f (gen α β γ i) = v i := by
  let e := FreeLieAlgebra.lift K v
  have h : relations α β γ ≤ e.ker := by
    apply LieSubmodule.lieSpan_le.mpr
    rintro u (rfl : u = relation α β γ)
    rw [SetLike.mem_coe, LieHom.mem_ker]
    simp only [e, relation, x, LieHom.map_sub, LieHom.map_smul, LieHom.map_add,
      FreeLieAlgebra.lift_of_apply, hv, sub_self]
  have h' : (relations α β γ).toSubmodule ≤ LinearMap.ker e.toLinearMap :=
    fun _ hu ↦ LieHom.mem_ker.mp (h hu)
  let u : Presented α β γ →ₗ[K] M := (relations α β γ).toSubmodule.liftQ e.toLinearMap h'
  have hu (z : F K) : u (proj α β γ z) = e z := rfl
  have hs : Function.Surjective (proj α β γ) :=
    (relations α β γ).toSubmodule.mkQ_surjective
  have hb : ∀ a b : Presented α β γ, u ⁅a, b⁆ = ⁅u a, u b⁆ := by
    intro a b
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨b, rfl⟩ := hs b
    rw [← LieHom.map_lie, hu, hu, hu, LieHom.map_lie]
  let f : Presented α β γ →ₗ⁅K⁆ M :=
    { toLinearMap := u, map_lie' := fun {a b} ↦ hb a b }
  have hf (i : Fin 3) : f (gen α β γ i) = v i := by
    change u (proj α β γ (x K i)) = _
    rw [hu]
    exact FreeLieAlgebra.lift_of_apply (R := K) v i
  refine ⟨f, hf, ?_⟩
  intro g hg
  have eq : g.comp (proj α β γ) = f.comp (proj α β γ) := by
    apply FreeLieAlgebra.hom_ext
    intro i
    exact (hg i).trans (hf i).symm
  apply LieHom.ext
  intro z
  obtain ⟨z, rfl⟩ := hs z
  exact LieHom.congr_fun eq z

end Presentation

theorem raw_no_embedding (k : Type*) [Field k] (p : ℕ) [CharP k p] (hp : p.Prime)
    {T : Type*} [Ring T] [Algebra (Trunc k p) T] (g : L k p →ₗ[Trunc k p] T)
    (hg : ∀ u v, g ⁅u, v⁆ = g u * g v - g v * g u) : ¬ Function.Injective g := by
  let f : L k p →ₗ⁅Trunc k p⁆ T :=
    { toLinearMap := g, map_lie' := fun {a b} ↦ hg a b }
  exact no_embedding k p hp f

end Cohn

