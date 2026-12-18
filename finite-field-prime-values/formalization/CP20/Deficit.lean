import CP20.Information

/-!
# Counting incidence solutions with nonzero tangent defect

If every tangent kernel has dimension ≤ r, our control costs q^r.
No uniform choice of a nonvanishing minor is needed.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Separation
variable {K ι α R : Type} [Field K] [Fintype K] [Fintype ι] [Fintype α]
variable [CommRing R] [Nontrivial R] [Algebra K R]

omit [Nontrivial R] in
theorem secant_deficit (x : α → ι → K) (hx : Function.Injective x)
    (E : α → α → (ι → K) →ₗ[K] R) {d r : ℕ}
    (hd : ∀ a w, Bounded x d (fun b => E a b w))
    (hi : ∀ a, Module.finrank K (E a a).ker ≤ r)
    (hz : ∀ a b, E a b (x b - x a) = 0) :
    Fintype.card α ≤ 2^Fintype.card ι *
      (Fintype.card K ^ r * 2^(Fintype.card ι + 2*(Fintype.card ι*d))) := by
  choose P hP hker using fun a => information_set (E a a).ker
  refine coordinate_slices x P (fun a => (hP a).trans (hi a)) ?_
  intro B W hb hw
  let L : (ι → K) →ₗ[K] (↥B → K) := LinearMap.pi (fun i => LinearMap.proj i.val)
  let s (a : ↥W) j (b : ↥W) := ((E a b).prod L) (Pi.single j 1)
  rw [← Fintype.card_coe]
  refine secant_bound (fun a : ↥W => x a) (hx.comp Subtype.val_injective) s ?_ ?_ ?_
  · intro a j ℓ
    let w : ι → K := Pi.single j 1
    obtain ⟨f,hf,he⟩ := (hd a w).functional (ℓ.comp (LinearMap.inl K R (↥B → K)))
    refine ⟨f + MvPolynomial.C (ℓ (0,L w)), (MvPolynomial.totalDegree_add _ _).trans
      (max_le hf (by simp)), ?_⟩
    intro b
    rw [map_add,MvPolynomial.eval_C,he,LinearMap.comp_apply,LinearMap.inl_apply,← map_add]
    simp [s,w]
  · intro a v hv
    unfold s at hv
    rw [linear_expansion] at hv
    refine hker a v (congrArg Prod.fst hv) ?_
    intro i hi
    rw [hb a a.property] at hi
    exact congrFun (congrArg Prod.snd hv) ⟨i,hi⟩
  · intro a b
    unfold s
    rw [linear_expansion]
    refine Prod.ext (hz a b) ?_
    ext i
    exact sub_eq_zero.mpr (hw b b.property a a.property i i.property)

theorem lowrank_incidence (x : α → ι → K) (hx : Function.Injective x)
    (Y M V : α → R) (L H G : (ι → K) →ₗ[K] R)
    {Y₀ M₀ V₀ : R} (hy : ∀ a, Y a = Y₀ + L (x a))
    (hm : ∀ a, M a = M₀ + H (x a)) (hv : ∀ a, V a = V₀ + G (x a))
    (Q : R[X]) (e : ℕ) (he : ∀ a, Q.eval (Y a) = (M a)^e * V a)
    {r : ℕ} (hi : ∀ a, Module.finrank K
      (divided Q e (Y a) (Y a) (M a) (M a) (V a) L H G).ker ≤ r) :
    Fintype.card α ≤ 2^Fintype.card ι *
      (Fintype.card K ^ r * 2^(Fintype.card ι + 2*(Fintype.card ι*max (Q.natDegree-1) e))) := by
  have hY : Bounded x 1 Y := by
    rw [show Y = (fun a => Y₀ + L (x a)) from funext hy]
    exact ((Bounded.const _).lift (Nat.zero_le _)).add (bounded_linear _)
  have hM : Bounded x 1 M := by
    rw [show M = (fun a => M₀ + H (x a)) from funext hm]
    exact ((Bounded.const _).lift (Nat.zero_le _)).add (bounded_linear _)
  let E (a b : α) := divided Q e (Y a) (Y b) (M a) (M b) (V a) L H G
  refine secant_deficit x hx E (fun a w =>
    divided_degree hY hM Q e (Y a) (M a) (V a) L H G w) hi ?_
  intro a b
  exact divided_pair Q e _ _ _ _ _ _ _ _ _ (x b-x a)
    (by rw [map_sub,hy a,hy b,add_sub_add_left_eq_sub])
    (by rw [map_sub,hm a,hm b,add_sub_add_left_eq_sub])
    (by rw [map_sub,hv a,hv b,add_sub_add_left_eq_sub]) (he a) (he b)

end CP20.Separation
