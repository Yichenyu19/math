import CP20.MultivariateGrid

/-!
# Full polydisc Gauss control, including arbitrary index types
-/
noncomputable section
open Finset
namespace CP20.Tate
variable {K σ : Type} [NormedField K] [IsUltrametricDist K] {b : ℝ}
variable {f : (σ → integers K) → K} {P Q : MvPolynomial σ K}

def liftPoint (x : σ → integers K) : σ → K := fun i => x i

theorem mon_bound (x : σ → integers K) (m : σ →₀ ℕ) :
    ‖monValue (liftPoint x) m‖ ≤ 1 := by
  rw [monValue,norm_prod]
  apply Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (x i).property

theorem PolyApprox.realize (h : PolyApprox id f) (hb : 0 < b) :
    ∃ P : MvPolynomial σ K, ∀ x, Near b (f x) (MvPolynomial.eval (liftPoint x) P) := by
  obtain ⟨p,hp⟩ := h b hb
  refine ⟨MvPolynomial.map (integers K).subtype p,?_⟩
  intro x
  have hh := hp x
  rw [evalIntegral,RingHom.comp_apply,MvPolynomial.map_eval] at hh
  exact hh

omit [IsUltrametricDist K] in
theorem eval_extended (P : MvPolynomial σ K) (x : σ → K) (s : Finset (σ →₀ ℕ))
    (hs : P.support ⊆ s) :
    MvPolynomial.eval x P = ∑ m ∈ s, P.coeff m * monValue x m := by
  rw [MvPolynomial.eval_eq]
  apply Finset.sum_subset hs
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm,zero_mul]

variable [IsAlgClosed K] [CharP K 2]

theorem polydisc_bound (h : ∀ x : σ → integers K, ‖MvPolynomial.eval (liftPoint x) P‖ ≤ b)
    (m : σ →₀ ℕ) : ‖P.coeff m‖ ≤ b := by
  have hh : GridBound (fun d => P.coeff d) P.support b := by
    intro x hx
    have he := h (fun i => ⟨x i,hx i⟩)
    rw [eval_extended _ _ _ (Finset.Subset.refl _)] at he
    exact he
  by_cases hm : m ∈ P.support
  · exact hh.point hm
  rw [MvPolynomial.notMem_support_iff.mp hm,norm_zero]
  exact (norm_nonneg _).trans (h (fun _ => 0))

theorem polydisc_near (hp : ∀ x, Near b (f x) (MvPolynomial.eval (liftPoint x) P))
    (hq : ∀ x, Near b (f x) (MvPolynomial.eval (liftPoint x) Q)) (m : σ →₀ ℕ) :
    Near b (P.coeff m) (Q.coeff m) := by
  rw [Near,← MvPolynomial.coeff_sub]
  apply polydisc_bound
  intro x
  rw [map_sub]
  exact (hp x).symm.trans (hq x)

end CP20.Tate
