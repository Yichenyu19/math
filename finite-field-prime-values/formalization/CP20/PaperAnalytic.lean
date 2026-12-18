import CP20.PolydiscDeform

/-!
# CP20 §7: integral analytic dependence of the two disc traces

The first result allows arbitrary analytic coefficient families with a
uniformly vanishing tail. The second constructs the parameter family from
arbitrary finite directions in the restricted-series algebra, with no prior
assumption of analyticity of the trace or of the prepared factor.
-/
noncomputable section
open PowerSeries
namespace CP20.Tate
variable {K σ : Type} [NormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [IsAlgClosed K] [CharP K 2] {d : ℕ} {η : ℝ}

theorem paper_integral_family {A : (σ → integers K) → PowerSeries K} {c : K}
    (ha : ∀ j, IntegralAnalytic (fun x => coeff j (A x))) (hp : ∀ x, Shape (A x) d η)
    (hd : 0 < d) (he : 2 ∣ d) (hf : UniformTail A) (hc : ‖c‖ = 1)
    (ht : ∀ x, Near η (coeff d (A x)) c) :
    (∃! F, Represents F (fun x => discP (A x) d)) ∧
    (∃! G, Represents G (fun x => discS (A x) d)) := by
  have h0 := hp (fun _ => 0)
  obtain ⟨h1,h2⟩ := analytic_family (fun j => analytic_iff.mp (ha j)) hp hd he hf hc ht
    h0.nonneg h0.small
  exact ⟨h1.analytic.unique,h2.analytic.unique⟩

theorem paper_integral_analytic [Fintype σ] {A : PowerSeries K} {E : σ → PowerSeries K}
    (ha : Shape A d η) (hd : 0 < d) (he : 2 ∣ d)
    (hc : ∀ i n, ‖coeff n (E i)‖ ≤ 1)
    (hs : ∀ i n, d ≤ n → ‖coeff n (E i)‖ ≤ η)
    (hf : ∀ i, Fades (E i)) :
    (∀ x, Shape (deform A E x) d η) ∧
    (∃! F, Represents F (fun x => discP (deform A E x) d)) ∧
    (∃! G, Represents G (fun x => discS (deform A E x) d)) := by
  have h : Directions E d η := ⟨hc,hs,hf⟩
  exact ⟨h.shape ha,paper_integral_family (fun j => (h.coefficients ha j).analytic)
    (h.shape ha) hd he (h.tail ha.vanish) ha.top (h.top ha.nonneg A)⟩

end CP20.Tate
