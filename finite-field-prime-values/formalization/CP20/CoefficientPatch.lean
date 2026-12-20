import CP20.IntegralPolynomial

/-!
# Integral polynomial dependence on the actual coefficients of restricted functions
-/
noncomputable section
open PowerSeries IsUltrametricDist Filter Topology
namespace CP20.Tate
variable {K T σ : Type} [NormedField K] [IsUltrametricDist K]
variable {A : T → PowerSeries K} {η : ℝ} {d : ℕ} {c : K} {ρ : ℕ → ℝ}

def Patch (K : Type) [NormedField K] (d : ℕ) (c : K) (η : ℝ) (ρ : ℕ → ℝ) :=
  {F : PowerSeries K // Shape F d η ∧ Near η (coeff d F) c ∧ ∀ n, ‖coeff n F‖ ≤ ρ n}

def patchCoordinate (x : Patch K d c η ρ) (n : ℕ) : integers K :=
  ⟨coeff n x.val,x.property.1.bounded n⟩

theorem patch_tail (K : Type) [NormedField K] (d : ℕ) (c : K) (η : ℝ)
    (h : Tendsto ρ atTop (𝓝 0)) :
    UniformTail (fun x : Patch K d c η ρ => x.val) := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually_lt_const hε)
  exact ⟨N,fun x n hn => (x.property.2.2 n).trans (hN n hn).le⟩

variable [CompleteSpace K] [IsAlgClosed K] [CharP K 2]

theorem analytic_family {z : T → σ → integers K}
    (ha : ∀ j, PolyApprox z (fun x => coeff j (A x))) (hp : ∀ x, Shape (A x) d η)
    (hd : 0 < d) (he : 2 ∣ d) (hf : UniformTail A) (hc : ‖c‖ = 1)
    (ht : ∀ x, Near η (coeff d (A x)) c) (hη₀ : 0 ≤ η) (hη : η < 1) :
    PolyApprox z (fun x => discP (A x) d) ∧ PolyApprox z (fun x => discS (A x) d) :=
  UniformRing.Series.traces (R:=analyticRing z) ha hp hd he hf hc ht hη₀ hη

theorem coefficient_patch (hd : 0 < d) (he : 2 ∣ d)
    (hc : ‖c‖ = 1) (hη₀ : 0 ≤ η) (hη : η < 1) (h : Tendsto ρ atTop (𝓝 0)) :
    PolyApprox patchCoordinate (fun x : Patch K d c η ρ => discP x.val d) ∧
    PolyApprox patchCoordinate (fun x : Patch K d c η ρ => discS x.val d) := by
  apply analytic_family (A:=fun x : Patch K d c η ρ => x.val) _ (fun x => x.property.1)
    hd he (patch_tail K d c η h) hc (fun x => x.property.2.1) hη₀ hη
  intro j
  exact PolyApprox.coordinate patchCoordinate j

end CP20.Tate
