import CP20.ParameterTest

/-!
# The two traces over arbitrary closed integral parameter rings
-/
noncomputable section
open PowerSeries
namespace CP20.Tate.UniformRing
variable {K T : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2] {R : UniformRing T K} {A : T → PowerSeries K}
variable {c : K} {η : ℝ} {d : ℕ}

theorem Series.trace (ha : R.Series A) (hp : ∀ x, Shape (A x) d η)
    (hd : 0 < d) (he : 2 ∣ d) (hf : UniformTail A) (hc : ‖c‖ = 1)
    (ht : ∀ x, Near η (coeff d (A x)) c) (hη₀ : 0 ≤ η) (hη : η < 1) (s : ℕ) :
    R.Mem (fun x => traceList (A x) s (discRoots (A x) d)) := by
  let p := fun x => Classical.choice (hp x).factor
  have hw := ha.prepared p hf hc ht hη₀ hη
  apply R.limit
  intro ε hε
  obtain ⟨n,hn⟩ := hf.truncate hε
  have hg := polynomial_trace p hw hd he (ha.test s n) (fun x => trace_degree (A x) s n)
  exact ⟨_,hg,fun x => (p x).test_near s (hp x).bounded (hn x)⟩

theorem Series.traces (ha : R.Series A) (hp : ∀ x, Shape (A x) d η)
    (hd : 0 < d) (he : 2 ∣ d) (hf : UniformTail A) (hc : ‖c‖ = 1)
    (ht : ∀ x, Near η (coeff d (A x)) c) (hη₀ : 0 ≤ η) (hη : η < 1) :
    R.Mem (fun x => discP (A x) d) ∧ R.Mem (fun x => discS (A x) d) :=
  ⟨ha.trace hp hd he hf hc ht hη₀ hη 1,ha.trace hp hd he hf hc ht hη₀ hη 0⟩

end CP20.Tate.UniformRing
