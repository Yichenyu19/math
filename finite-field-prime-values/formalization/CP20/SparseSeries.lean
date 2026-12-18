import CP20.RestrictedRoots

/-!
# Sparse exponents: every e divisible by four
-/
noncomputable section
open scoped Classical
open Filter Topology
namespace CP20.Disc
variable {K : Type} [NormedField K]
variable {a : ℕ → K} {c : K} {d r : ℕ} {η : ℝ}

def sparse (r : ℕ) (a : ℕ → K) (j : ℕ) := if r ∣ j then a (j/r) else 0

theorem sparse_mul (hr : 0 < r) (a : ℕ → K) (k : ℕ) : sparse r a (r*k) = a k := by
  rw [sparse,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hr]

theorem sparse_tendsto (hr : 0 < r) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (sparse r a) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ha ε hε
  refine ⟨N*r,fun j hj => ?_⟩
  rw [sparse]
  split
  · exact hN _ ((Nat.le_div_iff_mul_le hr).mpr hj)
  simpa using hε

theorem sparse_root (hr : 0 < r) (z : K) :
    DiscZero (sparse r a) c z ↔ ‖z‖ ≤ 1 ∧ HasSum (fun k => a k * z^(4*r*k)) (c*z) := by
  have hi : Function.Injective (fun k : ℕ => r*k) := fun _ _ h => Nat.mul_left_cancel hr h
  let f := fun j => sparse r a j * z^(4*j)
  have hf : ∀ j ∉ Set.range (fun k : ℕ => r*k), f j = 0 := by
    intro j hj
    have hn : ¬r ∣ j := fun h => by
      obtain ⟨k,hk⟩ := h
      exact hj ⟨k,hk.symm⟩
    simp [f,sparse,hn]
  have he : f ∘ (fun k : ℕ => r*k) = (fun k => a k * z^(4*r*k)) := by
    funext k
    simp only [Function.comp_apply,f,sparse_mul hr,mul_assoc]
  rw [DiscZero,← he,hi.hasSum_iff hf]

theorem sparse_restricted (hr : 0 < r) (hd : 0 < d) (he : 2 ∣ r*d) (hu : ‖a d‖ = 1)
    (hi : ∀ k, ‖a k‖ ≤ 1) (ht : ∀ k, d < k → ‖a k‖ ≤ η)
    (h0 : 0 ≤ η) (hη : η < 1) (hc : c ≠ 0) (hc' : ‖c‖ ≤ 1)
    (ha : Tendsto a atTop (𝓝 0)) :
    Restricted (sparse r a) c (r*d) η := by
  refine ⟨Nat.mul_pos hr hd,he,by rw [sparse_mul hr,hu],?_,?_,h0,hη,hc,hc',sparse_tendsto hr ha⟩
  · intro j
    rw [sparse]
    split
    · exact hi _
    simp
  intro j hj
  by_cases h : r ∣ j
  · obtain ⟨k,rfl⟩ := h
    rw [sparse_mul hr]
    exact ht _ ((Nat.mul_lt_mul_left hr).mp hj)
  rw [sparse,ite_eq_right h,norm_zero]
  exact h0

end CP20.Disc
