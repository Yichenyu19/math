import CP20.SignBounds

/-!
# CP20 §7: both sign-preparation approximations on the entire closed disc
-/
noncomputable section
open PowerSeries Filter Topology
namespace CP20.Tate
open CP20.Roots
open CP20.Disc (theta)
variable {K : Type} [NormedField K] {A : PowerSeries K} {c : K} {d : ℕ} {η : ℝ}

theorem wild_zero_boundary (K : Type) [NormedField K] :
    ∃ a : ℕ → K, Tendsto a atTop (𝓝 0) ∧ ‖a 0‖ = 1 ∧ (∀ k > 0, a k = 0) ∧
      ¬∃ S : Multiset K, S.card = 2*0 ∧
        ∀ z, z ∈ S ↔ ‖z‖ ≤ 1 ∧ HasSum (fun k => a k * z^(2*k)) ((1:K)*z) := by
  let a := fun k : ℕ => if k = 0 then (1:K) else 0
  have ha : HasSum a 1 := hasSum_ite_eq 0 1
  refine ⟨a,ha.summable.tendsto_atTop_zero,by simp [a],fun k hk => ite_eq_right hk.ne',?_⟩
  rintro ⟨S,hs,he⟩
  have ho := (he 1).mpr ⟨(norm_one : ‖(1:K)‖ = 1).le,by simpa using ha⟩
  have : S = 0 := Multiset.card_eq_zero.mp hs
  simp [this] at ho

variable [IsAlgClosed K] [IsUltrametricDist K] [CharP K 2] [CompleteSpace K]

theorem paper_sign_estimates
    (ha : ∀ k, ‖coeff k A‖ ≤ 1) (htop : ‖coeff d A‖ = 1)
    (htail : ∀ k, d < k → ‖coeff k A‖ ≤ η)
    (hlim : Tendsto (fun n => coeff n A) atTop (𝓝 0)) (hη : η < 1)
    (hd : 0 < d) (he : 4 ∣ d) (hc : 0 < ‖c‖) (hc' : ‖c‖ ≤ 1) :
    ∃ (p : Factor A d η) (g : Factor (wild A c) (2*d) η),
      p.poly.roots.card = d ∧ g.poly.roots.card = 2*d ∧ g.poly.roots.Nodup ∧
      (∀ x, x ∈ p.poly.roots ↔ ‖x‖ ≤ 1 ∧ HasSum (fun n => coeff n A*x^n) 0) ∧
      (∀ x, x ∈ g.poly.roots ↔ ‖x‖ ≤ 1 ∧ HasSum (fun n => coeff n A*x^(2*n)) (c*x)) ∧
      ∀ l t : List K, ↑l = g.poly.roots → ↑t = p.poly.roots →
        ‖orient l ^ 2 + orient l - (c⁻¹)^2 * (t.map fun r => r*(value (derivative A) r)^2).sum‖ ≤ η ∧
        ‖theta l - c⁻¹ * (t.map fun r => value (derivative A) r).sum‖ ≤ ‖c‖*η ∧
        ‖theta l - c⁻¹ * (t.map fun r => value (derivative A) r).sum‖ ≤ η := by
  have h0 := (norm_nonneg _).trans (htail _ (Nat.lt_succ_self d))
  have h : Shape A d η := ⟨ha,htop,htail,hlim,hη,h0⟩
  obtain ⟨p,g,hp,hg,hn,h1,h2,_⟩ := h.wild_factors hd hc hc'
  refine ⟨p,g,hp,hg,hn,h1,h2,?_⟩
  intro l t hl ht
  have hh := p.sign_bounds g h hd he hc hc' hl ht
  have hs : derivTraceTerm A 1 = (fun r => r*(value (derivative A) r)^2) := by
    funext r;rw [derivTraceTerm,pow_one]
  have hz : derivTraceTerm A 0 = (fun r => value (derivative A) r) := by
    funext r;simp [derivTraceTerm]
  simp only [traceList,hs,hz] at hh
  exact ⟨hh.1,hh.2,hh.2.trans (mul_le_of_le_one_left h0 hc')⟩

end CP20.Tate
