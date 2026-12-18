import CP20.TubeModel

/-!
# Extra factors v² and v on the entire tube, before summing over sheets
-/
noncomputable section
open PowerSeries IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2] {A E : PowerSeries K} {d : ℕ} {δ : ℝ} {v : K}

theorem TubeApprox.affine (h : TubeApprox A E d δ) :
    ∃ a c : K, ∀ x, ‖x‖ ≤ 1 → Near (δ^2) (discP (A+C x*E) d) (a+c*x) := by
  obtain ⟨a,c,hh⟩ := h.peak.affine_response h.even h.degree h.unit h.z h.M
  refine ⟨P (rev d h.F) d+a,h.y*S (rev d h.F) d+c,?_⟩
  intro x hx
  have hs : Shape (levelSeries h.F h.y x) d 0 := (h.peak.fiber (h.shift hx)).shape
  have he := hs.expansion h.peak.positive h.even (h.diff_fades x) (h.near _ hx)
    h.small (fades_poly _) (h.second x hx)
  rw [add_sub_cancel,max_self,levelSeries,(h.peak.traces h.even (h.shift hx)).1,hh x hx] at he
  rw [Near,show P (rev d h.F) d+a+(h.y*S (rev d h.F) d+c)*x =
    P (rev d h.F) d+x*h.y*S (rev d h.F) d+(a+c*x) by ring]
  exact he

theorem TubeApprox.constant (h : TubeApprox A E d δ) (x : K) (hx : ‖x‖ ≤ 1) :
    Near δ (discS (A+C x*E) d) (S (rev d h.F) d) := by
  have hs : Shape (levelSeries h.F h.y x) d 0 := (h.peak.fiber (h.shift hx)).shape
  have he := hs.S_near h.peak.positive h.even (h.diff_fades x) (h.near x hx) h.small
  rwa [add_sub_cancel,levelSeries,(h.peak.traces h.even (h.shift hx)).2] at he

theorem TubeApprox.sharp (h : TubeApprox A E d δ) (hv : ‖v‖ ≤ 1) :
    ‖discP (A+C v*E) d-discP A d-v*discResponse A E d‖ ≤ δ^2*‖v‖^2 ∧
    ‖discS (A+C v*E) d-discS A d‖ ≤ δ*‖v‖ := by
  obtain ⟨⟨p,hp⟩,⟨s,hs⟩⟩ := h.origin.line h.peak.positive h.even h.control.1 h.control.2 h.direction
  obtain ⟨a,c,hh⟩ := h.affine
  have h1 := hp.affine hv hh
  have h2 := hs.constant hv h.constant
  have hd := hp.directional.unique (h.origin.directional h.peak.positive h.even h.direction)
  rw [map_zero,zero_mul,add_zero,hd] at h1
  rw [map_zero,zero_mul,add_zero] at h2
  exact ⟨h1,h2⟩

end CP20.Tate
