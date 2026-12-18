import CP20.PaperSeparatedEndpoint

/-!
# Analytic AS classes, their addition law and restriction to disc curves
-/
noncomputable section
open PowerSeries Finset Filter Topology
namespace CP20.Tate
variable {K σ : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {f g : (σ → integers K) → K}

def HasAS (b : (σ → integers K) → K) : Prop :=
  ∃ F : (σ → integers K) → K, DiscAnalytic F ∧ ∀ x, F x^2 + F x = b x

theorem DiscAnalytic.add (hf : DiscAnalytic f) (hg : DiscAnalytic g) : DiscAnalytic (f+g) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨fun n => F n+G n,?_,?_⟩
  · apply (restricted_iff _).mpr
    simpa only [add_zero] using ((restricted_iff _).mp hF).add ((restricted_iff _).mp hG)
  intro x
  apply ((hf x).add (hg x)).congr_fun
  intro n
  exact add_mul (F n) (G n) _

variable [CharP K 2]

theorem HasAS.add (hf : HasAS f) (hg : HasAS g) : HasAS (f+g) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨F+G,hF.add hG,?_⟩
  intro x
  rw [Pi.add_apply,Pi.add_apply,CharTwo.add_sq,add_add_add_comm,hf,hg]

theorem HasAS.cancel (hg : HasAS g) : HasAS (f+g) ↔ HasAS f := by
  refine ⟨fun h => ?_,fun h => h.add hg⟩
  have hz : g+g = 0 := by ext x;exact CharTwo.add_self_eq_zero _
  simpa only [add_assoc,hz,add_zero] using h.add hg

omit [CharP K 2] in
theorem HasAS.swap (h : HasAS (f+g)) : HasAS (g+f) := by rwa [add_comm]

theorem HasAS.line [CompleteSpace K] [IsAlgClosed K] (h : HasAS f)
    (u : K → σ → integers K)
    (hu : ∀ i, IntegralAnalytic (fun x : Unit → integers K => (u (x ()) i : K))) :
    ∃ A : PowerSeries K, Fades A ∧ ∀ x, ‖x‖ ≤ 1 → value A x ^ 2 + value A x = f (u x) := by
  obtain ⟨F,hF,hf⟩ := h
  obtain ⟨A,hA,ha⟩ := hF.line u hu
  exact ⟨A,hA,fun x hx => by rw [ha x hx,hf]⟩

end CP20.Tate
