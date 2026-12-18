import CP20.MergedIff

/-!
# Pullback of unrestricted-size convergent functions on closed polydiscs
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist Filter Topology
namespace CP20.Tate
variable {K σ τ : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {f : (σ → integers K) → K} {z : (τ → integers K) → σ → integers K}

def DiscAnalytic (f : (σ → integers K) → K) : Prop :=
  ∃ F : MvPowerSeries σ K, MvPowerSeries.IsRestricted (fun _ => 1) F ∧
    ∀ x, HasSum (fun m => F m*monValue (liftPoint x) m) (f x)

theorem IntegralAnalytic.disc (h : IntegralAnalytic f) : DiscAnalytic f := by
  obtain ⟨F,hF⟩ := h
  exact ⟨F,hF.restricted,hF.values⟩

omit [IsUltrametricDist K] in
theorem scale_to_unit {F : MvPowerSeries σ K}
    (h : MvPowerSeries.IsRestricted (fun _ => 1) F) :
    ∃ c : K, c ≠ 0 ∧ ∀ m, ‖c*F m‖ ≤ 1 := by
  classical
  by_cases hb : ∀ m, ‖F m‖ ≤ 1
  · exact ⟨1,one_ne_zero,fun m => by rw [one_mul];exact hb m⟩
  push Not at hb
  obtain ⟨m,hm⟩ := hb
  have ht := (restricted_iff _).mp h
  have hu := eventually_cofinite.mp (Metric.tendsto_nhds.mp ht 1 zero_lt_one)
  have hmem (n) : n ∈ hu.toFinset ↔ 1 ≤ ‖F n‖ := by
    rw [Set.Finite.mem_toFinset,Set.mem_ofPred_eq,dist_zero_right,not_lt]
  obtain ⟨j,hj,hj'⟩ := hu.toFinset.exists_max_image (fun n => ‖F n‖)
    ⟨m,(hmem m).mpr hm.le⟩
  have h1 := (hmem j).mp hj
  have h2 := zero_lt_one.trans_le h1
  refine ⟨(F j)⁻¹,inv_ne_zero (norm_pos_iff.mp h2),?_⟩
  intro n
  rw [norm_mul,norm_inv,inv_mul_le_iff₀ h2,mul_one]
  rcases le_total (1:ℝ) ‖F n‖ with hn | hn
  · exact hj' n ((hmem n).mpr hn)
  exact hn.trans h1

theorem DiscAnalytic.scale (h : DiscAnalytic f) :
    ∃ c : K, c ≠ 0 ∧ IntegralAnalytic (fun x => c*f x) := by
  obtain ⟨F,hF,hs⟩ := h
  obtain ⟨c,hc,hu⟩ := scale_to_unit hF
  refine ⟨c,hc,fun m => c*F m,hu,?_,?_⟩
  · apply (restricted_iff _).mpr
    simpa only [mul_zero] using ((restricted_iff _).mp hF).const_mul c
  intro x
  apply ((hs x).mul_left c).congr_fun
  intro m;exact mul_assoc _ _ _

theorem PolyApprox.compose (h : PolyApprox id f)
    (hz : ∀ i, PolyApprox id (fun x => (z x i : K))) :
    PolyApprox id (fun x => f (z x)) := by
  have hp (P : MvPolynomial σ (integers K)) : PolyApprox id (fun x => evalIntegral (z x) P) := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [evalIntegral,RingHom.comp_apply,MvPolynomial.eval_C]
      exact PolyApprox.const id _ a.property
    | add P Q hP hQ => simp only [map_add];exact hP.add hQ
    | mul_X P i hP =>
      simp only [map_mul]
      have hx : PolyApprox id (fun x => evalIntegral (z x) (MvPolynomial.X i)) := by
        simp only [evalIntegral,RingHom.comp_apply,MvPolynomial.eval_X]
        exact hz i
      exact hP.mul hx
  apply PolyApprox.limit
  intro ε hε
  obtain ⟨P,hP⟩ := h ε hε
  exact ⟨_,hp P,fun x => hP (z x)⟩

variable [CompleteSpace K] [IsAlgClosed K] [CharP K 2]

theorem DiscAnalytic.line (h : DiscAnalytic f) (u : K → σ → integers K)
    (hu : ∀ i, IntegralAnalytic (fun x : Unit → integers K => (u (x ()) i : K))) :
    ∃ A : PowerSeries K, Fades A ∧ ∀ x, ‖x‖ ≤ 1 → value A x = f (u x) := by
  obtain ⟨c,hc,hs⟩ := h.scale
  obtain ⟨F,hF⟩ := ((analytic_iff.mp hs).compose (z:=fun x : Unit → integers K => u (x ()))
    (fun i => analytic_iff.mp (hu i))).analytic
  have hl : LineSeries (F:PowerSeries K) (fun t => c*f (u t)) := Represents.line hF
  refine ⟨C c⁻¹*(F:PowerSeries K),hl.vanish.scale _,?_⟩
  intro x hx
  rw [value_scale,show value (F:PowerSeries K) x = _ from (hl.sums x hx).tsum_eq,
    inv_mul_cancel_left₀ hc]

end CP20.Tate
