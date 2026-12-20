import CP20.LineRemainder

/-!
# Lipschitz continuity of the second trace by a constant-direction Gauss argument
-/
noncomputable section
open PowerSeries IsUltrametricDist
namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2] {A B E : PowerSeries K} {f g : K → K}
variable {b η θ : ℝ} {d : ℕ}

theorem LineSeries.first_near (ha : LineSeries A f) (hb : LineSeries B g)
    (h : ∀ x, ‖x‖ ≤ 1 → Near b (f x) (g x)) :
    Near b (coeff 1 A) (coeff 1 B) := by
  have hh : LineSeries (A-B) (fun y => f y - g y) := by
    refine ⟨(ha.integral.sub hb.integral).mono (max_self _).le,ha.vanish.sub hb.vanish,?_⟩
    intro x hx
    simpa only [map_sub,sub_mul] using (ha.sums _ hx).sub (hb.sums _ hx)
  have he := hh.compare (Q:=0) (fun x hx => by rw [Polynomial.eval_zero,Near,sub_zero];exact h x hx) 1
  rwa [Polynomial.coe_zero,sub_zero,map_sub] at he

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K 2] in
theorem response_one (A : PowerSeries K) (d : ℕ) :
    discResponse A 1 d = discS A d := by
  have hs : derivTraceTerm A 0 = (fun x => value (derivative A) x) := by
    funext x;simp [derivTraceTerm]
  have hu (x : K) : value (1:PowerSeries K) x = 1 := by
    rw [← map_one (C:K →+* PowerSeries K),value_C]
  simp only [discResponse,variationList,discS,traceList,hs,hu,one_mul]

theorem Shape.vertical (ha : Shape A d η) (hd : 0 < d) (he : 2 ∣ d) :
    ∃ P, LineSeries P (fun x => discP (A+C x*1) d) ∧ coeff 1 P = discS A d := by
  have hf : Fades (1:PowerSeries K) := by simpa using fades_power K 0
  have hh (n) (hn : d ≤ n) : ‖coeff n (1:PowerSeries K)‖ ≤ η := by
    rw [coeff_one,ite_eq_right (by omega),norm_zero];exact ha.nonneg
  obtain ⟨P,hP⟩ := (ha.line hd he Cap.one hh hf).1
  exact ⟨P,hP,(hP.directional.unique (ha.directional hd he hf)).trans (response_one A d)⟩

theorem Shape.S_near (ha : Shape A d η) (hd : 0 < d) (he : 2 ∣ d)
    (hf : Fades E) (h : Cap E b) (hb : b < 1) :
    Near b (discS (A+E) d) (discS A d) := by
  obtain ⟨P,hP,hp⟩ := ha.vertical hd he
  obtain ⟨Q,hQ,hq⟩ := (ha.perturbed hf h hb).vertical hd he
  rw [← hp,← hq]
  apply hQ.first_near hP
  intro x hx
  have hh (n) (hn : d ≤ n) : ‖coeff n (1:PowerSeries K)‖ ≤ η := by
    rw [coeff_one,ite_eq_right (by omega),norm_zero];exact ha.nonneg
  have h1 : Fades (1:PowerSeries K) := by simpa using fades_power K 0
  have ht := ha.line_shape Cap.one hh h1 hx
  rw [add_right_comm A E]
  exact ht.P_near hd he hf h hb

end CP20.Tate
