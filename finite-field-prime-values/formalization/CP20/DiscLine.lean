import CP20.PaperAnalytic

/-!
# Single-parameter integral expansions for the two disc traces
-/
noncomputable section
open PowerSeries Filter Topology
namespace CP20.Tate
variable {K : Type} [NormedField K] [IsUltrametricDist K] {A E : PowerSeries K}
variable {f : K → K} {d : ℕ} {η : ℝ}

structure LineSeries (P : PowerSeries K) (f : K → K) : Prop where
  integral : Cap P 1
  vanish : Fades P
  sums : ∀ x : K, ‖x‖ ≤ 1 → HasSum (fun n => coeff n P*x^n) (f x)

omit [IsUltrametricDist K] in
theorem mon_single (x : K) (n : ℕ) :
    monValue (fun _ : Unit => x) (Finsupp.single () n) = x^n := by
  change (Finsupp.single () n).prod (fun _ j => x^j) = x^n
  exact Finsupp.prod_single_index (pow_zero _)

theorem Represents.line {P : MvPowerSeries Unit K}
    (h : Represents P (fun x => f (x ()))) : LineSeries (P:PowerSeries K) f := by
  refine ⟨fun n => h.integral (Finsupp.single () n),fades_of_restricted h.restricted,?_⟩
  intro x hx
  have hh := (Finsupp.uniqueEquiv ()).symm.hasSum_iff.mpr (h.values (fun _ => ⟨x,hx⟩))
  simp only [Function.comp_def,Finsupp.uniqueEquiv_symm_apply] at hh
  apply hh.congr_fun
  intro n
  change coeff n (P:PowerSeries K)*x^n =
    coeff n (P:PowerSeries K)*monValue (fun _ : Unit => x) (Finsupp.single () n)
  rw [mon_single]

variable [CompleteSpace K] [IsAlgClosed K] [CharP K 2]

theorem Shape.line (ha : Shape A d η) (hd : 0 < d) (he : 2 ∣ d)
    (hc : Cap E 1) (hs : ∀ n, d ≤ n → ‖coeff n E‖ ≤ η) (hf : Fades E) :
    (∃ P, LineSeries P (fun x => discP (A+C x*E) d)) ∧
    (∃ S, LineSeries S (fun x => discS (A+C x*E) d)) := by
  obtain ⟨_,⟨P,hP,_⟩,⟨S,hS,_⟩⟩ := paper_integral_analytic
    (E:=fun _ : Unit => E) ha hd he (fun _ => hc) (fun _ => hs) (fun _ => hf)
  have hh (x : Unit → integers K) :
      deform A (fun _ : Unit => E) x = A + C (x ():K)*E := by simp [deform]
  simp only [hh] at hP hS
  exact ⟨⟨P,Represents.line hP⟩,⟨S,Represents.line hS⟩⟩

omit [CompleteSpace K] [IsAlgClosed K] [CharP K 2] in
theorem Shape.line_shape (ha : Shape A d η)
    (hc : Cap E 1) (hs : ∀ n, d ≤ n → ‖coeff n E‖ ≤ η) (hf : Fades E)
    {x : K} (hx : ‖x‖ ≤ 1) : Shape (A+C x*E) d η := by
  have h : Directions (fun _ : Unit => E) d η := ⟨fun _ => hc,fun _ => hs,fun _ => hf⟩
  simpa [deform] using h.shape ha (fun _ => ⟨x,hx⟩)

end CP20.Tate
