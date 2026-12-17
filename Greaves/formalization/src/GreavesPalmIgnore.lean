import GreavesPalmDummy

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

theorem incremental_single (K : Kernel) (x y : ℝ) :
    kernelSingleton (increment K x) y = kernelPair K x y - kernelSingleton K y := by
  have he : (Fin.cons x (fun _ : Fin 1 => y) : Fin 2 → ℝ) =
      (fun i => if i = 0 then x else y) := by funext i; fin_cases i <;> rfl
  unfold kernelSingleton increment withHead kernelPair
  rw [he]

theorem pair_swap {K : Kernel} (hs : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z)
    (x y : ℝ) : kernelPair K x y = kernelPair K y x := by
  let z := fun i : Fin 2 => if i = 0 then y else x
  have he : z ∘ Equiv.swap 0 1 = (fun i : Fin 2 => if i=0 then x else y) := by
    funext i
    fin_cases i <;> simp [z]
  rw [kernelPair,kernelPair,← he]
  exact hs _ _ z

theorem increment_single_zero {K : Kernel} (hcore : KernelCore K) (hn : positiveNonneg K)
    (hl : positiveLevel K 1) (hO : oddTailUnit K) (ht : incrementTailProportional K) :
    ∀ᵐ x ∂largeBase, ∀ᵐ y ∂openWindowBase 2, kernelPair K y x = kernelSingleton K y := by
  filter_upwards [increment_level hl,increment_nonnegative hcore.empty hcore.measurable hn hl,
    increment_tail_zero hcore hO hn ht,ae_restrict_mem (μ := volume)
      (measurableSet_Ioo (a := (1/2:ℝ)) (b := 1))] with x hx hp hz hm
  have hF : Measurable (increment K x 2) :=
    (measurable_increment_joint hcore.measurable 2).comp (measurable_const.prodMk measurable_id)
  filter_upwards [dummy_suppresses_increment (F := increment K x) hm hF hp hx hz] with y hy
  rw [pair_swap hcore.symm y x]
  exact sub_eq_zero.mp ((incremental_single K x y).symm.trans hy)

theorem palm_ignores_big_pairs {K : Kernel} (hcore : KernelCore K) (hn : positiveNonneg K)
    (hl : positiveLevel K 1) (hO : oddTailUnit K) (ht : incrementTailProportional K) :
    ignoreBigPair K := by
  have hi := increment_single_zero hcore hn hl hO ht
  have hm : MeasurableSet {z : ℝ × ℝ | kernelPair K z.2 z.1 = kernelSingleton K z.2} := by
    apply measurableSet_eq_fun
    · apply (hcore.measurable 2).comp
      apply Measurable.of_eval
      intro i
      fin_cases i
      · exact measurable_snd
      · exact measurable_fst
    · apply (hcore.measurable 1).comp
      exact Measurable.of_eval fun _ => measurable_snd
  have hprod := (Measure.ae_prod_iff_ae_ae
    (μ := largeBase) (ν := openWindowBase 2)
    (p := fun z => kernelPair K z.2 z.1 = kernelSingleton K z.2) hm).mpr hi
  have hp : ∀ᵐ z ∂(openWindowBase 2).prod largeBase,
      kernelPair K z.1 z.2 = kernelSingleton K z.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod
  have hS : palmWindow ⊆ Ioo (0:ℝ) 2 := fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  have hx : (openWindowBase 2).restrict palmWindow = largeBase :=
    Measure.restrict_restrict_of_subset hS
  have he : (openWindowBase 2).prod largeBase =
      ((openWindowBase 2).prod (openWindowBase 2)).restrict (Set.univ ×ˢ palmWindow) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ,hx]
  rw [he] at hp
  have hn1 : ∀ᵐ x ∂openWindowBase 2, x ≠ 1 := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  unfold ignoreBigPair
  rw [GreavesQuadratic.plane,GreavesQuadratic.box,← Measure.prod_restrict]
  filter_upwards [(ae_restrict_iff' ((MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)).prod
    (show MeasurableSet palmWindow from measurableSet_Ioo))).mp hp,
    box_pair_dummy hcore.level,Measure.quasiMeasurePreserving_snd.ae hn1] with z hz hd hz'
  intro h
  rcases lt_or_gt_of_ne hz' with h₁ | h₁
  · exact hz ⟨mem_univ _, h,h₁⟩
  · exact hd h₁

#print axioms incremental_single
#print axioms pair_swap
#print axioms increment_single_zero
#print axioms palm_ignores_big_pairs
end GreavesQuadratic
