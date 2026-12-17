import GreavesManyParameterDiscrete

/-! The many-parameter inequality for the retained positive singleton
density. Countable exhaustion only removes the introduced local cutoffs. -/
noncomputable section
namespace GreavesMertens
open Set Finset MeasureTheory Filter
open scoped BigOperators Topology ENNReal NNReal
set_option maxHeartbeats 3000000

def optionPair (k : ℕ) : (Option (Fin k) → ℝ) ≃ᵐ (ℝ × (Fin k → ℝ)) where
  toEquiv :=
    { toFun := fun z => (z none,fun i => z (some i))
      invFun := fun z i => i.elim z.1 z.2
      left_inv := fun z => by funext i; cases i <;> rfl
      right_inv := fun z => rfl }
  measurable_toFun := (measurable_pi_apply none).prodMk (measurable_pi_iff.mpr fun i => measurable_pi_apply (some i))
  measurable_invFun := measurable_pi_iff.mpr fun i => by
    cases i with
    | none => exact measurable_fst
    | some i =>
      change Measurable (fun z : ℝ × (Fin k → ℝ) => z.2 i)
      exact (measurable_pi_apply i).comp measurable_snd

theorem optionPair_apply (k : ℕ) (z : Option (Fin k) → ℝ) :
    optionPair k z = (z none,fun i => z (some i)) := rfl

theorem optionPair_reference (k : ℕ) (ρ ν : Measure ℝ) [SigmaFinite ρ] [SigmaFinite ν] :
    (Measure.pi (fun i : Option (Fin k) => i.elim ρ (fun _ => ν))).map (optionPair k) =
      ρ.prod (Measure.pi (fun _ : Fin k => ν)) := by
  let e := optionPair k
  letI : ∀ i : Option (Fin k), SigmaFinite (i.elim ρ (fun _ => ν)) := fun i => by
    cases i with
    | none => change SigmaFinite ρ; infer_instance
    | some i => change SigmaFinite ν; infer_instance
  have h : (ρ.prod (Measure.pi (fun _ : Fin k => ν))).map e.symm =
      Measure.pi (fun i : Option (Fin k) => i.elim ρ (fun _ => ν)) := by
    symm
    apply Measure.pi_eq
    intro A hA
    rw [e.symm.map_apply]
    have he : e.symm ⁻¹' (Set.univ.pi A) =
        (A none) ×ˢ (Set.univ.pi fun i => A (some i)) := by
      ext z
      simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,Set.mem_univ,true_implies]
      constructor
      · intro h
        exact ⟨h none, fun i => h (some i)⟩
      · rintro ⟨hn,hs⟩ (_|i)
        · exact hn
        · exact hs i
    rw [he,Measure.prod_prod,Measure.pi_pi,Fintype.prod_option]
    try rfl
  rw [← h,e.map_map_symm]

theorem reference_small_axis_half (a : ℝ) (ha : 0 < a) :
    (primeReferenceWindow a (1/2) ha : Measure ℝ) =
      smallPrimeReference.restrict (Set.Ioc a (1/2)) := by
  unfold smallPrimeReference
  rw [restrict_withDensity measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
  have hset : (Set.Ioc a (1/2) ∩ Set.Ioo (0:ℝ) (1/2)) = Set.Ioo a (1/2) := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Ioo]
    exact ⟨fun h => ⟨h.1.1,h.2.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,ha.trans h.1,h.2⟩⟩
  rw [hset, restrict_Ioo_eq_restrict_Ioc]
  rfl

theorem OrderedDefectLimits.singletonAxis_tendsto {s : ActualR36DefectSequence} (L : OrderedDefectLimits s)
    (σ : Bool) :
    Tendsto (fun j => singletonAxis (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j) (s.coefficients j) σ) L.V
      (𝓝 ((L.U 1 σ).map (fun z => z 0))) := by
  exact ((FiniteMeasure.continuous_map (continuous_apply 0)).tendsto _ |>.comp (L.small_tendsto 1 σ)).congr
    (fun j => singletonAxis_eq (s.deleted j) (s.exceptions j) (s.probabilities j) (s.coefficients j) (s.normalized j).1 σ)

theorem OrderedDefectLimits.singletonAxis_density {s : ActualR36DefectSequence} (L : OrderedDefectLimits s)
    (σ : Bool) :
    ∀ᵐ x ∂smallPrimeReference,
      (((L.U 1 σ).map (fun z => z 0) : Measure ℝ).rnDeriv smallPrimeReference x).toReal =
        L.u σ 1 (fun _ => x) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hρ : (orderedSmallReference 1).map e = smallPrimeReference :=
    (measurePreserving_funUnique smallPrimeReference (Fin 1)).map_eq
  have h := e.measurableEmbedding.rnDeriv_map (L.U 1 σ : Measure _) (orderedSmallReference 1)
  rw [hρ] at h
  rw [← hρ,e.measurableEmbedding.ae_map_iff]
  filter_upwards [h] with z hz
  rw [hρ]
  change ((Measure.map e (L.U 1 σ : Measure _)).rnDeriv smallPrimeReference (e z)).toReal =
    ((L.U 1 σ : Measure _).rnDeriv (orderedSmallReference 1) (fun _ => e z)).toReal
  have he : (fun _ : Fin 1 => e z) = z := by funext i; exact congrArg z (Subsingleton.elim _ _)
  rw [he]
  exact congrArg ENNReal.toReal hz

theorem OrderedDefectLimits.many_parameter_local {s : ActualR36DefectSequence} (L : OrderedDefectLimits s)
    (k : ℕ) {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1/2) (hε : 0 < ε) :
    ∀ᵐ p ∂(smallPrimeReference.restrict (Set.Ioc a (1/2))).prod
        (Measure.pi (fun _ : Fin k => markPrimeReference)),
      a < p.1 → Function.Injective p.2 → (∀ i,p.2 i < p.1) → p.1+ε < ∑ i,p.2 i →
      L.u true 1 (fun _ => p.1) ≤ ∑ i, L.v true (p.2 i) 0 Fin.elim0 := by
  classical
  let bg : Option (Fin k) → FiniteMeasure ℝ := fun i =>
    i.elim (primeReferenceWindow a (1/2) ha) (fun _ => markAxisLimit)
  let base (j : ℕ) := manyAxes (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j) a k
  let U (j : ℕ) := singletonAxis (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j) (s.coefficients j) true
  let G (j : ℕ) := actualEmptyMarkAxis (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j) (s.coefficients j) true
  let u := (L.U 1 true).map (fun z => z 0)
  let g := (L.C 0 true).map zeroMarkCoord
  let P (j : ℕ) := axisInsertion (base j) none (U j)
  let Q (j : ℕ) := ∑ i : Fin k, axisInsertion (base j) (some i) (G j)
  let PLim := axisInsertion bg none u
  let QLim := ∑ i : Fin k, axisInsertion bg (some i) g
  let R := Measure.pi (fun i => (bg i : Measure ℝ))
  let Rs := smallPrimeReference.restrict (Set.Ioc a (1/2))
  have hsmall : Tendsto (fun j => base j none) L.V (𝓝 (bg none)) :=
    (actualPrimeAtomWindow_weak (fun j => (s.D j : ℝ)) defectVanishing defectCutoff defectVanishing
      s.deleted s.exceptions s.probabilities s.coefficients s.D_tendsto ha ha1 (by norm_num)
      tendsto_defectVanishing (Eventually.of_forall fun j => (s.normalized j).1) true).mono_left L.refines
  have hbase (i : Option (Fin k)) : Tendsto (fun j => base j i) L.V (𝓝 (bg i)) := by
    cases i with
    | none => exact hsmall
    | some i => exact (actualMarkAxis_tendsto s).mono_left L.refines
  have hP : Tendsto P L.V (𝓝 PLim) := axisInsertion_tendsto base bg hbase none U u (L.singletonAxis_tendsto true)
  have hQ : Tendsto Q L.V (𝓝 QLim) := tendsto_finsetSum univ (fun i _ =>
    axisInsertion_tendsto base bg hbase (some i) G g (L.actualEmptyMarkAxis_tendsto true))
  have hOr : ∀ᶠ j in (L.V : Filter ℕ), ((P j + 0 : FiniteMeasure _) : Measure _).restrict (manyWindow k a ε) ≤
      ((Q j + 0 : FiniteMeasure _) : Measure _).restrict (manyWindow k a ε) := by
    apply Filter.Eventually.filter_mono L.refines
    filter_upwards [tendsto_defectVanishing.eventually (gt_mem_nhds hε),
      tendsto_defectCutoff.eventually (eventually_gt_atTop ((k:ℝ)+1))] with j hd hB
    have hj : (1:ℝ) < s.D j := by exact_mod_cast lt_of_lt_of_le (by decide : (1:ℕ) < 2) (s.D_large j)
    simpa only [add_zero,P,Q,base,U,G] using actual_many_order hj (s.deleted j) (s.exceptions j) (s.probabilities j) (s.coefficients j)
      (s.normalized j).1 k ha hd.le hB
  have hh := signed_weak_local_density_order (F := (L.V : Filter ℕ)) (manyWindow_open k a ε)
    P (fun _ => 0) Q (fun _ => 0) PLim 0 QLim 0 hP tendsto_const_nhds hQ tendsto_const_nhds hOr R
  have hρ : (bg none : Measure ℝ) = Rs := reference_small_axis_half a ha
  have hρ' (i : Fin k) : (bg (some i) : Measure ℝ) = markPrimeReference := markAxisLimit_toMeasure
  have hUloc : ∀ᵐ x ∂Rs, ((u : Measure ℝ).rnDeriv Rs x).toReal = L.u true 1 (fun _ => x) := by
    filter_upwards [rnDeriv_reference_window (u : Measure ℝ) smallPrimeReference
      (W := Set.Ioc a (1/2)) measurableSet_Ioc,
      (Measure.restrict_le_self.absolutelyContinuous : Rs ≪ smallPrimeReference)
        (L.singletonAxis_density true)] with x hx hy
    rw [hx,hy]
  have hU' : ∀ᵐ x ∂(bg none : Measure ℝ),
      ((u : Measure ℝ).rnDeriv (bg none : Measure ℝ) x).toReal = L.u true 1 (fun _ => x) := by rwa [hρ]
  have hP' : ∀ᵐ z ∂R, ((PLim : Measure _).rnDeriv R z).toReal = L.u true 1 (fun _ => z none) := by
    filter_upwards [finite_axis_rnDeriv bg u none,
      (Measure.quasiMeasurePreserving_eval (fun i => (bg i : Measure ℝ)) none).ae hU'] with z hx hy
    change ((axisInsertion bg none u : Measure _).rnDeriv R z).toReal = _
    unfold axisInsertion
    rw [hx,hy]
  have hG' (i : Fin k) : ∀ᵐ z ∂R,
      ((axisInsertion bg (some i) g : Measure _).rnDeriv R z).toReal = L.v true (z (some i)) 0 Fin.elim0 := by
    have hg : ∀ᵐ x ∂(bg (some i) : Measure ℝ), ((g : Measure ℝ).rnDeriv (bg (some i) : Measure ℝ) x).toReal =
        L.v true x 0 Fin.elim0 := by rw [hρ']; exact L.emptyMark_axis_density true
    filter_upwards [finite_axis_rnDeriv bg g (some i),
      (Measure.quasiMeasurePreserving_eval (fun i => (bg i : Measure ℝ)) (some i)).ae hg] with z hx hy
    unfold axisInsertion
    rw [hx,hy]
  have ha' := ae_all_iff.mpr hG'
  have hOut : ∀ᵐ z ∂R, z ∈ manyWindow k a ε →
      L.u true 1 (fun _ => z none) ≤ ∑ i,L.v true (z (some i)) 0 Fin.elim0 := by
    filter_upwards [hh,hP',finite_axis_sum_rnDeriv univ (fun i => axisInsertion bg (some i) g) R,
      ha',Measure.rnDeriv_zero R] with z hz hp hsum hg hzero hzG
    have ht := hz hzG
    rw [FiniteMeasure.toMeasure_zero,hzero,Pi.zero_apply,ENNReal.toReal_zero,sub_zero,sub_zero,hp] at ht
    have hh : ((QLim : Measure _).rnDeriv R z).toReal = ∑ i,L.v true (z (some i)) 0 Fin.elim0 :=
      hsum.trans (sum_congr rfl fun i _ => hg i)
    rwa [hh] at ht
  have hR : R.map (optionPair k) = Rs.prod (Measure.pi fun _ : Fin k => markPrimeReference) := by
    unfold R
    rw [show (fun i => (bg i : Measure ℝ)) =
      (fun i => i.elim Rs (fun _ => markPrimeReference)) from funext fun i => by
        cases i with | none => exact hρ | some i => exact hρ' i]
    exact optionPair_reference k Rs markPrimeReference
  rw [← hR,(optionPair k).measurableEmbedding.ae_map_iff]
  filter_upwards [hOut] with z hz
  exact fun h₁ h₂ h₃ h₄ => hz ⟨h₁,h₂,h₃,h₄⟩

theorem OrderedDefectLimits.many_parameter {s : ActualR36DefectSequence} (L : OrderedDefectLimits s)
    (k : ℕ) :
    ∀ᵐ p ∂smallPrimeReference.prod (Measure.pi (fun _ : Fin k => markPrimeReference)),
      (∀ i,p.2 i < p.1) → p.1 < ∑ i,p.2 i →
      L.u true 1 (fun _ => p.1) ≤ ∑ i,L.v true (p.2 i) 0 Fin.elim0 := by
  let B := Measure.pi (fun _ : Fin k => markPrimeReference)
  let ρ := smallPrimeReference.prod B
  have h (n : ℕ) : ∀ᵐ p ∂ρ, p.1 ∈ Set.Ioc (defectVanishing n) (1/2) →
      defectVanishing n < p.1 → Function.Injective p.2 → (∀ i,p.2 i < p.1) →
      p.1+defectVanishing n < ∑ i,p.2 i →
      L.u true 1 (fun _ => p.1) ≤ ∑ i,L.v true (p.2 i) 0 Fin.elim0 := by
    have hn := defectVanishing_bounds n
    have hs := L.many_parameter_local k hn.1 (hn.2.le.trans (by norm_num : (1/20:ℝ) ≤ 1/2)) hn.1
    change ∀ᵐ p ∂(smallPrimeReference.restrict (Set.Ioc (defectVanishing n) (1/2))).prod B, _ at hs
    rw [Measure.restrict_prod_eq_prod_univ,ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)] at hs
    exact hs.mono (fun p hp hmem => hp ⟨hmem,Set.mem_univ _⟩)
  have hcoord : ∀ᵐ p ∂ρ, p.1 ∈ Set.Ioo (0:ℝ) (1/2) := by
    have ht : ∀ᵐ x ∂smallPrimeReference, x ∈ Set.Ioo (0:ℝ) (1/2) :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
    exact (Measure.quasiMeasurePreserving_fst (μ := smallPrimeReference) (ν := B)).ae ht
  have hInj : ∀ᵐ p ∂ρ, Function.Injective p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := smallPrimeReference) (ν := B)).ae
      (nonatomic_pi_injective (I := Fin k) markPrimeReference)
  filter_upwards [ae_all_iff.mpr h,hcoord,hInj] with p hp hc hi hBelow hSum
  have hδ : 0 < min p.1 ((∑ i,p.2 i)-p.1) := lt_min hc.1 (by linarith)
  obtain ⟨n,hn⟩ := (tendsto_defectVanishing.eventually (gt_mem_nhds hδ)).exists
  have hn1 := hn.trans_le (min_le_left _ _)
  have hn2 := hn.trans_le (min_le_right _ _)
  exact hp n ⟨hn1,hc.2.le⟩ hn1 hi hBelow (by linarith)

end GreavesMertens
#print axioms GreavesMertens.OrderedDefectLimits.many_parameter_local
#print axioms GreavesMertens.OrderedDefectLimits.many_parameter
