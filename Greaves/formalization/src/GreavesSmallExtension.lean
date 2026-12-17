import GreavesCutoffIgnore

open MeasureTheory Set Filter GreavesSecondOrder GreavesQuadratic
open scoped ENNReal BigOperators
namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 900000

/-- Strict cutoff: the representative drops the endpoint as well. -/
def strictLabels {n : ℕ} (c : ℝ) (z : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => z i < c)

theorem mem_strictLabels {n : ℕ} (c : ℝ) (z : Fin n → ℝ) (i : Fin n) :
    i ∈ strictLabels c z ↔ z i < c := by simp [strictLabels]

def extendSmall (c : ℝ) (F : Kernel) : Kernel :=
  fun _ z => kernelOnPacket F z (strictLabels c z)

theorem strictLabels_sortedPacket {n : ℕ} (c : ℝ) (z : Fin n → ℝ) (S : Finset (Fin n)) :
    (strictLabels c (sortedPacket S z)).image (packetOrderEmb S) = S ∩ strictLabels c z := by
  classical
  ext i
  simp only [Finset.mem_image,Finset.mem_inter,mem_strictLabels,sortedPacket]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨Finset.orderEmbOfFin_mem S rfl j,hj⟩
  · rintro ⟨hi,hl⟩
    have h : i ∈ (Finset.univ : Finset (Fin S.card)).image (packetOrderEmb S) := by
      rw [show (Finset.univ : Finset (Fin S.card)).image (packetOrderEmb S) = S from
        Finset.image_orderEmbOfFin_univ S rfl]
      exact hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨j,hl,rfl⟩

theorem extendSmall_onPacket {n : ℕ} (c : ℝ) (F : Kernel) (z : Fin n → ℝ)
    (S : Finset (Fin n)) :
    kernelOnPacket (extendSmall c F) z S = kernelOnPacket F z (S ∩ strictLabels c z) := by
  change kernelOnPacket F (sortedPacket S z) (strictLabels c (sortedPacket S z)) = _
  rw [← sortedPacket_ordered_image, strictLabels_sortedPacket]

theorem extendSmall_eq {n : ℕ} (c : ℝ) (F : Kernel) (z : Fin n → ℝ)
    (hz : ∀ i, z i < c) : extendSmall c F n z = F n z := by
  have hU : strictLabels c z = Finset.univ := by ext i; simp [mem_strictLabels,hz]
  unfold extendSmall
  rw [hU, kernelOnPacket_univ]

@[simp] theorem extendSmall_empty (c : ℝ) (F : Kernel) :
    extendSmall c F 0 Fin.elim0 = F 0 Fin.elim0 :=
  extendSmall_eq c F _ (fun i => Fin.elim0 i)

theorem extendSmall_singleton (c : ℝ) (F : Kernel) {x : ℝ} (hx : x < c) :
    kernelSingleton (extendSmall c F) x = kernelSingleton F x :=
  extendSmall_eq c F _ (fun _ => hx)

theorem measurableSet_strictLabels {n : ℕ} (c : ℝ) (S : Finset (Fin n)) :
    MeasurableSet {z : Fin n → ℝ | strictLabels c z = S} := by
  have he : {z : Fin n → ℝ | strictLabels c z = S} =
      ⋂ i : Fin n, (fun z => z i) ⁻¹' (if i ∈ S then Iio c else Ici c) := by
    ext z
    simp only [mem_setOf_eq,mem_iInter,mem_preimage]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · simpa [hi] using (mem_strictLabels c z i).1 (h ▸ hi)
      · simpa [hi] using le_of_not_gt (fun hg => hi (h ▸ (mem_strictLabels c z i).2 hg))
    · intro h
      ext i
      specialize h i
      by_cases hi : i ∈ S
      · simp only [hi,ite_true,mem_Iio] at h
        simp [mem_strictLabels,h,hi]
      · simp only [hi,ite_false,mem_Ici] at h
        simp [mem_strictLabels,not_lt.mpr h,hi]
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  exact (measurable_pi_apply i) (by split <;> simp [measurableSet_Iio,measurableSet_Ici])

theorem measurable_extendSmall (c : ℝ) {F : Kernel} (hm : ∀ n, Measurable (F n)) (n : ℕ) :
    Measurable (extendSmall c F n) := by
  classical
  have he : extendSmall c F n = ∑ S : Finset (Fin n),
      ({z | strictLabels c z = S} : Set (Fin n → ℝ)).indicator (fun z => kernelOnPacket F z S) := by
    funext z
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (strictLabels c z)]
    · simp [extendSmall]
    · intro S _ hS
      exact Set.indicator_of_notMem (fun h => hS h.symm) _
    · simp
  rw [he]
  let f (S : Finset (Fin n)) (z : Fin n → ℝ) :=
    ({z | strictLabels c z = S} : Set (Fin n → ℝ)).indicator
      (fun z => kernelOnPacket F z S) z
  have hf (S : Finset (Fin n)) : Measurable (f S) :=
    ((hm _).comp ((sortedPacket_quasiMeasurePreserving S).measurable)).indicator
      (measurableSet_strictLabels c S)
  change Measurable (∑ S, f S)
  convert (Finset.measurable_sum Finset.univ (fun S _ => hf S)) using 1
  funext z
  simp only [Finset.sum_apply]

/-- The open small box and the cutoff box give genuinely the same measure. -/
theorem openWindow_eq_cutoffAxis (c : ℝ) : openWindowBase c = cutoffAxis c :=
  restrict_Ioo_eq_restrict_Ioc

def strictTuple (c : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun _ => Iio c)

theorem measurableSet_strictTuple (c : ℝ) (n : ℕ) : MeasurableSet (strictTuple c n) :=
  .univ_pi (fun _ => measurableSet_Iio)

theorem restrict_strictTuple (c : ℝ) (n : ℕ) :
    (positiveBox n).restrict (strictTuple c n) =
      GreavesSupport.tupleMeasure (openWindowBase c) n := by
  change (Measure.pi (fun _ : Fin n => positiveAxis)).restrict
    (Set.univ.pi (fun _ : Fin n => Iio c)) = _
  rw [Measure.restrict_pi_pi]
  congr 1
  funext i
  unfold positiveAxis openWindowBase
  rw [Measure.restrict_restrict measurableSet_Iio]
  congr 1
  ext z
  simp only [mem_inter_iff,mem_Iio,mem_Ioi,mem_Ioo]
  exact and_comm

theorem strictTuple_ae (c : ℝ) (n : ℕ) :
    ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n, ∀ i, z i < c := by
  rw [← restrict_strictTuple]
  filter_upwards [ae_restrict_mem (μ := positiveBox n) (measurableSet_strictTuple c n)] with z hz
  simpa [strictTuple] using hz

theorem extendSmall_ignore (c : ℝ) : ∀ F : Kernel, ignoresLargeAE (extendSmall c F) c := by
  intro F n
  exact ae_of_all _ (fun z => by
    rw [extendSmall_onPacket]
    change kernelOnPacket F z (strictLabels c z) = _
    congr 1
    exact (Finset.inter_eq_right.mpr (by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_strictLabels c z i).mp hi).le⟩)).symm)

theorem extendSmall_nonneg {c : ℝ} {F : Kernel}
    (hn : ∀ n, ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n, 0 ≤ F n z) :
    positiveNonneg (extendSmall c F) := by
  intro n
  have hAll : ∀ᵐ z ∂positiveBox n, ∀ S : Finset (Fin n),
      sortedPacket S z ∈ strictTuple c S.card → 0 ≤ kernelOnPacket F z S := by
    rw [ae_all_iff]
    intro S
    have h := hn S.card
    rw [← restrict_strictTuple,ae_restrict_iff' (measurableSet_strictTuple c S.card)] at h
    exact (sortedPacket_quasiMeasurePreserving_measure positiveAxis S).ae h
  filter_upwards [hAll] with z hz
  apply hz (strictLabels c z)
  simpa [strictTuple,sortedPacket,packetOrderEmb] using (fun i =>
    (mem_strictLabels c z _).1 (Finset.orderEmbOfFin_mem (strictLabels c z) rfl i))

theorem extendSmall_level {c b : ℝ} {F : Kernel}
    (hl : ∀ n, ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n, b < total z →
      packetMobius (kernelOnPacket F z) Finset.univ = 0) :
    positiveLevel (extendSmall c F) b := by
  intro n
  have h := hl n
  rw [← restrict_strictTuple, ae_restrict_iff' (measurableSet_strictTuple c n)] at h
  filter_upwards [h] with z hz
  intro hsz
  by_cases hAll : strictLabels c z = Finset.univ
  · convert hz (by
      simp only [strictTuple, Set.mem_univ_pi, Set.mem_Iio]
      exact fun i => (mem_strictLabels c z i).mp (hAll ▸ Finset.mem_univ i)) hsz using 1
    congr 1
    funext S
    rw [extendSmall_onPacket,hAll,Finset.inter_univ]
  · have hV : ∃ i : Fin n, i ∉ strictLabels c z := by
      by_contra! he
      exact hAll (Finset.eq_univ_of_forall he)
    obtain ⟨i,hi⟩ := hV
    have hU : insert i ((Finset.univ : Finset (Fin n)).erase i) = Finset.univ :=
      Finset.insert_erase (Finset.mem_univ i)
    rw [← hU,packetMobius_insert _ (Finset.notMem_erase i _)]
    have he : (fun S : Finset (Fin n) => kernelOnPacket (extendSmall c F) z (insert i S)) =
        kernelOnPacket (extendSmall c F) z := by
      funext S
      rw [extendSmall_onPacket,extendSmall_onPacket,Finset.insert_inter_of_notMem hi]
    rw [he,sub_self]

theorem cutoffCost_extendSmall (c : ℝ) (F : Kernel) :
    cutoffCost c (extendSmall c F) =
      ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ z, (GreavesQuadratic.ennKernel F n z * ∏ i, ENNReal.ofReal (z i)⁻¹)
          ∂GreavesSupport.tupleMeasure (openWindowBase c) n := by
  rw [cutoffCost_as_packet_integrals]
  have haxis := openWindow_eq_cutoffAxis c
  unfold cutoffAxis at haxis
  rw [← haxis]
  change (∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ z, (GreavesQuadratic.ennKernel (extendSmall c F) n z * ∏ i, ENNReal.ofReal (z i)⁻¹)
          ∂GreavesSupport.tupleMeasure (openWindowBase c) n) = _
  congr with n
  congr 1
  apply lintegral_congr_ae
  filter_upwards [strictTuple_ae c n] with z hz
  rw [GreavesQuadratic.ennKernel,GreavesQuadratic.ennKernel,extendSmall_eq c F z hz]

/-- Two enumerations of the same occurrence packet differ by a permutation. -/
theorem symmetric_reindex {F : Kernel}
    (hs : ∀ n (e : Equiv.Perm (Fin n)) z, F n (z ∘ e) = F n z)
    {m n : ℕ} (e : Fin m ≃ Fin n) (z : Fin n → ℝ) :
    F m (z ∘ e) = F n z := by
  have h : m = n := by simpa using Fintype.card_congr e
  subst n
  exact hs _ e z

theorem symmetric_extendSmall (c : ℝ) {F : Kernel}
    (hs : ∀ n (e : Equiv.Perm (Fin n)) z, F n (z ∘ e) = F n z)
    (n : ℕ) (e : Equiv.Perm (Fin n)) (z : Fin n → ℝ) :
    extendSmall c F n (z ∘ e) = extendSmall c F n z := by
  let S := strictLabels c (z ∘ e)
  let T := strictLabels c z
  let f : S ≃ T := e.subtypeEquiv (fun i => by simp [S,T,mem_strictLabels])
  let oS : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  let oT : Fin T.card ≃ T := (T.orderIsoOfFin rfl).toEquiv
  let e' : Fin S.card ≃ Fin T.card := (oS.trans f).trans oT.symm
  change F S.card (sortedPacket S (z ∘ e)) = F T.card (sortedPacket T z)
  rw [← symmetric_reindex hs e' (sortedPacket T z)]
  congr 1
  funext i
  have h : oT (e' i) = f (oS i) := by simp [e']
  exact congrArg z (congrArg Subtype.val h).symm

/-- Finite averaging over labels gives a globally pointwise symmetric
representative without changing the original small-box density. -/
def symmetrizeSmall (F : Kernel) : Kernel := fun n z =>
  (∑ e : Equiv.Perm (Fin n), F n (z ∘ e)) / Fintype.card (Equiv.Perm (Fin n))

theorem symmetrizeSmall_symmetric (F : Kernel) (n : ℕ) (e : Equiv.Perm (Fin n)) (z : Fin n → ℝ) :
    symmetrizeSmall F n (z ∘ e) = symmetrizeSmall F n z := by
  classical
  unfold symmetrizeSmall
  congr 1
  let E : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    ⟨fun f => f.trans e, fun f => f.trans e.symm, by intro f; ext i; simp, by intro f; ext i; simp⟩
  exact Equiv.sum_comp E (fun f : Equiv.Perm (Fin n) => F n (z ∘ f))

theorem measurable_symmetrizeSmall {F : Kernel}
    (hm : ∀ n, Measurable (F n)) (n : ℕ) : Measurable (symmetrizeSmall F n) := by
  classical
  apply Measurable.div _ measurable_const
  refine Finset.measurable_sum _ (fun e _ => ?_)
  exact (hm n).comp (Measurable.of_eval (fun i => measurable_pi_apply (e i)))

theorem symmetrizeSmall_ae {F : Kernel} {c : ℝ}
    (hs : ∀ n (e : Equiv.Perm (Fin n)), ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n,
      F n (z ∘ e) = F n z)
    (n : ℕ) : symmetrizeSmall F n =ᵐ[GreavesSupport.tupleMeasure (openWindowBase c) n] F n := by
  classical
  have h : ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n,
      ∀ e : Equiv.Perm (Fin n), F n (z ∘ e) = F n z := (ae_all_iff).mpr (hs n)
  filter_upwards [h] with z hz
  unfold symmetrizeSmall
  simp only [hz,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hp : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by positivity
  field_simp

@[simp] theorem symmetrizeSmall_empty (F : Kernel) :
    symmetrizeSmall F 0 Fin.elim0 = F 0 Fin.elim0 := by
  unfold symmetrizeSmall
  have h (e : Equiv.Perm (Fin 0)) : Fin.elim0 (α := ℝ) ∘ e = Fin.elim0 :=
    Subsingleton.elim _ _
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hp : (Fintype.card (Equiv.Perm (Fin 0)) : ℝ) ≠ 0 := by positivity
  field_simp

@[simp] theorem symmetrizeSmall_singleton (F : Kernel) (x : ℝ) :
    kernelSingleton (symmetrizeSmall F) x = kernelSingleton F x := by
  unfold kernelSingleton symmetrizeSmall
  simp only [Function.comp_def,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hp : (Fintype.card (Equiv.Perm (Fin 1)) : ℝ) ≠ 0 := by positivity
  field_simp

def extendSmallSym (c : ℝ) (F : Kernel) : Kernel := extendSmall c (symmetrizeSmall F)

local instance (c : ℝ) : SigmaFinite (openWindowBase c) := by
  unfold openWindowBase
  infer_instance

theorem smallLevel_congr {c b : ℝ} {F G : Kernel}
    (he : ∀ n, F n =ᵐ[GreavesSupport.tupleMeasure (openWindowBase c) n] G n)
    (hl : ∀ n, ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n, b < total z →
      packetMobius (kernelOnPacket F z) Finset.univ = 0) :
    ∀ n, ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n, b < total z →
      packetMobius (kernelOnPacket G z) Finset.univ = 0 := by
  intro n
  have hAll : ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n,
      ∀ S : Finset (Fin n), kernelOnPacket F z S = kernelOnPacket G z S := by
    rw [ae_all_iff]
    intro S
    exact (sortedPacket_quasiMeasurePreserving_measure (openWindowBase c) S).ae (he S.card)
  filter_upwards [hAll,hl n] with z hAll hz
  have hEq : kernelOnPacket F z = kernelOnPacket G z := funext hAll
  simpa only [hEq] using hz

theorem measurable_extendSmallSym (c : ℝ) {F : Kernel} (hm : ∀ n, Measurable (F n)) :
    ∀ n, Measurable (extendSmallSym c F n) :=
  measurable_extendSmall c (measurable_symmetrizeSmall hm)

theorem symmetric_extendSmallSym (c : ℝ) (F : Kernel) :
    ∀ n (e : Equiv.Perm (Fin n)) z, extendSmallSym c F n (z ∘ e) = extendSmallSym c F n z :=
  symmetric_extendSmall c (symmetrizeSmall_symmetric F)

theorem extendSmallSym_ae {c : ℝ} {F : Kernel}
    (hs : ∀ n (e : Equiv.Perm (Fin n)), ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n,
      F n (z ∘ e) = F n z)
    (n : ℕ) : extendSmallSym c F n =ᵐ[GreavesSupport.tupleMeasure (openWindowBase c) n] F n := by
  filter_upwards [symmetrizeSmall_ae hs n,strictTuple_ae c n] with z he hz
  exact (extendSmall_eq c (symmetrizeSmall F) z hz).trans he

theorem extendSmallSym_level {c b : ℝ} {F : Kernel}
    (hs : ∀ n (e : Equiv.Perm (Fin n)), ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n,
      F n (z ∘ e) = F n z)
    (hl : ∀ n, ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n, b < total z →
      packetMobius (kernelOnPacket F z) Finset.univ = 0) :
    positiveLevel (extendSmallSym c F) b :=
  extendSmall_level (smallLevel_congr (fun n => (symmetrizeSmall_ae hs n).symm) hl)

theorem extendSmallSym_nonneg {c : ℝ} {F : Kernel}
    (hs : ∀ n (e : Equiv.Perm (Fin n)), ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n,
      F n (z ∘ e) = F n z)
    (hn : ∀ n, ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n, 0 ≤ F n z) :
    positiveNonneg (extendSmallSym c F) := by
  apply extendSmall_nonneg
  intro n
  filter_upwards [hn n,symmetrizeSmall_ae hs n] with z h hz
  rw [hz]
  exact h

theorem extendSmallSym_ignore (c : ℝ) (F : Kernel) : ignoresLargeAE (extendSmallSym c F) c :=
  extendSmall_ignore c _

@[simp] theorem extendSmallSym_empty (c : ℝ) (F : Kernel) :
    extendSmallSym c F 0 Fin.elim0 = F 0 Fin.elim0 := by
  simp [extendSmallSym]

theorem extendSmallSym_singleton (c : ℝ) (F : Kernel) {x : ℝ} (hx : x < c) :
    kernelSingleton (extendSmallSym c F) x = kernelSingleton F x :=
  (extendSmall_singleton c _ hx).trans (symmetrizeSmall_singleton F x)

theorem cutoffCost_extendSmallSym {c : ℝ} {F : Kernel}
    (hs : ∀ n (e : Equiv.Perm (Fin n)), ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n,
      F n (z ∘ e) = F n z) :
    cutoffCost c (extendSmallSym c F) =
      ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ z, (GreavesQuadratic.ennKernel F n z * ∏ i, ENNReal.ofReal (z i)⁻¹)
          ∂GreavesSupport.tupleMeasure (openWindowBase c) n := by
  unfold extendSmallSym
  rw [cutoffCost_extendSmall]
  congr with n
  congr 1
  apply lintegral_congr_ae
  filter_upwards [symmetrizeSmall_ae hs n] with z hz
  simp only [GreavesQuadratic.ennKernel,hz]

#print axioms mem_strictLabels
#print axioms strictLabels_sortedPacket
#print axioms extendSmall_onPacket
#print axioms measurableSet_strictLabels
#print axioms openWindow_eq_cutoffAxis
#print axioms measurableSet_strictTuple
#print axioms restrict_strictTuple
#print axioms strictTuple_ae
#print axioms symmetric_reindex
#print axioms smallLevel_congr
#print axioms measurable_extendSmallSym
#print axioms symmetric_extendSmallSym
#print axioms extendSmallSym_ae
#print axioms extendSmallSym_level
#print axioms extendSmallSym_nonneg
#print axioms extendSmallSym_ignore
#print axioms extendSmallSym_empty
#print axioms extendSmallSym_singleton
#print axioms cutoffCost_extendSmallSym

#print axioms measurable_extendSmall
#print axioms symmetric_extendSmall
#print axioms symmetrizeSmall_symmetric
#print axioms measurable_symmetrizeSmall
#print axioms symmetrizeSmall_ae
#print axioms symmetrizeSmall_empty
#print axioms symmetrizeSmall_singleton
#print axioms extendSmall_eq
#print axioms extendSmall_empty
#print axioms extendSmall_singleton
#print axioms extendSmall_ignore
#print axioms extendSmall_nonneg
#print axioms extendSmall_level
#print axioms cutoffCost_extendSmall

end
end GreavesMarkedBudget
