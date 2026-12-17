import GreavesPositiveKernelWindow
import Mathlib.MeasureTheory.Group.Prod

/-! Pull the three-body level identity back under a determinant-one
absolute-value affine map, then take almost-everywhere Fubini slices. -/
namespace GreavesSecondOrder
open Finset MeasureTheory Set
open scoped BigOperators ENNReal

def tripleCoordinates (x y w : ℝ) : Fin 3 → ℝ :=
  fun i => if i=0 then x else if i=1 then y else w

def kernelTriple (K : (n : Nat) → (Fin n → ℝ) → ℝ) (x y w : ℝ) : ℝ :=
  K 3 (tripleCoordinates x y w)

noncomputable def tripleLebesgue : Measure (ℝ × (ℝ × ℝ)) :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)

def tripleTuple (z : ℝ × (ℝ × ℝ)) : Fin 3 → ℝ :=
  tripleCoordinates z.1 z.2.1 z.2.2

theorem tripleTuple_volume_preserving :
    MeasurePreserving tripleTuple tripleLebesgue
      (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) := by
  have hM : Measurable tripleTuple := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  refine ⟨hM, ?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  have hPre : tripleTuple ⁻¹' Set.univ.pi S = S 0 ×ˢ (S 1 ×ˢ S 2) := by
    ext z
    change tripleTuple z ∈ Set.univ.pi S ↔ z ∈ S 0 ×ˢ (S 1 ×ˢ S 2)
    rw [Set.mem_univ_pi, Set.mem_prod, Set.mem_prod]
    constructor
    · intro h
      exact ⟨h 0,h 1,h 2⟩
    · intro h i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
  rw [Measure.map_apply hM (.univ_pi hS), hPre, tripleLebesgue,
    Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three, mul_assoc]

noncomputable def addWindowHeight (z : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  (z.1+(z.2.1+z.2.2), z.2)

theorem addWindowHeight_volume_preserving :
    MeasurePreserving addWindowHeight tripleLebesgue tripleLebesgue := by
  let V : Measure ℝ := volume
  let P : Measure (ℝ × ℝ) := V.prod V
  have hSkew : MeasurePreserving (fun z : (ℝ × ℝ) × ℝ => (z.1,z.2+(z.1.1+z.1.2)))
      (P.prod V) (P.prod V) := by
    apply (MeasurePreserving.id P).skew_product (g := fun p x => x+(p.1+p.2))
    · change Measurable (fun z : (ℝ × ℝ) × ℝ => z.2+(z.1.1+z.1.2))
      fun_prop
    · exact ae_of_all _ (fun p => (measurePreserving_add_right V (p.1+p.2)).map_eq)
  exact (Measure.measurePreserving_swap (μ := P) (ν := V)).comp
    (hSkew.comp (Measure.measurePreserving_swap (μ := V) (ν := P)))

noncomputable def affineSliceInput (z : ℝ × (ℝ × ℝ)) : Fin 3 → ℝ :=
  tripleCoordinates (z.1+(z.2.1+z.2.2)) (1/2-z.2.1) (1/2-z.2.2)

theorem affineSliceInput_volume_preserving : MeasurePreserving affineSliceInput tripleLebesgue
    (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) := by
  have hRef := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (halfShift_volume_preserving.prod halfShift_volume_preserving)
  exact tripleTuple_volume_preserving.comp (hRef.comp addWindowHeight_volume_preserving)

private theorem packetMobius_three_zero_explicit (C : Finset (Fin 3) → ℝ)
    (h0 : C ∅ = 1) (hZero : packetMobius C univ = 0) :
    C univ = C {0,1} + C {0,2} + (C {1,2} - C {1} - C {2} + 1) - C {0} := by
  -- The artificial constant weights here are only a way of invoking the
  -- three-label combinatorial lemma; no hypothesis about the actual weights is used.
  have hLevel : ∀ S ⊆ (univ : Finset (Fin 3)),
      (1:ℝ) < ∑ _i ∈ S, (1:ℝ)/2 → packetMobius C S = 0 := by
    intro S _ hS
    rw [Finset.sum_const,nsmul_eq_mul] at hS
    have hc₁ : 3 ≤ S.card := by
      by_contra h
      have h₂ : S.card ≤ 2 := by omega
      have h₃ : (S.card:ℝ) ≤ 2 := by exact_mod_cast h₂
      linarith
    have hc₂ : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    have he : S = (Finset.univ : Finset (Fin 3)) := Finset.eq_univ_of_card S (by simp; omega)
    rwa [he]
  have hh := labelled_quadratic_expansion (univ : Finset (Fin 3)) (fun _ => (1:ℝ)/2)
    C (packetMobius C) h0 (fun S _ => packetMobius_inversion C S) hLevel
    (fun _ _ => by norm_num)
  have hPairs : orderedPairs (univ : Finset (Fin 3)) = {((0,1) : Fin 3 × Fin 3),(0,2),(1,2)} := by
    decide
  rw [Fin.sum_univ_three, hPairs,
    Finset.sum_insert (show ((0,1) : Fin 3 × Fin 3) ∉ {(0,2),(1,2)} by decide),
    Finset.sum_pair (show ((0,2) : Fin 3 × Fin 3) ≠ (1,2) by decide)] at hh
  linarith

theorem kernelTriple_three_identity (K : (n : Nat) → (Fin n → ℝ) → ℝ)
    (h0 : K 0 Fin.elim0 = 1) (ω : Fin 3 → ℝ)
    (hLambda : packetMobius (kernelOnPacket K ω) univ = 0) :
    K 3 ω =
      kernelPair K (ω 0) (ω 1) + kernelPair K (ω 0) (ω 2) +
        (kernelPair K (ω 1) (ω 2) - kernelSingleton K (ω 1) - kernelSingleton K (ω 2) + 1) -
      kernelSingleton K (ω 0) := by
  have hh := packetMobius_three_zero_explicit (kernelOnPacket K ω)
    ((kernelOnPacket_empty K ω).trans h0) hLambda
  rwa [kernelOnPacket_univ,
    kernelOnPacket_pair K ω (by decide : (0:Fin 3)<1),
    kernelOnPacket_pair K ω (by decide : (0:Fin 3)<2),
    kernelOnPacket_pair K ω (by decide : (1:Fin 3)<2),
    kernelOnPacket_singleton, kernelOnPacket_singleton, kernelOnPacket_singleton] at hh

theorem tripleCoordinates_complete (ω : Fin 3 → ℝ) :
    tripleCoordinates (ω 0) (ω 1) (ω 2) = ω := by
  funext i
  fin_cases i <;> simp [tripleCoordinates]

/-- In actual Lebesgue slices: the conclusion is only for almost every
height h and then almost every pair (u,v). No prescribed plane is sampled
from an exceptional ambient set. -/
theorem cardinal_kernel_ae_affine_slice {b : ℝ} (hb : b ≤ 1/6)
    (K : (n : Nat) → (Fin n → ℝ) → ℝ) (h0 : K 0 Fin.elim0 = 1)
    (hNonnegative : ∀ᵐ ω ∂Measure.pi (fun _ : Fin 3 => openWindowBase 1), 0 ≤ K 3 ω)
    (hLevel : ∀ᵐ ω ∂Measure.pi (fun _ : Fin 3 => openWindowBase 1),
      1 < ∑ i, ω i → packetMobius (kernelOnPacket K ω) univ = 0) :
    ∀ᵐ h ∂openWindowBase (1/2), ∀ᵐ z ∂(openWindowBase b).prod (openWindowBase b),
      let x := z.1+z.2+h
      let y := 1/2-z.1
      let w := 1/2-z.2
      kernelTriple K x y w =
        kernelPair K x y + kernelPair K x w +
        (kernelPair K y w - kernelSingleton K y - kernelSingleton K w + 1) -
        kernelSingleton K x ∧
      0 ≤ kernelTriple K x y w := by
  let V := Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))
  let box : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ => Ioo 0 1)
  have hbox : MeasurableSet box := .univ_pi fun _ => measurableSet_Ioo
  have hRestr : V.restrict box = Measure.pi (fun _ : Fin 3 => openWindowBase 1) := by
    exact Measure.restrict_pi_pi (fun _ : Fin 3 => (volume : Measure ℝ)) (fun _ => Ioo 0 1)
  have hGood : ∀ᵐ ω ∂V, ω ∈ box →
      0 ≤ K 3 ω ∧ (1 < ∑ i, ω i → packetMobius (kernelOnPacket K ω) univ = 0) := by
    apply (ae_restrict_iff' hbox).mp
    rw [hRestr]
    exact hNonnegative.and hLevel
  have hAffine := affineSliceInput_volume_preserving.quasiMeasurePreserving.tendsto_ae.eventually hGood
  let ν : Measure ℝ := openWindowBase (1/2)
  let ρ : Measure ℝ := openWindowBase b
  let P := ν.prod (ρ.prod ρ)
  have hP : P ≤ tripleLebesgue :=
    Measure.prod_mono Measure.restrict_le_self
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have hHeight : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂P, p.1 ∈ Ioo (0:ℝ) (1/2) :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ρ.prod ρ)).tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Ioo)
  have hPair : ∀ᵐ z ∂ρ.prod ρ, z.1 ∈ Ioo (0:ℝ) b ∧ z.2 ∈ Ioo (0:ℝ) b :=
    ((Measure.quasiMeasurePreserving_fst (μ := ρ) (ν := ρ)).tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Ioo)).and
    ((Measure.quasiMeasurePreserving_snd (μ := ρ) (ν := ρ)).tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Ioo))
  have hUV : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂P, p.2.1 ∈ Ioo (0:ℝ) b ∧ p.2.2 ∈ Ioo (0:ℝ) b :=
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ρ.prod ρ)).tendsto_ae.eventually hPair
  let Q : ℝ × (ℝ × ℝ) → Prop := fun p =>
    let x := p.2.1+p.2.2+p.1
    let y := 1/2-p.2.1
    let w := 1/2-p.2.2
    kernelTriple K x y w =
      kernelPair K x y + kernelPair K x w +
      (kernelPair K y w - kernelSingleton K y - kernelSingleton K w + 1) -
      kernelSingleton K x ∧ 0 ≤ kernelTriple K x y w
  change ∀ᵐ h ∂ν, ∀ᵐ z ∂ρ.prod ρ, Q (h,z)
  refine Measure.ae_ae_of_ae_prod (μ := ν) (ν := ρ.prod ρ) (p := Q) ?_
  filter_upwards [hAffine.filter_mono (ae_mono hP),hHeight,hUV] with p hA hh hUV'
  have hu := hUV'.1
  have hv := hUV'.2
  have hPbox : affineSliceInput p ∈ box := by
    apply Set.mem_univ_pi.mpr
    intro i
    fin_cases i <;> simp [affineSliceInput,tripleCoordinates,Set.mem_Ioo] <;>
      constructor <;> linarith [hh.1,hh.2,hu.1,hu.2,hv.1,hv.2]
  have hs : 1 < ∑ i, affineSliceInput p i := by
    rw [Fin.sum_univ_three]
    simp [affineSliceInput,tripleCoordinates]
    linarith [hh.1]
  have ha := hA hPbox
  have hident := kernelTriple_three_identity K h0 (affineSliceInput p) (ha.2 hs)
  have hx : p.1+(p.2.1+p.2.2) = p.2.1+p.2.2+p.1 := by ring
  simpa [Q,kernelTriple, affineSliceInput, tripleCoordinates, hx] using And.intro hident ha.1

#print axioms tripleTuple_volume_preserving
#print axioms addWindowHeight_volume_preserving
#print axioms affineSliceInput_volume_preserving
#print axioms packetMobius_three_zero_explicit
#print axioms kernelTriple_three_identity
#print axioms tripleCoordinates_complete
#print axioms cardinal_kernel_ae_affine_slice
end GreavesSecondOrder

#print axioms GreavesSecondOrder.packetMobius_three_zero_explicit
