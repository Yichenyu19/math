import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

open MeasureTheory Finset
open scoped BigOperators ENNReal
noncomputable section
namespace GreavesSupport

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def selectionOrder (S : Finset ι) : Fin S.card ≃ {i // i ∈ S} :=
  (S.orderIsoOfFin rfl).toEquiv

def complementOrder (S : Finset ι) : Fin Sᶜ.card ≃ {i // i ∉ S} :=
  ((Sᶜ.orderIsoOfFin rfl).toEquiv).trans
    (Equiv.subtypeEquivRight (fun i => Finset.mem_compl))

/-- Split a labeled tuple into its selected and unselected coordinates,
with both tuples indexed in the induced increasing order. -/
def packetPartition (S : Finset ι) :
    (ι → ℝ) ≃ᵐ ((Fin S.card → ℝ) × (Fin Sᶜ.card → ℝ)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i ∈ S)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin S.card => ℝ) (selectionOrder S).symm).prodCongr
     (MeasurableEquiv.piCongrLeft (fun _ : Fin Sᶜ.card => ℝ) (complementOrder S).symm))

theorem packetPartition_first (S : Finset ι) (z : ι → ℝ) (i : Fin S.card) :
    (packetPartition S z).1 i = z (selectionOrder S i) := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin S.card => ℝ) (selectionOrder S).symm
    (fun j : {i // i ∈ S} => z j) i = _
  simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin S.card => ℝ) (selectionOrder S).symm
    (fun j : {i // i ∈ S} => z j) (selectionOrder S i))

theorem packetPartition_second (S : Finset ι) (z : ι → ℝ) (i : Fin Sᶜ.card) :
    (packetPartition S z).2 i = z (complementOrder S i) := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin Sᶜ.card => ℝ) (complementOrder S).symm
    (fun j : {i // i ∉ S} => z j) i = _
  simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin Sᶜ.card => ℝ) (complementOrder S).symm
    (fun j : {i // i ∉ S} => z j) (complementOrder S i))

theorem packetPartition_add (S : Finset ι) (z : ι → ℝ) :
    (∑ i, z i) = (∑ i, (packetPartition S z).1 i) +
      (∑ i, (packetPartition S z).2 i) := by
  rw [show (∑ i, (packetPartition S z).1 i) =  ∑ j : {i // i ∈ S}, z j from by
    simp_rw [packetPartition_first]
    exact (selectionOrder S).sum_comp (fun j : {i // i ∈ S} => z j)]
  rw [show (∑ i, (packetPartition S z).2 i) =  ∑ j : {i // i ∉ S}, z j from by
    simp_rw [packetPartition_second]
    exact (complementOrder S).sum_comp (fun j : {i // i ∉ S} => z j)]
  convert (Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ S) z).symm using 3
  ext i
  simp

theorem packetPartition_preserves (S : Finset ι) (ν : Measure ℝ) [SigmaFinite ν] :
    MeasurePreserving (packetPartition S) (Measure.pi (fun _ : ι => ν))
      ((Measure.pi (fun _ : Fin S.card => ν)).prod
        (Measure.pi (fun _ : Fin Sᶜ.card => ν))) := by
  have h₁ := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => ν) (fun i => i ∈ S)
  have h₂ := (measurePreserving_piCongrLeft (fun _ : Fin S.card => ν) (selectionOrder S).symm).prod
      (measurePreserving_piCongrLeft (fun _ : Fin Sᶜ.card => ν) (complementOrder S).symm)
  have hinst : Subtype.fintype (fun i : ι => i ∈ S) = Finset.Subtype.fintype S :=
    Subsingleton.elim _ _
  rw [hinst] at h₁
  exact h₂.comp h₁

/-- For a nonnegative integrand, the labeled split gives a literal
iterated Tonelli integral, including a measurable test of the total. -/
theorem lintegral_packetPartition (S : Finset ι) (ν : Measure ℝ) [SigmaFinite ν]
    (G : (Fin S.card → ℝ) × (Fin Sᶜ.card → ℝ) → ℝ≥0∞)
    (hG : Measurable G) :
    (∫⁻ z, G (packetPartition S z) ∂Measure.pi (fun _ : ι => ν)) =
      ∫⁻ x : Fin S.card → ℝ, ∫⁻ y : Fin Sᶜ.card → ℝ, G (x,y)
        ∂Measure.pi (fun _ => ν) ∂Measure.pi (fun _ => ν) := by
  rw [← (packetPartition_preserves S ν).lintegral_map_equiv G (packetPartition S)]
  exact lintegral_prod G hG.aemeasurable

/-- Signed Fubini uses integrability on the product space; in the
damped-support application this is supplied by a bounded total window. -/
theorem integral_packetPartition (S : Finset ι) (ν : Measure ℝ) [SigmaFinite ν]
    (G : (Fin S.card → ℝ) × (Fin Sᶜ.card → ℝ) → ℝ)
    (hG : Integrable G ((Measure.pi (fun _ => ν)).prod (Measure.pi (fun _ => ν)))) :
    (∫ z, G (packetPartition S z) ∂Measure.pi (fun _ : ι => ν)) =
      ∫ x : Fin S.card → ℝ, ∫ y : Fin Sᶜ.card → ℝ, G (x,y)
        ∂Measure.pi (fun _ => ν) ∂Measure.pi (fun _ => ν) := by
  rw [(packetPartition_preserves S ν).integral_comp' G]
  exact integral_prod G hG

/-- The factorial normalizations in the split and original packet series
agree after summing over subsets of cardinality k. -/
theorem card_split_normalization (k j : ℕ) :
    (1 : ℝ) / (k.factorial * j.factorial : ℕ) =
      ((k+j).choose k : ℝ) / ((k+j).factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ k+j by omega)
  have hn : k+j-k=j := by omega
  rw [hn] at h
  have hr : (((k+j).choose k : ℕ) : ℝ) * ((k.factorial : ℕ) : ℝ) *
      ((j.factorial : ℕ) : ℝ) = (((k+j).factorial : ℕ) : ℝ) := by
    exact_mod_cast h
  have hk0 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hj0 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hkj0 : ((k+j).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k+j)
  push_cast
  field_simp [hk0, hj0, hkj0]
  nlinarith only [hr]

#print axioms packetPartition_add
#print axioms packetPartition_preserves
#print axioms lintegral_packetPartition
#print axioms integral_packetPartition
#print axioms card_split_normalization

end GreavesSupport
