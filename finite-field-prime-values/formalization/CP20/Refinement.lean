import CP20.QuadraticSaving

/-!
# Uniform cancellation after refining by a second modulus

Restriction to any union of residue classes modulo the new modulus
does not lose a factor in the estimate. The refinement need not be
coprime to the original modulus.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Classes
variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
theorem mod_iff {A B S : K[X]} (hS : S.Monic) :
    A %ₘ S = B %ₘ S ↔ S ∣ A-B := by
  refine ⟨fun h => ?_,modByMonic_eq_of_dvd_sub hS⟩
  have h1 := dvd_modByMonic_sub B S
  have h2 := dvd_modByMonic_sub A S
  rw [h] at h2
  simpa using dvd_sub h1 h2

theorem same_top {F S Y Z : K[X]} {D : ℕ} (hS : S ≠ 0)
    (hY : Y ∈ progression F S D) (hZ : Z ∈ progression F S D) :
    ∀ j, S.natDegree+D ≤ j → Y.coeff j = Z.coeff j :=
  fun j hj => ((mem_class_iff hS).mp hY).2 j hj |>.trans
    (((mem_class_iff hS).mp hZ).2 j hj).symm

theorem refined_fiber {F S T Y : K[X]} {D D' : ℕ}
    (hS : S ≠ 0) (hT : T.Monic) (hST : S ∣ T)
    (hw : T.natDegree+D' = S.natDegree+D) (hY : Y ∈ progression F S D)
    (P : K[X] → Prop) (hstable : ∀ Z, T ∣ Z-Y → P Z) :
    ((progression F S D).filter P).filter (fun Z => Z %ₘ T = Y %ₘ T) =
      progression Y T D' := by
  ext Z
  rw [Finset.mem_filter,Finset.mem_filter,mod_iff hT,mem_class_iff hT.ne_zero,hw]
  constructor
  · rintro ⟨⟨hz,_⟩,he⟩
    exact ⟨he,same_top hS hz hY⟩
  · rintro ⟨he,hz⟩
    obtain ⟨hy,ht⟩ := (mem_class_iff hS).mp hY
    have hd : S ∣ Z-F := by simpa using dvd_add (hST.trans he) hy
    exact ⟨⟨(mem_class_iff hS).mpr ⟨hd,fun j hj => (hz j hj).trans (ht j hj)⟩,
      hstable Z he⟩,he⟩

end CP20.Classes

namespace CP20.Difference
open Classes Quadratic
variable {K ι : Type} [Field K] [Fintype K] [CharP K 2] [Fintype ι]

theorem refined_bound {F S T : K[X]} {D : ℕ} (w : Window F S D)
    (hT : T.Monic) (hST : S ∣ T) (ht : 100*T.natDegree ≤ F.natDegree)
    (P : K[X] → Prop) (hstable : ∀ Y Z, P Y → T ∣ Z-Y → P Z)
    {c : ι → K} (hc : ∀ i, c i ≠ 0) (hd : ∑ i, (c i)⁻¹ ≠ 0) :
    (Fintype.card K : ℤ) ^ (F.natDegree/64) *
      |∑ Y ∈ (progression F S D).filter P, tupleSign c Y| ≤
      2 * (((progression F S D).filter P).card:ℤ) := by
  let A := (progression F S D).filter P
  let π := fun Y => Y %ₘ T
  let D' := S.natDegree + D - T.natDegree
  let q := (Fintype.card K:ℤ) ^ (F.natDegree/64)
  have hq : 0 ≤ q := pow_nonneg (Int.natCast_nonneg _) _
  have hw : T.natDegree + D' = S.natDegree + D := by
    have := w.wide
    unfold D'
    omega
  have he : ∀ u ∈ A.image π, q * |∑ Y ∈ A with π Y = u, tupleSign c Y| ≤
      2 * ((A.filter fun Y => π Y = u).card:ℤ) := by
    intro u hu
    obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hY,hP⟩ := Finset.mem_filter.mp hy
    have hdeg := (degree_and_lead w.nonzero w.monic.ne_zero w.top hY).1
    have w' : Window Y T D' := ⟨hT,by rw [hdeg];exact w.large,by rwa [hdeg],
      by rw [hw,hdeg];exact w.wide, by rw [hw,hdeg];exact w.top⟩
    have hf : A.filter (fun Z => π Z = π Y) = progression Y T D' :=
      refined_fiber w.monic.ne_zero hT hST hw hY P (fun Z => hstable Y Z hP)
    rw [hf,card_progression _ hT.ne_zero,Nat.cast_pow]
    unfold q
    rw [← hdeg]
    exact nonrelation_bound w' hc hd
  have hm : ∀ Y ∈ A, π Y ∈ A.image π := fun Y hY => Finset.mem_image_of_mem π hY
  change q * |∑ Y ∈ A, tupleSign c Y| ≤ 2 * (A.card:ℤ)
  rw [← Finset.sum_fiberwise_of_maps_to hm (tupleSign c)]
  calc
    _ ≤ q*∑ u ∈ A.image π, |∑ Y ∈ A with π Y = u, tupleSign c Y| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hq
    _ ≤ ∑ u ∈ A.image π, 2 * ((A.filter fun Y => π Y = u).card:ℤ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum he
    _ = _ := by
      rw [← Finset.mul_sum,← Nat.cast_sum]
      exact congrArg (fun n : ℕ => 2*(n:ℤ))
        (Finset.card_eq_sum_card_fiberwise (f:=π) (s:=A) (t:=A.image π) (fun _ hx => hm _ hx)).symm

end CP20.Difference
