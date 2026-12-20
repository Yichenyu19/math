import CP20.QuadraticResults
import CP20.LinearCount

/-!
# Bijective residue maps on polynomial progressions

The auxiliary map need not be linear.  It suffices that two values
coincide mod M exactly when their arguments coincide mod M.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Classes
variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
theorem coprime_congr {A B S : K[X]} (h : S ∣ B-A) (hc : IsCoprime S A) :
    IsCoprime S B := by
  obtain ⟨x,hx⟩ := h
  rw [show B=A+S*x by rw [←hx,add_sub_cancel]]
  exact hc.add_mul_left_right x

theorem short_mod {M : K[X]} (hM : M.Monic) (P : K[X]) :
    P %ₘ M ∈ short K M.natDegree := by
  rw [mem_short,← degree_eq_natDegree hM.ne_zero]
  exact degree_modByMonic_lt _ hM

theorem short_mod_eq {M P : K[X]} (hM : M.Monic) (hP : P ∈ short K M.natDegree) :
    P %ₘ M = P := by
  rw [modByMonic_eq_self_iff hM, degree_eq_natDegree hM.ne_zero]
  exact mem_short.mp hP

/-- Existence of a point in the progression taking any specified target
residue.  This includes the zero-dimensional case M=1. -/
theorem residue_surj {F S M : K[X]} {D : ℕ} (hM : M.Monic)
    (hc : IsCoprime S M) (hd : M.natDegree ≤ D)
    (g : K[X] → K[X]) (hg : ∀ A B, M ∣ g A - g B ↔ M ∣ A-B) (V : K[X]) :
    ∃ Y ∈ progression F S D, M ∣ g Y - V := by
  let f : ↥(short K M.natDegree) → ↥(short K M.natDegree) := fun p =>
    ⟨g (F+S*p.val) %ₘ M, short_mod hM _⟩
  have hi : Function.Injective f := by
    intro p r he
    have h : M ∣ (F+S*p.val) - (F+S*r.val) :=
      (hg _ _).mp ((mod_iff hM).mp (congrArg Subtype.val he))
    rw [add_sub_add_left_eq_sub, ← mul_sub] at h
    have k := (mod_iff hM).mpr (hc.symm.dvd_of_dvd_mul_left h)
    rw [short_mod_eq hM p.property, short_mod_eq hM r.property] at k
    exact Subtype.ext k
  obtain ⟨p,hp⟩ := Finite.injective_iff_surjective.mp hi ⟨V %ₘ M, short_mod hM _⟩
  have hp' : p.val ∈ short K D := mem_short.mpr
    ((mem_short.mp p.property).trans_le (by exact_mod_cast hd))
  exact ⟨_,Finset.mem_image.mpr ⟨p.val,hp',rfl⟩,(mod_iff hM).mp (congrArg Subtype.val hp)⟩

/-- Exact cardinality, without a lower bound on the field size. -/
theorem residue_card {F S M : K[X]} {D : ℕ} (hS : S.Monic) (hM : M.Monic)
    (hc : IsCoprime S M) (hd : M.natDegree ≤ D)
    (g : K[X] → K[X]) (hg : ∀ A B, M ∣ g A - g B ↔ M ∣ A-B) (V : K[X]) :
    ((progression F S D).filter (fun Y => M ∣ g Y - V)).card =
      Fintype.card K ^ (D-M.natDegree) := by
  obtain ⟨Y,hY,hv⟩ := residue_surj (F:=F) hM hc hd g hg V
  have hw : (S*M).natDegree + (D-M.natDegree) = S.natDegree+D := by
    rw [hS.natDegree_mul hM];omega
  have hstable : ∀ Z, S*M ∣ Z-Y → M ∣ g Z-V := by
    intro Z h
    have hh := (hg Z Y).mpr ((dvd_mul_left M S).trans h)
    simpa using dvd_add hh hv
  have he := refined_fiber hS.ne_zero (hS.mul hM) (dvd_mul_right _ _) hw hY
    (fun Z => M ∣ g Z-V) hstable
  have hp : ((progression F S D).filter (fun Z => M ∣ g Z - V)).filter
      (fun Z => Z %ₘ (S*M) = Y %ₘ (S*M)) =
      (progression F S D).filter (fun Z => M ∣ g Z - V) := by
    refine Finset.filter_true_of_mem fun Z hz => ?_
    obtain ⟨hZ,hv'⟩ := Finset.mem_filter.mp hz
    apply (mod_iff (hS.mul hM)).mpr
    refine hc.mul_dvd ?_ ((hg _ _).mp ?_)
    · simpa using dvd_sub ((mem_class_iff hS.ne_zero).mp hZ).1
        ((mem_class_iff hS.ne_zero).mp hY).1
    · simpa using dvd_sub hv' hv
  rw [hp] at he
  rw [he,card_progression _ (hS.mul hM).ne_zero]

end CP20.Classes
