import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Independent
import Mathlib.Data.Finset.Sort

/- The ambient pair has product module structure; sqdist explicitly uses the
Euclidean squared distance, NOT the product max metric on ℝ × ℝ. -/
noncomputable section
open Finset Set
namespace FX014.Normalize
abbrev Plane := ℝ × ℝ

def sqdist (p q : Plane) := (p.1-q.1)^2+(p.2-q.2)^2
def den (t : ℝ) := Real.sqrt (1+t^2)
theorem den_pos (t : ℝ) : 0 < den t := Real.sqrt_pos.mpr (by positivity)
theorem den_sq (t : ℝ) : (den t)^2 = 1+t^2 := Real.sq_sqrt (by positivity)

def rot (t : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun p := ((p.1+t*p.2)/den t, (p.2-t*p.1)/den t)
  map_add' p q := by apply Prod.ext <;> dsimp <;> ring
  map_smul' c p := by apply Prod.ext <;> dsimp <;> ring

def move (t a b : ℝ) : Plane →ᵃ[ℝ] Plane :=
  (AffineEquiv.constVAdd ℝ Plane (-a,-b)).toAffineMap.comp (rot t).toAffineMap

theorem move_apply (t a b : ℝ) (p : Plane) :
    move t a b p = ((rot t p).1-a, (rot t p).2-b) := by
  change (-a+(rot t p).1, -b+(rot t p).2) = ((rot t p).1-a,(rot t p).2-b)
  apply Prod.ext <;> simp only <;> ring

theorem isometry_sq (t a b : ℝ) (p q : Plane) :
    sqdist (move t a b p) (move t a b q) = sqdist p q := by
  rw [move_apply, move_apply]
  simp only [sqdist, sub_sub_sub_cancel_right]
  change (((p.1+t*p.2)/den t) - (q.1+t*q.2)/den t)^2 +
    (((p.2-t*p.1)/den t) - (q.2-t*q.1)/den t)^2 = _
  rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div, den_sq]
  apply (div_eq_iff (show 1+t^2 ≠ 0 by positivity)).mpr
  ring

theorem convex_pullback {ι : Type*} (F : Plane →ᵃ[ℝ] Plane) (p : ι → Plane)
    (h : ConvexIndependent ℝ (fun i => F (p i))) : ConvexIndependent ℝ p := by
  intro s i hi
  apply h s i
  have hh : F (p i) ∈ F '' convexHull ℝ (p '' s) := ⟨p i,hi,rfl⟩
  rwa [F.image_convexHull, Set.image_image] at hh

/-- No general-position assumption. The projection slope avoids only the
finite list of exceptional values induced by pairs of sites. -/
theorem exists_distinct_abscissa {ι : Type*} [Fintype ι] (p : ι → Plane)
    (hp : Function.Injective p) : ∃ t : ℝ, Function.Injective (fun i => (rot t (p i)).1) := by
  classical
  let slope := fun v : ι × ι => ((p v.2).1-(p v.1).1)/((p v.1).2-(p v.2).2)
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (Finset.univ.image slope)
  refine ⟨t, ?_⟩
  intro i k he
  change ((p i).1+t*(p i).2)/den t = ((p k).1+t*(p k).2)/den t at he
  have he' := (div_left_inj' (ne_of_gt (den_pos t))).mp he
  by_cases hy : (p i).2 = (p k).2
  · exact hp (Prod.ext (by rw [hy] at he'; linarith) hy)
  · exfalso
    apply ht
    apply mem_image.mpr
    refine ⟨(i,k),mem_univ _,?_⟩
    dsimp [slope]
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    linarith only [he', mul_sub t (p i).2 (p k).2]

/-- Rigid coordinates in the D-by-D box with distinct abscissas. All pair
distances are preserved exactly, so in particular so is unit separation. -/
theorem normalize {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → Plane)
    (hp : Function.Injective p) (D : ℝ) (hD : 0 ≤ D)
    (diam : ∀ i k, sqdist (p i) (p k) ≤ D^2) :
    ∃ F : Plane →ᵃ[ℝ] Plane,
      (∀ i k, sqdist (F (p i)) (F (p k)) = sqdist (p i) (p k)) ∧
      (Function.Injective (fun i => (F (p i)).1)) ∧
      (∀ i, (F (p i)).1 ∈ Icc (0:ℝ) D ∧ (F (p i)).2 ∈ Icc (0:ℝ) D) := by
  classical
  obtain ⟨t,ht⟩ := exists_distinct_abscissa p hp
  obtain ⟨i,_,hmx⟩ := Finset.exists_min_image Finset.univ (fun k => (rot t (p k)).1) univ_nonempty
  obtain ⟨k,_,hmy⟩ := Finset.exists_min_image Finset.univ (fun k => (rot t (p k)).2) univ_nonempty
  let a := (rot t (p i)).1
  let b := (rot t (p k)).2
  let F := move t a b
  refine ⟨F,fun u v => isometry_sq _ _ _ _ _, ?_, ?_⟩
  · intro u v huv
    apply ht
    change (move t a b (p u)).1 = (move t a b (p v)).1 at huv
    simpa only [move_apply, sub_left_inj] using huv
  · intro u
    have hdx := (isometry_sq t 0 0 (p u) (p i)).trans_le (diam u i)
    have hdy := (isometry_sq t 0 0 (p u) (p k)).trans_le (diam u k)
    simp only [move_apply, sqdist, sub_zero] at hdx hdy
    change (move t a b (p u)).1 ∈ _ ∧ (move t a b (p u)).2 ∈ _
    rw [move_apply]
    have lo1 := hmx u (mem_univ _)
    have lo2 := hmy u (mem_univ _)
    dsimp [a,b]
    exact ⟨⟨sub_nonneg.mpr lo1, by nlinarith [sq_nonneg ((rot t (p u)).2-(rot t (p i)).2)]⟩,
      ⟨sub_nonneg.mpr lo2, by nlinarith [sq_nonneg ((rot t (p u)).1-(rot t (p k)).1)]⟩⟩

/-- A true order of the sites, not merely absence of coincident abscissas. -/
theorem sort_by {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : Function.Injective f) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, StrictMono (fun i => f (e i)) := by
  classical
  letI := LinearOrder.lift' f hf
  let g := (Finset.univ : Finset ι).orderEmbOfFin Finset.card_univ
  have bij := (Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, Fintype.card_fin _⟩
  refine ⟨Equiv.ofBijective g bij,?_⟩
  intro i k hi
  exact g.strictMono hi

/-- Sentinel at the right edge of the box: even the flight out of the last
site is nonnegative. No extra site among the n occupied indices is added. -/
def pad {N : ℕ} (q : Fin N → Plane) (D : ℝ) (i : ℕ) : Plane :=
  if hi : i < N then q ⟨i,hi⟩ else (D,D)

theorem pad_lt {N : ℕ} (q : Fin N → Plane) (D : ℝ)
    (hinc : StrictMono (fun i => (q i).1)) {i k : ℕ} (hi : i<N) (hk : k<N) (hik : i<k) :
    (pad q D i).1 < (pad q D k).1 := by
  simpa only [pad, dif_pos hi, dif_pos hk] using hinc (show (⟨i,hi⟩ : Fin N) < ⟨k,hk⟩ from hik)

theorem pad_next {N : ℕ} (q : Fin N → Plane) (D : ℝ)
    (hinc : StrictMono (fun i => (q i).1)) (hbox : ∀ k, (q k).1 ≤ D)
    (i : ℕ) (hi : i<N) : (pad q D i).1 ≤ (pad q D (i+1)).1 := by
  by_cases hk : i+1 < N
  · exact (pad_lt q D hinc hi hk (by omega)).le
  · simpa only [pad, dif_pos hi, dif_neg hk] using hbox ⟨i,hi⟩

/-- Return the numerical witness to the same number of original labels. -/
theorem transfer {ι : Type*} {N : ℕ} (p : ι → Plane) (F : Plane →ᵃ[ℝ] Plane)
    (e : Fin N ≃ ι) (D : ℝ) (T : Finset ℕ) (hr : T ⊆ range N)
    (hc : ConvexIndependent ℝ (fun i : T => (pad (fun k => F (p (e k))) D i))) :
    ∃ S : Finset ι, S.card = T.card ∧ ConvexIndependent ℝ (fun i : S => p i) := by
  classical
  let g : T → ι := fun i => e ⟨i,mem_range.mp (hr i.2)⟩
  have hg : Function.Injective g := by
    intro i k hh
    exact Subtype.ext (congrArg Fin.val (e.injective hh))
  let S := (univ : Finset T).image g
  let w : T → S := fun i => ⟨g i,mem_image_of_mem _ (mem_univ _)⟩
  have hw : Function.Bijective w := by
    constructor
    · intro i k h
      exact hg (congrArg Subtype.val h)
    · rintro ⟨k,hk⟩
      obtain ⟨i,_,hi⟩ := mem_image.mp hk
      exact ⟨i,Subtype.ext hi⟩
  let iso := Equiv.ofBijective w hw
  have h1 : ConvexIndependent ℝ (fun i : T => p (g i)) := by
    apply convex_pullback F
    convert hc using 1
    funext i
    simp only [pad,dif_pos (mem_range.mp (hr i.2))]
    rfl
  refine ⟨S,?_,?_⟩
  · simp [S,card_image_of_injective _ hg]
  · have h := h1.comp_embedding iso.symm.toEmbedding
    convert h using 1
    funext i
    exact (congrArg (fun j : S => p j) (iso.apply_symm_apply i)).symm

#print axioms sort_by
#print axioms pad_next
#print axioms transfer
#print axioms normalize
#print axioms convex_pullback
end FX014.Normalize
