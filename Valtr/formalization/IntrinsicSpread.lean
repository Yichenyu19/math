import ScaleFree

/- Intrinsic spread: the program computes the finite set of Euclidean
distances between *distinct* labels, then takes its largest and smallest
members. No distance witnesses, ordering, or geometric parameters are inputs. -/
noncomputable section
open Finset FX014.Normalize FX014.Scale
namespace FX014.Valtr

def distances {ι : Type*} [Fintype ι] (p : ι → Plane) : Finset ℝ := by
  classical
  exact ((univ : Finset (ι × ι)).filter (fun a => a.1 ≠ a.2)).image
    (fun a => euclidean (p a.1) (p a.2))

theorem mem_distances {ι : Type*} [Fintype ι] (p : ι → Plane) (t : ℝ) :
    t ∈ distances p ↔ ∃ i k, i ≠ k ∧ euclidean (p i) (p k) = t := by
  classical
  constructor
  · intro h
    obtain ⟨⟨i,k⟩,hm,he⟩ := mem_image.mp h
    exact ⟨i,k,(mem_filter.mp hm).2,he⟩
  · rintro ⟨i,k,hne,rfl⟩
    exact mem_image.mpr ⟨(i,k),mem_filter.mpr ⟨mem_univ _,hne⟩,rfl⟩

theorem distances_nonempty {ι : Type*} [Fintype ι] (p : ι → Plane)
    (hn : 1 < Fintype.card ι) : (distances p).Nonempty := by
  obtain ⟨i,k,h⟩ := Fintype.one_lt_card_iff.mp hn
  exact ⟨_,(mem_distances p _).mpr ⟨i,k,h,rfl⟩⟩

def spread {ι : Type*} [Fintype ι] (p : ι → Plane) (hn : 1 < Fintype.card ι) : ℝ :=
  (distances p).max' (distances_nonempty p hn) /
    (distances p).min' (distances_nonempty p hn)

theorem euclidean_pos_of_ne (p q : Plane) (hne : p ≠ q) : 0 < euclidean p q := by
  apply Real.sqrt_pos.mpr
  unfold sqdist
  by_cases h : p.1 = q.1
  · have hh : p.2 ≠ q.2 := fun he => hne (Prod.ext h he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hh))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)

/-- Valtr's lower estimate on the input's own maximum/minimum distance
ratio. Apart from at least two distinct labeled points, there are no input
conditions and the witness consists of indices from the original input. -/
theorem intrinsic {ι : Type*} [Fintype ι] (p : ι → Plane)
    (hn : 1 < Fintype.card ι) (hp : Function.Injective p) :
    ∃ S : Finset ι, ((Fintype.card ι : ℝ) / spread p hn)^((2:ℝ)/3)/1310720 ≤ (S.card:ℝ) ∧
      ConvexIndependent ℝ (fun i : S => p i) := by
  classical
  letI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hn
  let s := distances p
  have hs : s.Nonempty := distances_nonempty p hn
  let δ := s.min' hs
  let M := s.max' hs
  have hδ : 0 < δ := by
    obtain ⟨i,k,hne,h⟩ := (mem_distances p δ).mp (s.min'_mem hs)
    rw [← h]
    exact euclidean_pos_of_ne _ _ (fun e => hne (hp e))
  have hM : δ ≤ M := s.min'_le_max' hs
  have hsep (i k : ι) (hne : i ≠ k) : δ ≤ euclidean (p i) (p k) :=
    s.min'_le _ ((mem_distances p _).mpr ⟨i,k,hne,rfl⟩)
  have hdiam (i k : ι) : euclidean (p i) (p k) ≤ M := by
    by_cases h : i=k
    · subst k
      simpa [euclidean,sqdist] using hδ.le.trans hM
    · exact s.le_max' _ ((mem_distances p _).mpr ⟨i,k,h,rfl⟩)
  obtain ⟨S,hS,hc⟩ := in_euclidean_distances p δ M hδ hM hsep hdiam
  refine ⟨S,?_,hc⟩
  change ((Fintype.card ι : ℝ) / (M/δ))^((2:ℝ)/3)/1310720 ≤ _
  rwa [div_div_eq_mul_div]

#print axioms intrinsic
end FX014.Valtr
