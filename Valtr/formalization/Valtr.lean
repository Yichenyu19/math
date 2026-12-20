import OrderedMain
import Normalize
noncomputable section
open Set Finset FX014.Normalize
namespace FX014.Valtr

/-- Planar spread lower bound without any input coordinate order, generic
position, phase hypotheses, or formalization-specific certificate. Squared
Euclidean distances are used because the product ℝ×ℝ carries the max metric
in mathlib. The finite type labels the original physical sites, including
collinear configurations. -/
theorem normalized {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → Plane) (D : ℝ)
    (hD : 1 ≤ D)
    (sep : ∀ i k, i ≠ k → 1 ≤ sqdist (p i) (p k))
    (diam : ∀ i k, sqdist (p i) (p k) ≤ D^2) :
    ∃ S : Finset ι, ((Fintype.card ι : ℝ)/D)^((2:ℝ)/3) / (5*262144) ≤ (S.card:ℝ) ∧
      ConvexIndependent ℝ (fun i : S => p i) := by
  classical
  let N := Fintype.card ι
  have hN : 0 < N := Fintype.card_pos
  have hd : 0 < D := by linarith
  by_cases hbig : D ≤ (N:ℝ)
  · have hinj : Function.Injective p := by
      intro a b hab
      by_contra hn
      have hs := sep a b hn
      rw [hab] at hs
      simp [sqdist] at hs
      linarith
    obtain ⟨F,iso,proj,box⟩ := normalize p hinj D hd.le diam
    obtain ⟨σ,hinc⟩ := sort_by (fun i => (F (p i)).1) proj
    let q : Fin N → Plane := fun i => F (p (σ i))
    let u := pad q D
    have hboxY (i : ℕ) (hi : i<N) : (u i).2 ∈ Icc 0 D := by
      simpa only [u,pad,dif_pos hi,q] using (box (σ ⟨i,hi⟩)).2
    have hsy (i : ℕ) (hi : i<N) (k : ℕ) (hk : k<N) (hik : i ≠ k) :
        1 ≤ ((u i).1-(u k).1)^2 + ((u i).2-(u k).2)^2 := by
      have hne : σ ⟨i,hi⟩ ≠ σ ⟨k,hk⟩ := fun hh => hik (congrArg Fin.val (σ.injective hh))
      have hs := (sep _ _ hne).trans_eq (iso (σ ⟨i,hi⟩) (σ ⟨k,hk⟩)).symm
      simpa only [u,pad,dif_pos hi,dif_pos hk,q,sqdist] using hs
    have span : (u N).1-(u 0).1 ≤ D := by
      have hl := (box (σ ⟨0,hN⟩)).1.1
      simpa only [u,pad,dif_neg (lt_irrefl N),dif_pos hN,q,sub_le_self_iff] using hl
    obtain ⟨T,hT,hs,hc⟩ := FX014.Ordered.main u N D hD hbig hboxY
      (fun i hi k hk hik => pad_lt q D hinc hi hk hik)
      (fun i hi => pad_next q D hinc (fun k => (box (σ k)).1.2) i hi) span hsy
    obtain ⟨S,hcard,hc'⟩ := transfer p F σ D T hT hc
    exact ⟨S,by simpa only [hcard] using hs,hc'⟩
  · let a : ι := Classical.choice ‹Nonempty ι›
    let S : Finset ι := {a}
    haveI : Subsingleton S := by
      constructor
      intro i k
      apply Subtype.ext
      have hi : (i:ι)=a := Finset.mem_singleton.mp i.2
      have hk : (k:ι)=a := Finset.mem_singleton.mp k.2
      exact hi.trans hk.symm
    refine ⟨S, ?_, Subsingleton.convexIndependent _⟩
    have hratio : (N:ℝ)/D ≤ 1 := (div_le_one hd).mpr (le_of_not_ge hbig)
    have hr0 : 0 ≤ (N:ℝ)/D := by positivity
    have hp := Real.rpow_le_one hr0 hratio (show 0 ≤ (2:ℝ)/3 by norm_num)
    simp only [S,Finset.card_singleton,Nat.cast_one]
    change (N/D)^((2:ℝ)/3)/(5*262144) ≤ 1
    linarith

#print axioms normalized
end FX014.Valtr
