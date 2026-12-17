import GreavesV2GuardSupply

open Filter Finset
open scoped Topology
noncomputable section
namespace GreavesV2

structure GuardSchedule (D N : ℕ) (Y : ℝ) where
  assign : (d M : ℕ) → Fin M → ℕ × ℕ
  valid : ∀ d, 0 < d → d ≤ D → ∀ M (i : Fin M),
    let u := (assign d M i).1
    let v := (assign d M i).2
    u.Prime ∧ v.Prime ∧ u ≠ v ∧ Y < (u:ℝ) ∧ (u:ℝ) ≤ 2*Y ∧
      Y < (v:ℝ) ∧ (v:ℝ) ≤ 2*Y ∧ Nat.Coprime d (u*v)
  vertex : ∀ d, 0 < d → d ≤ D → ∀ M p : ℕ,
    ((Finset.univ : Finset (Fin M)).filter
      (fun i => (assign d M i).1 = p ∨ (assign d M i).2 = p)).card ≤ M/N+1
  product : ∀ d, 0 < d → d ≤ D → ∀ M p : ℕ,
    ((Finset.univ : Finset (Fin M)).filter
      (fun i => (assign d M i).1 *(assign d M i).2 = p)).card ≤ M/N^2+1

theorem GuardBanks.coprime_pair {d N : ℕ} {Y : ℝ} (B : GuardBanks d N Y) (i j : Fin N) :
    Nat.Coprime d (B.left i * B.right j) := by
  have hL := ((B.left_good i).1.coprime_iff_not_dvd.mpr (B.left_good i).2.2.2).symm
  have hR := ((B.right_good j).1.coprime_iff_not_dvd.mpr (B.right_good j).2.2.2).symm
  exact hL.mul_right hR

theorem exists_guardSchedule_of_banks {D N : ℕ} {Y : ℝ} (hN : 0 < N)
    (hB : ∀ d : ℕ, 0 < d → d ≤ D → Nonempty (GuardBanks d N Y)) :
    Nonempty (GuardSchedule D N Y) := by
  classical
  let bank (d : ℕ) (h : 0 < d ∧ d ≤ D) := Classical.choice (hB d h.1 h.2)
  let g (d M : ℕ) (i : Fin M) : ℕ × ℕ :=
    if h : 0 < d ∧ d ≤ D then assignGuard hN (bank d h).left (bank d h).right i else (0,0)
  refine ⟨⟨g,?_,?_,?_⟩⟩
  · intro d hd hdD M i
    let B := bank d ⟨hd,hdD⟩
    let j := (guardGrid hN i).1
    let k := (guardGrid hN i).2
    have h : 0 < d ∧ d ≤ D := ⟨hd,hdD⟩
    change (g d M i).1.Prime ∧ (g d M i).2.Prime ∧ (g d M i).1 ≠ (g d M i).2 ∧
      Y < ((g d M i).1:ℝ) ∧ ((g d M i).1:ℝ) ≤ 2*Y ∧
      Y < ((g d M i).2:ℝ) ∧ ((g d M i).2:ℝ) ≤ 2*Y ∧
      Nat.Coprime d ((g d M i).1 * (g d M i).2)
    simp only [g,dite_eq_left h,assignGuard]
    exact ⟨(B.left_good j).1, (B.right_good k).1, B.disjoint j k,
      (B.left_good j).2.1,(B.left_good j).2.2.1,(B.right_good k).2.1,(B.right_good k).2.2.1,
      B.coprime_pair j k⟩
  · intro d hd hdD M p
    have h : 0 < d ∧ d ≤ D := ⟨hd,hdD⟩
    simp only [g,dite_eq_left h]
    exact assignGuard_vertex_load hN _ _ (bank d h).disjoint p
  · intro d hd hdD M p
    have h : 0 < d ∧ d ≤ D := ⟨hd,hdD⟩
    simp only [g,dite_eq_left h]
    exact assignGuard_product_load hN _ _
      (fun i => ((bank d h).left_good i).1)
      (fun i => ((bank d h).right_good i).1) (bank d h).disjoint p

/-- One uniform bank size at scale D and one choice function for every row
and every number of moves. The original dyadic window is not enlarged. -/
theorem eventually_guardSchedule :
    ∀ᶠ D : ℕ in atTop, 0 < guardBankSize (guardScale D) ∧
      guardScale D / (100*Real.log (guardScale D)) ≤ (guardBankSize (guardScale D) : ℝ) ∧
      Nonempty (GuardSchedule D (guardBankSize (guardScale D)) (guardScale D)) := by
  filter_upwards [eventually_guardBanks] with D hD
  exact ⟨hD.1,hD.2.1,exists_guardSchedule_of_banks hD.1 hD.2.2⟩

#print axioms GuardBanks.coprime_pair
#print axioms exists_guardSchedule_of_banks
#print axioms eventually_guardSchedule
end GreavesV2
