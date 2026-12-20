import IntrinsicSpread

noncomputable section
open Finset FX014.Normalize
namespace FX014.Valtr

theorem spread_pos {ι : Type*} [Fintype ι] (p : ι → Plane)
    (hn : 1 < Fintype.card ι) (hp : Function.Injective p) : 0 < spread p hn := by
  let s := distances p
  have hs : s.Nonempty := distances_nonempty p hn
  have hm : 0 < s.min' hs := by
    obtain ⟨i,k,hne,h⟩ := (mem_distances p _).mp (s.min'_mem hs)
    rw [← h]
    exact euclidean_pos_of_ne _ _ (fun e => hne (hp e))
  exact div_pos (hm.trans_le (s.min'_le_max' hs)) hm

/-- The exponent form needed alongside Valtr's published upper examples.
No interval assumption on γ is necessary for this one-sided implication.
The historical matching examples are for fixed 1/2 < γ < 1. -/
theorem fixed_spread_exponent {ι : Type*} [Fintype ι] (p : ι → Plane)
    (hn : 1 < Fintype.card ι) (hp : Function.Injective p) (α γ : ℝ) (hα : 0 < α)
    (hbound : spread p hn ≤ α * (Fintype.card ι : ℝ)^γ) :
    ∃ S : Finset ι,
      (Fintype.card ι : ℝ)^(2*(1-γ)/3) / (1310720 * α^((2:ℝ)/3)) ≤ (S.card:ℝ) ∧
      ConvexIndependent ℝ (fun i : S => p i) := by
  let n : ℝ := Fintype.card ι
  have hn' : 0 < n := Nat.cast_pos.mpr (show 0 < Fintype.card ι by omega)
  have heq : n/(α*n^γ) = n^(1-γ)/α := by
    rw [Real.rpow_sub hn', Real.rpow_one]
    ring
  have heq2 : (n/(α*n^γ))^((2:ℝ)/3) = n^(2*(1-γ)/3) / α^((2:ℝ)/3) := by
    rw [heq,Real.div_rpow (Real.rpow_nonneg hn'.le _) hα.le, ← Real.rpow_mul hn'.le]
    congr 2
    ring
  obtain ⟨S,hS,hc⟩ := intrinsic p hn hp
  refine ⟨S,?_ ,hc⟩
  have hd := div_le_div_of_nonneg_left hn'.le (spread_pos p hn hp) hbound
  have hh := Real.rpow_le_rpow (show 0 ≤ n/(α*n^γ) by positivity) hd
    (show 0 ≤ (2:ℝ)/3 by norm_num)
  rw [heq2] at hh
  change n^(2*(1-γ)/3) / (1310720 * α^((2:ℝ)/3)) ≤ _
  calc
    _ = (n^(2*(1-γ)/3) / α^((2:ℝ)/3)) / 1310720 := by ring
    _ ≤ (n/spread p hn)^((2:ℝ)/3)/1310720 := div_le_div_of_nonneg_right hh (by norm_num)
    _ ≤ _ := hS

#print axioms fixed_spread_exponent
end FX014.Valtr
