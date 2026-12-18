import CP20.EndCode

/-!
# Principal term of the normalized AS class, uniform over the whole box
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {m n : ℕ} {g τ r : K} {Y : ι → PowerSeries K} {H : Finset ι}
variable {A : ℕ → PowerSeries K} {a : PowerSeries K}

theorem endCode_full (hA : ∀ k ≤ m, Cap (A k) 1) (ht : ‖coeff 0 (A m)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 4 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ < 1) :
    Near ((max ‖g‖ ‖τ‖)^2) (endCode A Y H m g τ) (separatedStatistic A Y H m g τ) :=
  ((paper_separated_sign hA ht hy hc hm he hg hg' hτ).2.2
    (fun i => wildList (separatedSeries g τ A m (Y i)) g m) (fun _ _ => rfl)).1

theorem boxCode_main (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1) (hr : ‖r‖ ≤ 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 4 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ < 1)
    (x : BoxIndex m n → integers K) :
    Near (‖g‖⁻¹) (boxCode a r Y H m n g τ x)
      (leadingPart (headPoly (coefficientBox a r x) 0 m) m g (D (J Y 1) H) (V (J Y 0) (J Y 1) H)) := by
  have h1 (k) (_ : k ≤ m) := box_bounded ha hr x k
  have h2 : ‖coeff 0 (coefficientBox a r x m)‖ = 1 := by rw [box_leading,ht]
  have h3 : (max ‖g‖ ‖τ‖)^2 ≤ ‖g‖⁻¹ :=
    (pow_le_one₀ (le_max_of_le_left hg.le) (max_le hg'.le hτ.le)).trans ((one_lt_inv₀ hg).mpr hg').le
  exact Near.trans (le_trans (endCode_full h1 h2 hy hc hm he hg hg' hτ) h3)
    (separated_principal h1 h2 hy hc hm (by omega) hg hg' hτ)

end CP20.Tate
