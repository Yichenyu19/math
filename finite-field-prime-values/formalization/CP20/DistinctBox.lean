import CP20.DistinctSmall

/-!
# Joint splitting with shared coefficients at two distinct residue points
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild
variable {K ι κ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {m n : ℕ} {g τ r s : K} {a b : PowerSeries K}
variable {Y : ι → PowerSeries K} {Z : κ → PowerSeries K} {H : Finset ι} {L : Finset κ}

theorem paper_distinct_box (ha : Cap a 1) (ha' : ‖coeff 0 a‖ = 1) (hr : ‖r‖ ≤ 1)
    (hb : Cap b 1) (hb' : ‖coeff 0 b‖ = 1) (hs : ‖s‖ ≤ 1) (hd : ‖r-s‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hz : ∀ i ∈ L, Cap (Z i) 1) (hk : ∀ i ∈ L, ‖coeff 1 (Z i)‖ = 1)
    (hm : 44 ≤ m) (he : 4 ∣ m) (hn : 2 ≤ n)
    (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ ≤ ‖g‖)
    (hv : Vseries Y H ≠ 0 → ‖V (J Y 0) (J Y 1) H‖ = 1)
    (hv' : Vseries Z L ≠ 0 → ‖V (J Z 0) (J Z 1) L‖ = 1) :
    HasAS (boxCode a r Y H m n g τ + boxCode b s Z L m n g τ) ↔
      Vseries Y H = 0 ∧ Vseries Z L = 0 := by
  have ht := hτ.trans_lt hg'
  constructor
  · intro h
    exact ⟨distinct_necessary ha ha' hr hb hb' hs hd hy hc hz hk hm he hn hg hg' ht hv h,
      distinct_necessary hb hb' hs ha ha' hr (by rw [norm_sub_rev,hd])
        hz hk hy hc hm he hn hg hg' ht hv' h.swap⟩
  rintro ⟨h1,h2⟩
  exact (distinct_suffices ha ha' hr hy hc (by omega) he hg hg' hτ h1).add
    (distinct_suffices hb hb' hs hz hk (by omega) he hg hg' hτ h2)

end CP20.Tate
