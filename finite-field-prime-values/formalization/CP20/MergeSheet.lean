import CP20.JetSign
import CP20.MergeMain

/-!
# Merged-sign expansion on one actual sheet, with no admissibility assumption
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Roots
open CP20.Disc (theta)
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {D : ℕ → PowerSeries K} {m : ℕ} {g δ : K} {Y : PowerSeries K}

def mergedRoots (g δ : K) (D : ℕ → PowerSeries K) (m : ℕ) (Y : PowerSeries K) : Multiset K :=
  ↑(discRoots (wild (mergedSeries (g^2) δ D m Y) g) (2*(2*m)))

theorem merged_sheet (hD : ∀ k ≤ m, Cap (D k) 1) (ht : ‖coeff 0 (D m)‖ = 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hm : 0 < m) (he : 2 ∣ m)
    (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1) :
    let R := mergedRoots g δ D m Y
    R.card = 4*m ∧ R.Nodup ∧
    (∀ x, x ∈ R ↔ ‖x‖ ≤ 1 ∧
      (∑ k ∈ range (m+1), value (D k) ((g*x)^2)*((x^2)^2+δ^2*x^2)^k) = value Y (g*x)) ∧
    ∀ l : List K, ↑l = R →
      Near (‖g‖^2) (orient l^2+orient l) (mergeMain (headPoly D 0 m) (headPoly D 1 m)
        m δ g (coeff 1 Y)⁻¹ (coeff 0 Y/(coeff 1 Y)^2) (coeff 2 Y/(coeff 1 Y)^2)) ∧
      ‖theta l‖ ≤ ‖g‖ := by
  have hq := contraction_square hg'
  obtain ⟨M,hj⟩ := merged_jet hq hδ hD hy hc
  have hp := merged_peak hδ hD ht hm hy hc
  have hu := inv_ne_zero (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero))
  obtain ⟨hr,hn,hx,hz⟩ := hj.sign hp (by omega) hg hg'
  refine ⟨hr.trans (by omega),hn,?_,?_⟩
  · intro x
    rw [mergedRoots,hx]
    refine and_congr_right ?_
    intro hx'
    have hf := (common_jet hq hD (centre_bounded hδ)).fades
    have hh := hy.sheet_equation hc hg' hx' hf 1
    rw [one_mul,one_mul (value Y _),common_value hq hD (disc_square hx') δ,← mul_pow] at hh
    exact hh
  intro l hl
  obtain ⟨h1,h2⟩ := hz l hl
  rw [merge_both hp hu (head_peak hD ht hm).degree hm he ((head_degree _ _ _).trans
    (Nat.le_succ _)) (norm_pos_iff.mp hg)] at h1
  rw [merge_S hp hu,mul_zero,Near,sub_zero] at h2
  rw [div_eq_mul_inv,div_eq_mul_inv,← inv_pow]
  exact ⟨h1,h2⟩

end CP20.Tate
