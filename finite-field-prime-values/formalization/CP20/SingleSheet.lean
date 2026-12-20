import CP20.SingleJet

/-!
# Sign and translation approximations for each actual singleton sheet
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild CP20.Roots
open CP20.Disc (theta)
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {D : ℕ → PowerSeries K} {m : ℕ} {g : K} {Y : PowerSeries K}

def singleRoots (g : K) (D : ℕ → PowerSeries K) (m : ℕ) (Y : PowerSeries K) : Multiset K :=
  ↑(wildList (singleSeries (g^2) D m Y) g m)

theorem single_S {F : K[X]} {y u : K} (h : PeakLevel (singleBase F y u) m)
    (hu : u ≠ 0) (hf : F.natDegree = m) (he : 2 ∣ m) :
    discS (singleBase F y u:PowerSeries K) m = u*S (rev m F) m := by
  rw [← response_one,← Polynomial.coe_one,h.disc_response,single_roots hu]
  simp only [Polynomial.eval_one,one_mul,single_derivative,Multiset.sum_map_mul_left]
  rw [← slope_trace hf h.positive he y]
  rfl

theorem single_sheet (hD : ∀ k ≤ m, Cap (D k) 1) (ht : ‖coeff 0 (D m)‖ = 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hm : 0 < m) (he : 4 ∣ m)
    (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) :
    let R := singleRoots g D m Y
    R.card = 2*m ∧ R.Nodup ∧
    (∀ x, x ∈ R ↔ ‖x‖ ≤ 1 ∧
      (∑ k ∈ range (m+1), value (D k) ((g*x)^2)*(x^2)^k) = value Y (g*x)) ∧
    ∀ l : List K, ↑l = R →
      Near (‖g‖^2) (orient l^2+orient l) (singleMain (headPoly D 0 m) (headPoly D 1 m)
        m g (coeff 1 Y)⁻¹ (coeff 0 Y/(coeff 1 Y)^2) (coeff 2 Y/(coeff 1 Y)^2)) ∧
      Near ‖g‖ (theta l) (g⁻¹*((coeff 1 Y)⁻¹*S (rev m (headPoly D 0 m)) m)) := by
  have hq := contraction_square hg'
  obtain ⟨M,hj⟩ := single_jet hq hD hy hc
  have hp := single_peak hD ht hm hy hc
  have hu := inv_ne_zero (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero))
  obtain ⟨hr,hn,hx,hz⟩ := hj.sign hp he hg hg'
  refine ⟨hr,hn,?_,?_⟩
  · intro x
    rw [singleRoots,wildList,hx]
    refine and_congr_right ?_
    intro hx'
    have hf := (common_jet hq hD bounded_X).fades
    have hh := hy.sheet_equation hc hg' hx' hf 1
    rw [one_mul,one_mul (value Y _),common_single_value hq hD (disc_square hx'),← mul_pow] at hh
    exact hh
  intro l hl
  obtain ⟨h1,h2⟩ := hz l hl
  have hf := head_peak hD ht hm
  rw [single_both hp hu hf (hy 0) (by omega) (head_degree _ _ _) (norm_pos_iff.mp hg)] at h1
  rw [single_S hp hu hf.degree (by omega)] at h2
  rw [div_eq_mul_inv,div_eq_mul_inv,← inv_pow]
  exact ⟨h1,h2⟩

end CP20.Tate
