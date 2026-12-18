import CP20.ChartTrace

/-!
# Sign and translation estimates on the actual separated roots
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild CP20.Roots
open CP20.Disc (theta)
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {D : ℕ → PowerSeries K} {m : ℕ} {g τ : K} {Y : PowerSeries K}

def separatedRoots (g τ : K) (D : ℕ → PowerSeries K) (m : ℕ) (Y : PowerSeries K) : Multiset K :=
  ↑(wildList (separatedSeries g τ D m Y) g m)

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K 2] in
theorem sepRadius_eq (g τ : K) : sepRadius g τ = ‖g‖*max ‖g‖ ‖τ‖ := by
  rw [sepRadius,sq,mul_max_of_nonneg _ _ (norm_nonneg g)]

theorem separated_sheet (hD : ∀ k ≤ m, Cap (D k) 1) (ht : ‖coeff 0 (D m)‖ = 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hm : 0 < m) (he : 4 ∣ m)
    (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ < 1) :
    let R := separatedRoots g τ D m Y
    let F := headPoly D 0 m
    let r := max ‖g‖ ‖τ‖
    R.card = 2*m ∧ R.Nodup ∧
    (∀ x, x ∈ R ↔ ‖x‖ ≤ 1 ∧
      (∑ k ∈ range (m+1), value (D k) ((g*chartInverse τ x)^2)*(x^2)^k) =
        value Y (g*chartInverse τ x)) ∧
    ∀ l : List K, ↑l = R →
      Near (r^2) (orient l^2+orient l) (singleMain F (headPoly D 1 m)
        m g (coeff 1 Y)⁻¹ (coeff 0 Y/(coeff 1 Y)^2) (coeff 2 Y/(coeff 1 Y)^2) +
          g⁻¹*(chartTrace F (coeff 0 Y) τ/coeff 1 Y)) ∧
      Near r (theta l) (g⁻¹*((coeff 1 Y)⁻¹*S (rev m F) m)) := by
  obtain ⟨M,hj⟩ := separated_jet hg' hτ hD hy hc
  have hp := single_peak hD ht hm hy hc
  have hu := inv_ne_zero (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero))
  rw [sepRadius_eq] at hj
  obtain ⟨hr,hn,hx,hz⟩ := hj.sign_at ((fades_poly _).add (chartCorrection_fades _ hτ))
    hp he hg (le_max_left _ _) (max_lt hg' hτ)
  refine ⟨hr,hn,?_,?_⟩
  · intro x
    rw [separatedRoots,wildList,hx]
    exact and_congr_right (fun hx' => separated_equation hg' hτ hD hy hc hx')
  intro l hl
  obtain ⟨h1,h2⟩ := hz l hl
  have hf := head_peak hD ht hm
  rw [hp.response_add (fades_poly _) (chartCorrection_fades _ hτ),← add_assoc,mul_add,
    single_both hp hu hf (hy 0) (by omega) (head_degree _ _ _) (norm_pos_iff.mp hg),
    response_scale,single_chart_response hp hu hτ] at h1
  rw [single_S hp hu hf.degree (by omega)] at h2
  simp only [div_eq_mul_inv,← inv_pow]
  refine ⟨?_,h2⟩
  convert h1 using 2
  have hn' := norm_pos_iff.mp hg
  field_simp

end CP20.Tate
