import CP20.TubeCentres

/-!
# The common-reduction tube: orientation directly for the unprepared equation

Input series are the Taylor coefficients at the first centre. `b` represents Δ/g.
Scaling weights ε^(m−k) are absorbed into D k. No tail model or moment
vanishing hypothesis is used.
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
open CP20.Disc (theta)
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [CharP K 2] [IsAlgClosed K]
variable {D : ℕ → PowerSeries K} {Y : ι → PowerSeries K} {H : Finset ι}
variable {g b v : K} {m : ℕ}

theorem paper_tube (hD : ∀ k ≤ m, Cap (D k) 1) (ht : ‖coeff 0 (D m)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hw : Vseries Y H = 0) (hm : 0 < m) (he : 2 ∣ m)
    (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hv : 0 < ‖v‖) (hv' : ‖v‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ∃ R : ι → Multiset K,
      (∀ i ∈ H, (R i).card = 4*m ∧ (R i).Nodup ∧
        ∀ x : K, x ∈ R i ↔ ‖x‖ ≤ 1 ∧
          (∑ k ∈ range (m+1), value (D k) ((g*x)^2)*((x^2)^2+b^2*x^2)^k) =
            v*value (Y i) (g*x)) ∧
      ∀ l : ι → List K, (∀ i ∈ H, ↑(l i) = R i) →
        (let Z := ∑ i ∈ H, orient (l i)
         ‖Z^2+Z‖ ≤ ‖g‖^2 ∧ ‖∑ i ∈ H, theta (l i)‖ ≤ ‖g‖ ∧
         (‖Z+1‖ < 1 ↔ ¬‖Z‖ < 1) ∧
         ∀ a u : K, ‖a‖ ≤ 1 → u ≠ 0 →
           (‖∑ i ∈ H, orient ((l i).map (fun z => u*(z+a)))‖ < 1 ↔ ‖Z‖ < 1)) := by
  let G := commonSeries (g^2) D (twoCentre b) m
  let U := fun i => sheetUnit (g^2) (Y i)
  let E := fun i => sheetDirection (g^2) (Y i)
  have hq := contraction_square hg'
  have hB := centre_bounded hb
  obtain ⟨hf,hG⟩ := common_data hq hD hB (centre_degree _) (centre_monic _) hm ht
  have h4 : 4 ∣ 2*m := by omega
  have ha (i) (hi : i ∈ H) : Nonempty (TubeApprox (G*U i) (E i) (2*m) (‖g‖^2)) := by
    rw [← norm_pow]
    exact (hy i hi).sheet_model (hc i hi) hq (common_jet hq hD hB) hf
      (common_first_degree _ _ (centre_degree _) m) (dvd_mul_right _ _)
  have hu (i) (hi : i ∈ H) : Fades (U i) := ((hy i hi).inverse_odd (hc i hi)).rescale_fades hq
  obtain ⟨h1,h2⟩ := sheet_sums hc hw (g^2)
  obtain ⟨R,hR,hZ⟩ := tube_orientation hG ha hu (fun _ _ => rfl) h1 h2 hf.positive h4 hg hg' hv hv'
  refine ⟨R,?_,hZ⟩
  intro i hi
  obtain ⟨hr,hn,hx⟩ := hR i hi
  refine ⟨hr.trans (by omega),hn,?_⟩
  intro x
  rw [hx]
  refine and_congr_right ?_
  intro hx'
  rw [(hy i hi).sheet_equation (hc i hi) hg' hx' hG.vanish v,
    common_value hq hD (disc_square hx') b,mul_pow g x]

end CP20.Tate
