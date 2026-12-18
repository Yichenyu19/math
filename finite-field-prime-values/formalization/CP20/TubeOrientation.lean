import CP20.SheetEstimates

/-!
# Preferred orientation on the whole tube, from the coefficient models
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
namespace CP20.Tate
open CP20.Roots
open CP20.Disc (theta)
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {H : Finset ι} {g v : K} {l : ι → List K} {d : ℕ} {η : ℝ}

omit [IsUltrametricDist K] in
theorem scaled_P {x : K} (hv : 0 < ‖v‖) (hg : 0 < ‖g‖)
    (hx : ‖x‖ ≤ (‖g‖^2)^2*‖v‖^2) : ‖((v*g)⁻¹)^2*x‖ ≤ ‖g‖^2 := by
  rw [norm_mul,norm_pow,norm_inv,norm_mul,inv_pow,inv_mul_le_iff₀ (pow_pos (mul_pos hv hg) 2)]
  exact hx.trans_eq (by ring)

omit [IsUltrametricDist K] in
theorem scaled_S {x : K} (hv : 0 < ‖v‖) (hg : 0 < ‖g‖)
    (hx : ‖x‖ ≤ ‖g‖^2*‖v‖) : ‖(v*g)⁻¹*x‖ ≤ ‖g‖ := by
  rw [norm_mul,norm_inv,norm_mul,inv_mul_le_iff₀ (mul_pos hv hg)]
  exact hx.trans_eq (by ring)

theorem Near.bound {x y : K} {b r : ℝ} (h : Near b x y) (hb : b ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x‖ ≤ r := by
  rw [← sub_add_cancel x y]
  exact (norm_add_le_max _ _).trans (max_le (le_trans h hb) hy)

variable [CharP K 2]

theorem tube_translate (h : ‖∑ i ∈ H, theta (l i)‖ < 1) {b u : K}
    (hb : ‖b‖ ≤ 1) (hu : u ≠ 0) :
    ‖∑ i ∈ H, orient ((l i).map (fun z => u*(z+b)))‖ < 1 ↔
      ‖∑ i ∈ H, orient (l i)‖ < 1 := by
  have he (i) : orient ((l i).map fun z => u*(z+b)) = orient (l i) + b*theta (l i) := by
    rw [← Disc.orientation_translate,← Disc.orientation_scale ((l i).map (fun z => z+b)) hu,List.map_map]
    rfl
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum]
  apply Disc.small_add_iff
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt h

variable [CompleteSpace K] [IsAlgClosed K]
variable {G : PowerSeries K} {U A E : ι → PowerSeries K}

theorem tube_orientation (hG : Shape G d η)
    (hm : ∀ i ∈ H, Nonempty (TubeApprox (A i) (E i) d (‖g‖^2)))
    (hu : ∀ i ∈ H, Fades (U i)) (h : ∀ i ∈ H, A i = G*U i)
    (hD : ∑ i ∈ H, U i = 0) (hV : ∑ i ∈ H, E i * U i = 0)
    (hd : 0 < d) (he : 4 ∣ d) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1)
    (hv : 0 < ‖v‖) (hv' : ‖v‖ ≤ 1) :
    ∃ R : ι → Multiset K,
      (∀ i ∈ H, (R i).card = 2*d ∧ (R i).Nodup ∧
        ∀ x : K, x ∈ R i ↔ ‖x‖ ≤ 1 ∧
          HasSum (fun n => coeff n (A i+C v*E i)*x^(2*n)) (v*g*x)) ∧
      ∀ l : ι → List K, (∀ i ∈ H, ↑(l i) = R i) →
        (let Z := ∑ i ∈ H, orient (l i)
         ‖Z^2+Z‖ ≤ ‖g‖^2 ∧ ‖∑ i ∈ H, theta (l i)‖ ≤ ‖g‖ ∧
         (‖Z+1‖ < 1 ↔ ¬‖Z‖ < 1) ∧
         ∀ b u : K, ‖b‖ ≤ 1 → u ≠ 0 →
           (‖∑ i ∈ H, orient ((l i).map (fun z => u*(z+b)))‖ < 1 ↔ ‖Z‖ < 1)) := by
  let L := fun i => A i+C v*E i
  have ha (i) (hi : i ∈ H) : Shape (L i) d (‖g‖^2) := (Classical.choice (hm i hi)).shape hv'
  have hc : 0 < ‖v*g‖ := by rw [norm_mul];exact mul_pos hv hg
  have hc' : ‖v*g‖ ≤ 1 := by
    rw [norm_mul];exact (mul_le_of_le_one_left hg.le hv').trans hg'.le
  have hg₂ : ‖g‖^2 ≤ ‖g‖ := by rw [sq];exact mul_le_of_le_one_left hg.le hg'.le
  refine ⟨fun i => ↑(discRoots (wild (L i) (v*g)) (2*d)),?_,?_⟩
  · intro i hi
    have hh := (ha i hi).disc_sign hd he hc hc'
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  intro l hl
  obtain ⟨hP,hS⟩ := tube_estimates hG hm hu h hD hV (sq_nonneg _) hv'
  obtain ⟨h1,h2⟩ := sheet_total ha hd he hc hc' (sq_nonneg _) hl
  have h3 := h1.bound le_rfl (scaled_P hv hg hP)
  have h4 := h2.bound hg₂ (scaled_S hv hg hS)
  exact ⟨h3,h4,Disc.preferred_split (h3.trans_lt (hg₂.trans_lt hg')),
    fun _ _ hb hu' => tube_translate (h4.trans_lt hg') hb hu'⟩

end CP20.Tate
