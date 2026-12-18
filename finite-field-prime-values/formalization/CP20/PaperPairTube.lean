import CP20.TubeWeights

/-!
# Common-reduction tube in original position coordinates, with arbitrary choice of centre
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
open CP20.Disc (theta)
variable {K ι : Type} [NontriviallyNormedField K] {g u u' w : K}

def atCentre (u g : K) (t : K) := (t-u)/g

theorem centre_left (hg : g ≠ 0) (u x : K) : atCentre u g (u+g*x) = x := by
  rw [atCentre,add_sub_cancel_left,mul_div_cancel_left₀ _ hg]

theorem centre_right (hg : g ≠ 0) (u t : K) : u+g*atCentre u g t = t := by
  rw [atCentre,mul_div_cancel₀ _ hg,add_sub_cancel]

theorem centre_change (hg : g ≠ 0) {r : K} (hr : r ≠ 0) (u a : K) (l : List K) :
    (l.map (atCentre u g)).map (fun z => g/r*(z+(u-a)/g)) = l.map (atCentre a r) := by
  rw [List.map_map]
  apply congrArg (fun f => l.map f)
  funext x
  simp only [Function.comp_apply,atCentre]
  field_simp
  ring

variable [IsUltrametricDist K] [CompleteSpace K] [CharP K 2] [IsAlgClosed K]
variable {D : ℕ → PowerSeries K} {Y : ι → PowerSeries K} {H : Finset ι} {m : ℕ}

theorem paper_pair_tube (hD : ∀ k ≤ m, Cap (D k) 1) (ht : ‖coeff 0 (D m)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hw : Vseries Y H = 0) (hm : 0 < m) (he : 2 ∣ m)
    (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hw₀ : w ≠ 0) (hw' : ‖w‖ ≤ ‖g‖^2)
    (hu : ‖u-u'‖ ≤ ‖g‖) :
    ∃ R : ι → Multiset K,
      (∀ i ∈ H, (R i).card = 4*m ∧ (R i).Nodup ∧
        ∀ t : K, t ∈ R i ↔ ‖t-u‖ ≤ ‖g‖ ∧
          (∑ k ∈ range (m+1), value (D k) ((t-u)^2)*((t-u)*(t-u')/w)^(2*k)) =
            value (Y i) (t-u)) ∧
      ∀ l : ι → List K, (∀ i ∈ H, ↑(l i) = R i) →
        (let Z := ∑ i ∈ H, orient ((l i).map (atCentre u g))
         ‖Z^2+Z‖ ≤ ‖g‖^2 ∧ ‖∑ i ∈ H, theta ((l i).map (atCentre u g))‖ ≤ ‖g‖ ∧
         (‖Z+1‖ < 1 ↔ ¬‖Z‖ < 1) ∧
         ∀ a r : K, ‖u-a‖ ≤ ‖g‖ → r ≠ 0 →
           (‖∑ i ∈ H, orient ((l i).map (atCentre a r))‖ < 1 ↔ ‖Z‖ < 1)) := by
  have hn := norm_pos_iff.mp hg
  have hε := weights_bound hg hw'
  have hv : (w^2/g^4)^m ≠ 0 := pow_ne_zero _ (div_ne_zero (pow_ne_zero _ hw₀) (pow_ne_zero _ hn))
  have hv' : ‖(w^2/g^4)^m‖ ≤ 1 := by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hε
  obtain ⟨h1,h2⟩ := weights_data hε hD ht
  have hb : ‖(u-u')/g‖ ≤ 1 := by rw [norm_div,div_le_one₀ hg];exact hu
  obtain ⟨R,hR,hZ⟩ := paper_tube h1 h2 hy hc hw hm he hg hg' (norm_pos_iff.mpr hv) hv' hb
  let f := fun x => u+g*x
  have hf : Function.Injective f := Function.LeftInverse.injective (centre_left hn u)
  refine ⟨fun i => (R i).map f,?_,?_⟩
  · intro i hi
    obtain ⟨hr,hd,hm'⟩ := hR i hi
    refine ⟨(Multiset.card_map _ _).trans hr,hd.map hf,?_⟩
    intro t
    have hi' : t ∈ (R i).map f ↔ atCentre u g t ∈ R i := by
      rw [Multiset.mem_map]
      constructor
      · rintro ⟨x,hx,rfl⟩
        rwa [show atCentre u g (f x) = x from centre_left hn _ _]
      intro ht'
      exact ⟨_,ht',centre_right hn _ _⟩
    rw [hi',hm',pair_equation hn hw₀,mul_right_inj' hv,atCentre,norm_div,div_le_one₀ hg,
      mul_div_cancel₀ _ hn,show t-u+(u-u') = t-u' by ring]
  intro l hl
  have hl' (i) (hi : i ∈ H) : (↑((l i).map (atCentre u g)) : Multiset K) = R i := by
    rw [← Multiset.map_coe,hl i hi,Multiset.map_map]
    have he' : atCentre u g ∘ f = id := funext (centre_left hn u)
    rw [he',Multiset.map_id]
  obtain ⟨hz,hθ,hp,hc'⟩ := hZ (fun i => (l i).map (atCentre u g)) hl'
  refine ⟨hz,hθ,hp,?_⟩
  intro a r ha hr
  have h := hc' ((u-a)/g) (g/r) (by rw [norm_div,div_le_one₀ hg];exact ha) (div_ne_zero hn hr)
  simp only [centre_change hn hr] at h
  exact h

end CP20.Tate
