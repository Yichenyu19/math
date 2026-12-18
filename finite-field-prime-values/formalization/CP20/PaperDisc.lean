import CP20.SparseSeries
import CP20.OrientationSign

/-!
# Section 6: the disc orientation lemma

All actual roots of the restricted series are counted, not given as a
hypothesis. The series is over the original field in characteristic two.
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm Filter Topology
namespace CP20.Disc
open CP20.Roots
variable {K : Type} [NormedField K] [CharP K 2] [IsUltrametricDist K]
variable {a : ℕ → K} {c : K} {d e n : ℕ} {η : ℝ} {S : Finset K}

structure Orientation (S : Finset K) (η : ℝ) : Prop where
  exists_order : ∃ l : List K, l.Nodup ∧ l.toFinset = S ∧ Preferred l
  defect : ∀ l : List K, l.Nodup → l.toFinset = S → ‖(orient l)^2 + orient l‖ ≤ η
  translation_coeff : ∀ l : List K, l.Nodup → l.toFinset = S → ‖theta l‖ ≤ η
  translation : ∀ l : List K, l.Nodup → l.toFinset = S → ∀ b : K, ‖b‖ ≤ 1 →
    orient (l.map (fun z => z+b)) = orient l + b*theta l ∧
      (Preferred (l.map (fun z => z+b)) ↔ Preferred l)
  scaling : ∀ l : List K, ∀ u : K, ‖u‖ = 1 →
    orient (l.map (fun z => u*z)) = orient l
  parity : ∀ l : List ↥S, l.Nodup → (∀ i, i ∈ l) → ∀ π : Perm ↥S,
    (Preferred (l.map (Subtype.val ∘ π)) ↔ Preferred (l.map Subtype.val)) ↔ sign π = 1

theorem exists_preferred (h : RootsData S a c d η) :
    ∃ l : List K, l.Nodup ∧ l.toFinset = S ∧ Preferred l := by
  have hl := S.nodup_toList
  have he := S.toList_toFinset
  have hh : 2 ≤ S.toList.length := by
    have hd := h.degree
    rw [Finset.length_toList,h.card]
    omega
  generalize S.toList = l at hl he hh
  by_cases hp : Preferred l
  · exact ⟨l,hl,he,hp⟩
  match l with
  | [] | [_] => simp at hh
  | x :: y :: u =>
    refine ⟨y::x::u,(List.Perm.swap x y u).symm.nodup hl,?_,(preferred_exchange h hl he).mpr hp⟩
    rw [← he]
    ext z
    rw [List.mem_toFinset,List.mem_toFinset]
    exact (List.Perm.swap x y u).mem_iff

theorem orientation_of_data (h : RootsData S a c d η) : Orientation S η where
  exists_order := exists_preferred h
  defect := fun _ hl he => (disc_estimate h hl he).1
  translation_coeff := fun _ hl he => (disc_estimate h hl he).2
  translation := fun _ hl he _ hb => ⟨orientation_translate _ _,
    preferred_shift ((disc_estimate h hl he).2.trans_lt h.small) hb⟩
  scaling := fun l _ hu => orientation_scale l (norm_ne_zero_iff.mp (hu ▸ one_ne_zero))
  parity := by
    intro l hl ha π
    have hd : (l.map Subtype.val).Nodup := hl.map Subtype.val_injective
    have he : (l.map Subtype.val).toFinset = S := by
      ext z
      rw [List.mem_toFinset,List.mem_map]
      constructor
      · rintro ⟨w,_,rfl⟩
        exact w.property
      intro hz
      exact ⟨⟨z,hz⟩,ha _,rfl⟩
    exact preferred_sign Subtype.val_injective hl ha π ((disc_estimate h hd he).1.trans_lt h.small)

theorem paper_disk_orientation [CompleteSpace K] [IsAlgClosed K]
    (he : 4 ≤ e) (hp : e = 2^n) (hd : 0 < d) (hD : 8 ∣ e*d)
    (hu : ‖a d‖ = 1) (hi : ∀ k, ‖a k‖ ≤ 1) (ht : ∀ k, d < k → ‖a k‖ ≤ η)
    (h0 : 0 ≤ η) (hη : η < 1) (hc : 0 < ‖c‖) (hc' : ‖c‖ ≤ 1)
    (ha : Tendsto a atTop (𝓝 0)) :
    ∃ S : Finset K, S.card = e*d ∧
      (∀ z, z ∈ S ↔ ‖z‖ ≤ 1 ∧ HasSum (fun k => a k * z^(e*k)) (c*z)) ∧
      Orientation S η := by
  have hn : 2 ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (show 2^2 ≤ 2^n by omega)
  have hdv : 4 ∣ e := hp.symm ▸ Nat.pow_dvd_pow 2 hn
  obtain ⟨r,rfl⟩ := hdv
  have hr : 0 < r := by omega
  rw [mul_assoc] at hD
  have hh : 2 ∣ r*d := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp hD
  have hs := sparse_restricted hr hd hh hu hi ht h0 hη (norm_pos_iff.mp hc) hc' ha
  obtain ⟨S,h,he'⟩ := restricted_roots hs
  exact ⟨S,h.card.trans (mul_assoc _ _ _).symm,
    fun z => (he' z).trans (sparse_root hr z),orientation_of_data h⟩

/- If d=0 were permitted, the printed root count would fail for 1−z.
All uses in the paper have positive degree. -/
theorem zero_boundary (K : Type) [NormedField K] :
    ∃ a : ℕ → K, Tendsto a atTop (𝓝 0) ∧ ‖a 0‖ = 1 ∧ (∀ k > 0, a k = 0) ∧
      ¬∃ S : Finset K, S.card = 4*0 ∧
        ∀ z, z ∈ S ↔ ‖z‖ ≤ 1 ∧ HasSum (fun k => a k * z^(4*k)) ((1:K)*z) := by
  let a := fun k : ℕ => if k = 0 then (1:K) else 0
  have ha : HasSum a 1 := hasSum_ite_eq 0 1
  refine ⟨a,ha.summable.tendsto_atTop_zero,by simp [a],fun k hk => ite_eq_right hk.ne',?_⟩
  rintro ⟨S,hs,he⟩
  have ho := (he 1).mpr ⟨(norm_one : ‖(1:K)‖ = 1).le,by simpa using ha⟩
  have : S = ∅ := Finset.card_eq_zero.mp hs
  exact Finset.notMem_empty _ (this ▸ ho)

end CP20.Disc
