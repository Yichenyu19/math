import CP20.TubeSharp

/-!
# Multiplication and finite sums of restricted series at disc points
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
variable {K ι : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {A B : PowerSeries K} {x : K}

theorem Fades.mul_value (ha : Fades A) (hb : Fades B) (hx : ‖x‖ ≤ 1) :
    value (A*B) x = value A x * value B x := by
  by_contra hn
  obtain ⟨r,hr,hb'⟩ := hb.bounded
  have hr' := zero_lt_one.trans_le hr
  let b := ‖value (A*B) x - value A x * value B x‖
  have hp : 0 < b := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨N,hN⟩ := ha.truncated 0 (b/2/r) (div_pos (half_pos hp) hr')
  let P := trunc (0+N+1) A
  have ht : Cap ((P:PowerSeries K)-A) (b/2/r) := hN N le_rfl
  have h1 := ht.mul hb'
  rw [sub_mul] at h1
  have h2 := ((fades_poly P).mul hb).near (ha.mul hb) h1 hx
  have h3 := ((fades_poly P).near ha ht hx).mul_right (hb.value_bound hb' hx)
  rw [hb.poly_mul hx] at h2
  rw [value_poly _ hx] at h3
  have hh := h2.symm.trans h3
  rw [div_mul_cancel₀ _ hr'.ne'] at hh
  exact (half_lt_self hp).not_ge hh

theorem Fades.sum_value {H : Finset ι} {u : ι → PowerSeries K}
    (h : ∀ i ∈ H, Fades (u i)) (hx : ‖x‖ ≤ 1) :
    value (∑ i ∈ H, u i) x = ∑ i ∈ H, value (u i) x := by
  have hs : HasSum (fun n => coeff n (∑ i ∈ H, u i)*x^n) (∑ i ∈ H, value (u i) x) := by
    simp only [map_sum,Finset.sum_mul]
    exact hasSum_sum (fun i hi => (h i hi).sum hx)
  exact hs.tsum_eq

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem zero_value (x : K) : value (0:PowerSeries K) x = 0 := by simp [value]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem list_finite_exchange (u : ι → K → K) (H : Finset ι) (l : List K) :
    ∑ i ∈ H, (l.map (u i)).sum = (l.map fun x => ∑ i ∈ H, u i x).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

end CP20.Tate
