import CP20.TraceVariation

/-!
# Disc P and its variation as genuine functions of the coefficients
-/
noncomputable section
open PowerSeries IsUltrametricDist Filter Topology
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] {A B E : PowerSeries K} {b η θ : ℝ} {d : ℕ} {x : K}

open Classical in
def discRoots (A : PowerSeries K) (d : ℕ) : List K :=
  if h : Nonempty (Σ η : ℝ, Factor A d η) then
    (Classical.choice h).2.poly.roots.toList
  else []

def discP (A : PowerSeries K) (d : ℕ) := traceList A 1 (discRoots A d)
def discS (A : PowerSeries K) (d : ℕ) := traceList A 0 (discRoots A d)
def discResponse (A E : PowerSeries K) (d : ℕ) := variationList A E (discRoots A d)

theorem Fades.add (ha : Fades A) (hb : Fades B) : Fades (A+B) := by
  unfold Fades at *
  simpa only [map_add,add_zero] using ha.add hb

theorem Fades.scale (h : Fades A) (x : K) : Fades (C x*A) := by
  unfold Fades at *
  simpa only [coeff_C_mul,mul_zero] using h.const_mul x

theorem Fades.bounded (ha : Fades A) : ∃ b : ℝ, 1 ≤ b ∧ Cap A b := by
  unfold Fades at ha
  obtain ⟨b,hb⟩ := ha.norm.bddAbove_range
  exact ⟨max 1 b,le_max_left _ _,fun n => (hb (Set.mem_range_self n)).trans (le_max_right _ _)⟩

theorem value_scale (E : PowerSeries K) (a x : K) :
    value (C a*E) x = a*value E x := by
  simp only [value,coeff_C_mul,mul_assoc,tsum_mul_left]

theorem response_scale (A E : PowerSeries K) (d : ℕ) (a : K) :
    discResponse A (C a*E) d = a * discResponse A E d := by
  simp only [discResponse,variationList,value_scale,mul_assoc,List.sum_map_mul_left]

variable [IsUltrametricDist K]

theorem Factor.disc_roots (p : Factor A d η) :
    (↑(discRoots A d) : Multiset K) = p.poly.roots := by
  have h : Nonempty (Σ η : ℝ, Factor A d η) := ⟨⟨η,p⟩⟩
  let q := (Classical.choice h).2
  have hu : Cap (A-A) 0 := by rw [sub_self];exact Cap.zero le_rfl
  have hw : q.poly = p.poly := Polynomial.coe_injective K (cap_eq (p.stable q hu).1)
  rw [discRoots,dite_eq_left h,Multiset.coe_toList,hw]

theorem Shape.perturbed (ha : Shape A d η) (hf : Fades E) (he : Cap E b) (hb : b < 1) :
    Shape (A+E) d (max η b) where
  bounded := (ha.bounded.add he).mono (max_le le_rfl hb.le)
  top := by
    have h := (he d).trans_lt hb
    rw [map_add,norm_add_eq_max_of_norm_ne_norm (ha.top.trans_ne h.ne.symm),ha.top,
      max_eq_left h.le]
  high := by
    intro i hi
    rw [map_add]
    exact (norm_add_le_max _ _).trans (max_le_max (ha.high i hi) (he i))
  vanish := ha.vanish.add hf
  small := max_lt ha.small hb
  nonneg := ha.nonneg.trans (le_max_left _ _)

variable [CompleteSpace K] [CharP K 2] [IsAlgClosed K]

theorem Shape.variation (ha : Shape A d η) (hd : 0 < d) (he : 2 ∣ d)
    (hf : Fades E) (h : Cap E b) (hb : b < 1) :
    ‖discP (A+E) d - discP A d - discResponse A E d‖ ≤ b^2 := by
  obtain ⟨p⟩ := ha.factor
  obtain ⟨q⟩ := (ha.perturbed hf h hb).factor
  have hh := p.first_variation q p.disc_roots q.disc_roots hd he (b:=b)
    (by rw [add_sub_cancel_left];exact h)
  rw [add_sub_cancel_left] at hh
  exact hh

end CP20.Tate
