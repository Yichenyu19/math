import CP20.PointConstant

/-!
# The rational point estimate of §3, multiple roots and duality

We count K-rational inputs in the full progression, even if the
witness of the square-divisor condition is defined only over an
extension field. This is not a claim on scheme dimension, closedness
or cohomology. We use no Bezout degree theorem or trace formula.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Separation
open Classes Fixed
variable {K L ι : Type} [Field K] [Fintype K] [Field L] [Fintype ι]
variable {p : ℕ} [Fact p.Prime] [CharP K p] {D H n s : ℕ} {F S Y : K[X]}

theorem smooth_bound (p : ℕ) [Fact p.Prime] [CharP K p]
    {Q : K[X][X]} (hq : Q.IsPrimitive) (hs : S.Monic)
    (hd : Q.natDegree ≤ s) (hn : 0 < n) (hD : D ≤ n) (hw : n ≤ 2*D) (hh : 4*H ≤ D)
    (Z : Finset K[X]) (hz : ∀ Y ∈ Z, Y ∈ progression F S D)
    (hQ : ∀ Y ∈ Z, Q.eval Y ≠ 0) (hN : ∀ Y ∈ Z, (Q.eval Y).natDegree ≤ (s+1)*n)
    (h : ∀ Y ∈ Z, SmoothSquare Q S H Y) :
    Z.card ≤ pointConstant s ^ n * Fintype.card K ^ (D-H) := by
  have hc : 2*((s+1)*n) ≤ 4*(s+1)*D := by
    calc
      _ ≤ 2*((s+1)*(2*D)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw)
      _ = _ := by ring
  have hl := large_bound p (by omega : 0 < D) hc (Z.filter (LargeRepeated Q S D))
    (fun Y hy => hz Y (Finset.mem_filter.mp hy).1)
    (fun Y hy => hQ Y (Finset.mem_filter.mp hy).1)
    (fun Y hy => hN Y (Finset.mem_filter.mp hy).1)
    (fun _ hy => (Finset.mem_filter.mp hy).2)
  have hm := medium_bound hq hs hh (Z.filter (fun Y => ¬LargeRepeated Q S D Y))
    (fun Y hy => hz Y (Finset.mem_filter.mp hy).1)
    (fun Y hy => h Y (Finset.mem_filter.mp hy).1)
    (fun _ hy => (Finset.mem_filter.mp hy).2)
  rw [← mul_assoc] at hm
  refine le_trans ?_ (Nat.mul_le_mul_right _ (point_exponential hn hD le_rfl hd))
  rw [add_mul,← Finset.card_filter_add_card_filter_not (LargeRepeated Q S D)]
  exact Nat.add_le_add (hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    Fintype.card_pos (by omega)))) hm

variable {Q : ι → K[X][X]} {r : ∀ i, Core p (Q i)}

/-- Explicit size and good-class hypotheses, all on the original
data. No hypotheses on factors of the varying specializations. -/
structure Window (Q : ι → K[X][X]) (r : ∀ i, Core p (Q i)) (F S : K[X]) (D : ℕ) : Prop where
  irreducible : ∀ i, Irreducible (Q i)
  positive : ∀ i, 0 < (Q i).natDegree
  good : Good r S
  admissible : IsCoprime S ((∏ i, Q i).eval F)
  npos : 0 < F.natDegree
  fits : S.natDegree + D ≤ F.natDegree
  wide : F.natDegree ≤ 2*D
  heights : ∀ i, ∀ j < (Q i).natDegree, ((Q i).coeff j).natDegree < F.natDegree
  leads : (∑ i, (Q i).leadingCoeff.natDegree) ≤ F.natDegree

def outerSize (Q : ι → K[X][X]) := ∑ i, (Q i).natDegree

omit [Fact p.Prime] [CharP K p] in
theorem Window.local_admissible (h : Window Q r F S D) (hy : Y ∈ progression F S D) :
    IsCoprime S ((∏ i, Q i).eval Y) :=
  (eval_coprime_iff _ ((mem_progression h.good.1.ne_zero).mp hy).1).mpr h.admissible

omit [Fact p.Prime] [CharP K p] in
theorem Window.degrees (h : Window Q r F S D) (hy : Y ∈ progression F S D) (i : ι) :
    ((Q i).eval Y).natDegree =
      (Q i).natDegree * F.natDegree + (Q i).leadingCoeff.natDegree := by
  have hf : F ≠ 0 := fun he => h.npos.ne' (by rw [he,natDegree_zero])
  have hh := (degree_and_lead hf h.good.1.ne_zero h.fits hy).1
  exact (degree_eval (h.positive i) (by rw [hh];exact h.npos)
    (by rw [hh];exact h.heights i)).1.trans (by rw [hh])

omit [Fact p.Prime] [CharP K p] in
theorem Window.degree_min (h : Window Q r F S D) (hy : Y ∈ progression F S D) (i : ι) :
    F.natDegree ≤ ((Q i).eval Y).natDegree := by
  rw [h.degrees hy i]
  exact (Nat.le_mul_of_pos_left _ (h.positive i)).trans (Nat.le_add_right _ _)

omit [Fact p.Prime] [CharP K p] in
theorem Window.eval_ne (h : Window Q r F S D) (hy : Y ∈ progression F S D) (i : ι) :
    (Q i).eval Y ≠ 0 := by
  have he := h.npos.trans_le (h.degree_min hy i)
  intro e
  rw [e,natDegree_zero] at he
  exact Nat.lt_irrefl _ he

omit [Fact p.Prime] [CharP K p] in
theorem Window.product_ne (h : Window Q r F S D) (hy : Y ∈ progression F S D) :
    (∏ i, Q i).eval Y ≠ 0 := by
  rw [eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => h.eval_ne hy i

omit [Fact p.Prime] [CharP K p] in
theorem Window.product_max (h : Window Q r F S D) (hy : Y ∈ progression F S D) :
    ((∏ i, Q i).eval Y).natDegree ≤ (outerSize Q+1)*F.natDegree := by
  rw [eval_prod,natDegree_prod _ _ (fun i _ => h.eval_ne hy i)]
  simp_rw [h.degrees hy]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Nat.add_mul,one_mul]
  exact Nat.add_le_add_left h.leads _

theorem Window.square_bound (h : Window Q r F S D) (hh : 4*H ≤ D)
    (Z : Finset K[X]) (hz : ∀ Y ∈ Z, Y ∈ progression F S D)
    (hw : ∀ Y ∈ Z, HasSquare ((∏ i, Q i).eval Y) H) :
    Z.card ≤ pointConstant (outerSize Q) ^ F.natDegree * Fintype.card K ^ (D-H) := by
  refine smooth_bound p (product_primitive
    (fun i => (h.irreducible i).isPrimitive (h.positive i).ne') Finset.univ)
    h.good.1 (natDegree_prod_le _ Q) h.npos (by have := h.fits;omega)
    h.wide hh Z hz (fun Y hy => h.product_ne (hz Y hy)) (fun Y hy =>
      h.product_max (hz Y hy)) ?_
  exact fun Y hy => h.good.smooth_square h.positive (h.local_admissible (hz Y hy)) (hw Y hy)

theorem Window.geometric_bound (h : Window Q r F S D) (f : K →+* L) (hh : 4*H ≤ D) :
    ((progression F S D).filter (fun Y => HasSquare (((∏ i, Q i).eval Y).map f) H)).card ≤
      pointConstant (outerSize Q) ^ F.natDegree * Fintype.card K ^ (D-H) := by
  refine h.square_bound hh _ (fun _ hy => (Finset.mem_filter.mp hy).1) ?_
  intro Y hy
  obtain ⟨hy',hw⟩ := Finset.mem_filter.mp hy
  exact descend_square f (h.product_ne hy') hw

theorem Window.large_lemma_points (h : Window Q r F S D) (f : K →+* L) :
    ((progression F S D).filter (fun Y => HasSquare (((∏ i, Q i).eval Y).map f) (D/5))).card ≤
      pointConstant (outerSize Q) ^ F.natDegree * Fintype.card K ^ (D-D/5) :=
  h.geometric_bound f (by omega)

end CP20.Separation
