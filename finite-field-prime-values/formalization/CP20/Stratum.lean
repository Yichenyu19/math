import CP20.Shifts

/-!
# Exact orthogonality of the low translates, on a derivative stratum

The leading coefficient of the second translation is chosen once for
the entire stratum. Dependence on the fixed derivative is harmless;
dependence on the individual polynomial would not be.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Difference
open Roots Classes Quadratic
variable {K ι : Type} [Field K] [Fintype K] [CharP K 2] [Fintype ι]

structure Window (F S : K[X]) (D : ℕ) : Prop where
  monic : S.Monic
  large : 64 ≤ F.natDegree
  small : 100*S.natDegree ≤ F.natDegree
  wide : 99*F.natDegree ≤ 100*(S.natDegree+D)
  top : S.natDegree+D ≤ F.natDegree

def stratum (F S : K[X]) (D : ℕ) (R : K[X]) : Finset K[X] :=
  (progression F S D).filter (fun Y => Y.derivative = R)

variable {F S R : K[X]} {D : ℕ}

omit [Fintype K] [CharP K 2] in
theorem Window.nonzero (h : Window F S D) : F ≠ 0 := by
  intro he
  have := h.large
  rw [he,natDegree_zero] at this
  omega

omit [CharP K 2] in
theorem Window.fixed (h : Window F S D) {Y : K[X]} (hy : Y ∈ stratum F S D R) :
    Y.natDegree = F.natDegree ∧ Y.leadingCoeff = F.leadingCoeff ∧ Y.derivative = R := by
  obtain ⟨hY,hR⟩ := Finset.mem_filter.mp hy
  obtain ⟨hd,hl⟩ := degree_and_lead h.nonzero h.monic.ne_zero h.top hY
  exact ⟨hd,hl,hR⟩

omit [CharP K 2] in
theorem Window.stable (h : Window F S D) {Y u : K[X]} (hy : Y ∈ stratum F S D R)
    (hu : S ∣ u) (hu' : u.derivative = 0) (hd : u.natDegree < S.natDegree+D) :
    Y+u ∈ stratum F S D R := by
  obtain ⟨hY,hR⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨progression_shift h.monic.ne_zero hY hu hd,
    by rw [derivative_add,hu',add_zero,hR]⟩

theorem Window.low_stable (h : Window F S D) {Y : K[X]} (hy : Y ∈ stratum F S D R)
    {e : ℕ} (he : e ≤ 1) {P : K[X]} (hp : P ∈ short K (2*(F.natDegree/64))) :
    Y + low S e P ∈ stratum F S D R := by
  apply h.stable hy (low_dvd S e P) (low_derivative S e P)
  have := low_bound h.monic.ne_zero h.small he hp
  have := h.wide
  have := h.large
  omega

/-- Off-diagonal autocorrelation on the whole derivative fiber is zero.
All assumptions concern the forms, the class and the shift degrees. -/
theorem stratum_correlation (w : Window F S D)
    {c : ι → K} (hc : ∀ i, c i ≠ 0) (hd : ∑ i, (c i)⁻¹ ≠ 0)
    (hr : 7*F.natDegree ≤ 8*R.natDegree) (hr' : R.natDegree < F.natDegree)
    {u : K[X]} (u0 : u ≠ 0) (hu : 6*u.natDegree ≤ F.natDegree) (hu' : u.derivative = 0)
    (hp : (2+3*R.natDegree+u.natDegree)%4 = 0) :
    ∑ Y ∈ stratum F S D R, tupleSign c Y * tupleSign c (Y+u) = 0 := by
  have r0 : R ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hr
    have := w.large
    omega
  obtain ⟨h,hl,hw,he⟩ := choose_middle w.large w.wide w.small hr hr' hu hp
  obtain ⟨a,ha,has⟩ := fourth_hits (multiplier_ne_zero hd (leadingCoeff_ne_zero.mpr w.nonzero)
    (leadingCoeff_ne_zero.mpr r0) (leadingCoeff_ne_zero.mpr u0))
  obtain ⟨hs,hv',hv,hc'⟩ := middle_props w.monic h ha
  refine signed_pairing (t := middle S h a)
    (fun Y hy => w.stable hy hs hv' (hv ▸ hw)) (CharTwo.add_self_eq_zero _)
    (fun Y => tupleSign c Y * tupleSign c (Y+u)) ?_ ?_
  · intro Y _
    rw [mul_pow,tupleSign_sq c hc,tupleSign_sq c hc,mul_one]
  · intro Y hy
    obtain ⟨hy',hlc,hdy⟩ := w.fixed hy
    exact four_flip hc (by rw [hdy];exact r0) u0 (by omega) (by have := w.top;omega) hu' hv'
      (by rw [hdy,hy',hv]; exact he) (by rw [hlc,hdy,hc'];exact has)

theorem stratum_orthogonal (w : Window F S D)
    {c : ι → K} (hc : ∀ i, c i ≠ 0) (hd : ∑ i, (c i)⁻¹ ≠ 0)
    (hr : 7*F.natDegree ≤ 8*R.natDegree) (hr' : R.natDegree < F.natDegree)
    {e : ℕ} (he : e ≤ 1) (he' : (2+3*R.natDegree+(2*S.natDegree+2*e))%4 = 0)
    {P Q : K[X]} (hp : P ∈ short K (2*(F.natDegree/64)))
    (hq : Q ∈ short K (2*(F.natDegree/64))) (hpq : P ≠ Q) :
    ∑ Y ∈ stratum F S D R, tupleSign c (Y+low S e P) * tupleSign c (Y+low S e Q) = 0 := by
  obtain ⟨hne,heq⟩ := low_degree w.monic.ne_zero e (mt CharTwo.add_eq_zero.mp hpq)
  have h := stratum_correlation w hc hd hr hr' hne
    (low_bound w.monic.ne_zero w.small he (short_add hp hq)) (low_derivative _ _ _) (by omega)
  rw [← translate_sum (t:=low S e P) (fun _ hy => w.low_stable hy he hp)
    (CharTwo.add_self_eq_zero _) (fun Y => tupleSign c Y * tupleSign c (Y+low S e (P+Q)))] at h
  have he' (Y A B : K[X]) : (Y+A)+(A+B) = Y+B := by
    rw [add_assoc,← add_assoc A A B,CharTwo.add_self_eq_zero,zero_add]
  simpa only [low_add,he'] using h

theorem stratum_bound (w : Window F S D)
    {c : ι → K} (hc : ∀ i, c i ≠ 0) (hd : ∑ i, (c i)⁻¹ ≠ 0)
    (hr : 7*F.natDegree ≤ 8*R.natDegree)
    (hex : (stratum F S D R).Nonempty) :
    ((Fintype.card K ^ (F.natDegree/64) : ℕ):ℤ) *
      |∑ Y ∈ stratum F S D R, tupleSign c Y| ≤ (stratum F S D R).card := by
  obtain ⟨Y,hy⟩ := hex
  obtain ⟨hy',_,hdy⟩ := w.fixed hy
  have hr' : R.natDegree < F.natDegree := by
    rw [← hdy,← hy']
    exact natDegree_derivative_lt (by have := w.large; omega)
  have r0 : R ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hr
    have := w.large
    omega
  obtain ⟨e,he,he'⟩ := choose_parity (derivative_even (F:=Y) (hdy ▸ r0)) S.natDegree
  rw [hdy] at he'
  refine orthogonal_bound _ (short K (2*(F.natDegree/64)))
    (fun P Z => tupleSign c (Z+low S e P)) (fun _ _ _ _ => tupleSign_sq c hc _)
    (fun _ hp _ hq hpq => stratum_orthogonal w hc hd hr hr' he he' hp hq hpq) ?_
    (pow_pos Fintype.card_pos _) ?_
  · exact fun P hp => translate_sum (fun _ hz => w.low_stable hz he hp)
      (CharTwo.add_self_eq_zero _) (tupleSign c)
  · rw [card_short,mul_comm 2,pow_mul]

end CP20.Difference
