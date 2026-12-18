import CP20.Unbalanced

/-!
# Statements in the original variables, for the quadratic family

The parameter n is the actual degree of the representative. M denotes
the number of further fixed coefficients below its leading coefficient.
A representative low-degree modulus S need only be monic, with no local
admissibility condition for the Möbius sums.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Quadratic
open Roots Difference Classes Divisor
variable {K ι : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
theorem window_of_top {F S : K[X]} {M : ℕ} (hn : 64 ≤ F.natDegree)
    (hs : S.Monic) (hb : 100*S.natDegree ≤ F.natDegree) (hm : 100*M ≤ F.natDegree) :
    Window F S (F.natDegree-S.natDegree-M) := by
  exact ⟨hs,hn,hb,by omega,by omega⟩

omit [CharP K 2] in
theorem top_class {F S Y : K[X]} {M : ℕ} (hs : S.Monic)
    (hw : S.natDegree + M ≤ F.natDegree) :
    Y ∈ progression F S (F.natDegree-S.natDegree-M) ↔
      S ∣ Y-F ∧ ∀ k, F.natDegree-M ≤ k → Y.coeff k = F.coeff k := by
  rw [mem_class_iff hs.ne_zero,show S.natDegree+(F.natDegree-S.natDegree-M) =
    F.natDegree-M by omega]

omit [Fintype K] in
theorem normalized_eq {c : ι → K} (hc : ∀ i, c i ≠ 0) {F : K[X]}
    (hn : 0 < F.natDegree) (i : ι) :
    normalized c F i = C ((F.leadingCoeff^2)⁻¹) * value F (c i) := by
  have hf : F.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (fun e => by rw [e,natDegree_zero] at hn; omega)
  have hm : (C ((F.leadingCoeff^2)⁻¹) * value F (c i)).Monic := by
    rw [Monic,leadingCoeff_mul,leadingCoeff_C,leading_value F hn (hc i),
      inv_mul_cancel₀ (pow_ne_zero 2 hf)]
  apply eq_of_monic_of_associated (normalized_monic hc F i) hm
  rw [mul_comm]
  exact (normalize_associated _).trans (associated_mul_unit_left _ _
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hf))))).symm

/-- §12, first case: every degree-n input, including all bad residues.
No restriction on n besides positivity, and no large-field requirement. -/
theorem relation_product {F : K[X]} (hn : 0 < F.natDegree) {f : ℕ}
    (hq : Fintype.card K = 2^f) {c : ι → K} (hc : ∀ i, c i ≠ 0)
    {H : Finset ι} (h : ∑ i ∈ H, (c i)⁻¹ = 0) :
    (∏ i ∈ H, mobius (normalized c F i)) = (-1:ℤ)^(H.card*f*(F.natDegree/2)) := by
  simp_rw [normalized,fun P => mobius_associated (normalize_associated P)]
  rw [products hn hq hc H h,predicted_pow,← pow_mul]
  congr 1
  ring

/-- §12, second case: the full joint Möbius saving on any such class.
Dividing the two sides by q^D and then by q^⌊n/64⌋ gives the mean bound. -/
theorem nonrelation_product {F S : K[X]} {M : ℕ} (hn : 64 ≤ F.natDegree)
    (hs : S.Monic) (hb : 100*S.natDegree ≤ F.natDegree) (hm : 100*M ≤ F.natDegree)
    {c : ι → K} (hc : ∀ i, c i ≠ 0) {H : Finset ι} (h : ∑ i ∈ H, (c i)⁻¹ ≠ 0) :
    (Fintype.card K:ℤ)^(F.natDegree/64) *
      |∑ Y ∈ progression F S (F.natDegree-S.natDegree-M), ∏ i ∈ H, mobius (normalized c Y i)| ≤
      2*(Fintype.card K:ℤ)^(F.natDegree-S.natDegree-M) := by
  have hd : ∑ i : H, (c i)⁻¹ ≠ 0 := by rw [Finset.sum_coe_sort H (fun i => (c i)⁻¹)];exact h
  have hh := nonrelation_bound (window_of_top hn hs hb hm) (c:=fun i : H => c i) (fun i => hc i) hd
  simp_rw [normalized,fun P => mobius_associated (normalize_associated P)]
  simp_rw [tupleSign,fun Y => Finset.prod_coe_sort H (fun i => mobius (value Y (c i)))] at hh
  exact hh

variable [Fintype ι]

def cornerSet (n A : ℕ) (j : ι → ℕ) : Finset ι := Finset.univ.filter fun i => 2*n-A < j i

/-- Proposition 3.1, entire unbalanced corner in this family. A may be
⌊n/(100s)⌋ with s=2k or any smaller nonnegative cutoff. -/
theorem unbalanced_range {F S : K[X]} {M A : ℕ} (hn : 64 ≤ F.natDegree)
    (hs : S.Monic) (hb : 200*S.natDegree ≤ F.natDegree) (hm : 100*M ≤ F.natDegree)
    {c : ι → K} (hc : ∀ i, c i ≠ 0)
    (ha : 200*Fintype.card ι*A ≤ F.natDegree) {j : ι → ℕ}
    (hj : ∀ i, j i ≤ 2*F.natDegree)
    (hcorner : ∀ i, j i < A ∨ 2*F.natDegree-A < j i)
    (hd : ∑ i ∈ cornerSet F.natDegree A j, (c i)⁻¹ ≠ 0) :
    (Fintype.card K:ℤ)^(F.natDegree/64) *
      |∑ Y ∈ progression F S (F.natDegree-S.natDegree-M), profileB (normalized c Y) j| ≤
      2*(Fintype.card K:ℤ)^(F.natDegree-S.natDegree-M) * 2^(Fintype.card ι*(2*F.natDegree)) := by
  let H := cornerSet F.natDegree A j
  let t : ι → ℕ := high (fun _ => 2*F.natDegree) H j
  have ht : ∀ i ∈ (Finset.univ : Finset ι), t i ≤ A := by
    intro i _
    have := hcorner i
    have := hj i
    simp only [t,high,H,cornerSet,Finset.mem_filter,Finset.mem_univ,true_and]
    split <;> omega
  have he : high (fun _ => 2*F.natDegree) H t = j := by
    funext i
    have := hj i
    simp only [t,high]
    split <;> omega
  have hl := Finset.sum_le_card_nsmul _ t A ht
  rw [Finset.card_univ,smul_eq_mul] at hl
  rw [mul_assoc] at ha
  have hl2 : (∑ i, t i) ≤ Fintype.card ι * A := hl
  have hw : 100*(S.natDegree+∑ i, t i) ≤ F.natDegree := by omega
  have h := unbalanced_corner (window_of_top hn hs (by omega) hm) hc hd hw
  rwa [he] at h

end CP20.Quadratic
