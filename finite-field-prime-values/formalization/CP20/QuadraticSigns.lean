import CP20.Secants

/-!
# CP20 §2: the full product law, including (7)

Construct the two Artin–Schreier equalities for each sign inside one
algebraic closure, then sum them there. The common offset drops out on
every binary relation. This is a proof about actual polynomial Möbius
values; neither a discriminant law nor a parity identity is assumed.
-/

noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid
namespace CP20.Roots
variable {K L ι : Type} [Field K] [Fintype K] [CharP K 2] [Field L] [CharP L 2]

theorem iterate_artin_schreier {s : L} {m : ℕ} (hs : s^2+s = (m : L)) (f : ℕ) :
    s^(2^f) + s = ((f*m : ℕ) : L) := by
  induction f with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ f ih =>
    have h := congrArg (iterateFrobenius L 2 f) hs
    rw [map_add,map_pow,map_natCast,iterateFrobenius_def] at h
    rw [pow_succ,pow_mul,Nat.succ_mul,Nat.cast_add,← h,← ih]
    generalize s^(2^f) = a
    rw [show a+s+(a^2+a)=a^2+s+(a+a) by ring, CharTwo.add_self_eq_zero, add_zero]

theorem as_sign (L : Type) [Field L] [CharP L 2] [Algebra K L] [Algebra.IsAlgebraic K L]
    [IsAlgClosed L] {F : K[X]} (hn : 0 < F.natDegree) {c : K} (hc : c ≠ 0) :
    ∃ s : L, s^2+s = ((F.natDegree/2 : ℕ):L) +
        (algebraMap K L (c⁻¹))^4 * offset (F.map (algebraMap K L)) ∧
      fr K L s + s = ((normalizedFactors (value F c)).card : L) := by
  obtain ⟨l,h,hd,he⟩ := sign_order_separable L (value_separable F hc)
  have hl := h.roots
  rw [aroots_def, show (value F c).map (algebraMap K L) =
    value (F.map (algebraMap K L)) (algebraMap K L c) by simp [value]] at hl
  refine ⟨orient l,?_,?_⟩
  · rw [he, berlekamp_value (by rwa [natDegree_map])
      ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hc) hl hd, natDegree_map,map_inv₀]
  · rw [h.sign,value_degree F hn hc,Nat.cast_mul, Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul,zero_add]

theorem relations_mod_two (L : Type) [Field L] [CharP L 2] [Algebra K L] [Algebra.IsAlgebraic K L]
    [IsAlgClosed L] {F : K[X]} (hn : 0 < F.natDegree) {f : ℕ} (hq : Fintype.card K = 2^f)
    {c : ι → K} (hc : ∀ i, c i ≠ 0) (H : Finset ι) (hr : ∑ i ∈ H, (c i)⁻¹ = 0) :
    (∑ i ∈ H, (normalizedFactors (value F (c i))).card) ≡
      f * (F.natDegree/2) * H.card [MOD 2] := by
  choose s hs he using fun i => as_sign L hn (hc i)
  have hs0 : (∑ i ∈ H, algebraMap K L ((c i)⁻¹)) = 0 := by rw [← map_sum,hr,map_zero]
  have ha : (∑ i ∈ H, s i)^2 + (∑ i ∈ H, s i) =
      ((H.card * (F.natDegree/2) : ℕ) : L) := by
    have hsq : (∑ i ∈ H, s i)^2 = ∑ i ∈ H, (s i)^2 := map_sum (frobenius L 2) s H
    rw [hsq,← Finset.sum_add_distrib]
    simp_rw [hs]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← fourth_sum, hs0]
    simp [nsmul_eq_mul]
  have hb := iterate_artin_schreier ha f
  rw [← hq,← fr_apply, map_sum,← Finset.sum_add_distrib] at hb
  simp_rw [he] at hb
  rw [← CharP.natCast_eq_natCast L 2, Nat.cast_sum,hb]
  congr 1
  ring

end CP20.Roots
namespace CP20.Quadratic
open Roots Parity

theorem predicted_pow (f n : ℕ) : predicted f n = (-1 : ℤ) ^ (f * (n/2)) := by
  rw [predicted, neg_one_pow_eq_pow_mod_two]
  have h : f * (n / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize f * (n/2) % 2 = a at *
  have : a = 0 ∨ a = 1 := by omega
  rcases this with h'|h' <;> simp [h']

variable {K ι : Type} [Field K] [Fintype K] [CharP K 2]

/-- Corollary 2.3, sign on each relation, no distinctness hypothesis needed. -/
theorem products {F : K[X]} (hn : 0 < F.natDegree) {f : ℕ} (hq : Fintype.card K = 2^f)
    {c : ι → K} (hc : ∀ i, c i ≠ 0) (H : Finset ι) (hr : ∑ i ∈ H, (c i)⁻¹ = 0) :
    (∏ i ∈ H, mobius (value F (c i))) = predicted f F.natDegree ^ H.card := by
  have h := relations_mod_two (AlgebraicClosure K) hn hq hc H hr
  simp only [mobius, fun i => value_squarefree F (hc i),ite_true]
  rw [Finset.prod_pow_eq_pow_sum,predicted_pow, ← pow_mul,
    neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (f * _ * _)]
  exact congrArg (fun a : ℕ => (-1:ℤ)^a) h

end CP20.Quadratic
