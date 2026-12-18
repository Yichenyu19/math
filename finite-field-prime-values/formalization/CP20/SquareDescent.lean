import CP20.MediumFactor
import Mathlib.FieldTheory.Perfect

/-!
# Descending geometric square-divisor size, not the divisor itself

Write W=B² A with A squarefree. Over each extension A remains
squarefree. Any geometric square root of a divisor of W must divide
the base change of B. This handles witnesses not defined over K.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Separation
variable {K L : Type} [Field K] [Field L]

theorem square_root_dvd {M B A : K[X]} (hb : B ≠ 0) (ha : Squarefree A)
    (hd : M^2 ∣ B^2*A) : M ∣ B := by
  let G := gcd M B
  have hg : G ≠ 0 := ne_zero_of_dvd_ne_zero hb (gcd_dvd_right _ _)
  have hm : G*(M/G) = M := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have hn : G*(B/G) = B := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)
  have hc : IsCoprime (M/G) (B/G) := isCoprime_div_gcd_div_gcd hb
  have hs : (M/G)^2 ∣ (B/G)^2*A := by
    rw [← mul_dvd_mul_iff_left (pow_ne_zero 2 hg),← mul_assoc,← mul_pow,← mul_pow,hm,hn]
    exact hd
  have hv := (hc.pow_left.pow_right.dvd_of_dvd_mul_left hs)
  have hu := ha _ (by rw [← pow_two];exact hv : M/G * (M/G) ∣ A)
  have hmg : M ∣ G := by
    have hv' := mul_dvd_mul_left G (hu.dvd (a:=1))
    rw [hm,mul_one] at hv'
    exact hv'
  exact hmg.trans (gcd_dvd_right _ _)

def HasSquare (W : K[X]) (H : ℕ) : Prop :=
  ∃ M : K[X], M.Monic ∧ H ≤ M.natDegree ∧ M^2 ∣ W

theorem descend_square [PerfectField K] (f : K →+* L) {W : K[X]} (hw : W ≠ 0)
    {H : ℕ} (h : HasSquare (W.map f) H) : HasSquare W H := by
  obtain ⟨B,A,he,ha⟩ := exists_sq_mul_squarefree W
  have hb : B ≠ 0 := fun hz => hw (by rw [← he,hz];simp)
  obtain ⟨M,_,hd,hm⟩ := h
  rw [← he,Polynomial.map_mul,Polynomial.map_pow] at hm
  have hA : Squarefree (A.map f) :=
    ((PerfectField.separable_iff_squarefree.mpr ha).map).squarefree
  have hb' : B.map f ≠ 0 := (Polynomial.map_ne_zero hb)
  have hh := natDegree_le_of_dvd (square_root_dvd hb' hA hm) hb'
  rw [natDegree_map] at hh
  refine ⟨normalize B,monic_normalize hb,by rw [natDegree_normalize]; exact hd.trans hh,?_⟩
  rw [← he]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (normalize_associated B).dvd 2) _

theorem extend_square (f : K →+* L) {W : K[X]} {H : ℕ} (h : HasSquare W H) :
    HasSquare (W.map f) H := by
  obtain ⟨M,hm,hd,hh⟩ := h
  refine ⟨M.map f,hm.map _,by rwa [natDegree_map],?_⟩
  rw [← Polynomial.map_pow]
  exact Polynomial.map_dvd f hh

end CP20.Separation
