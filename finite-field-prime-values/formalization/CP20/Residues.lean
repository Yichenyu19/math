import CP20.Offset

/-!
# The coefficient of T⁻¹ at infinity by polynomial division

No Laurent expansions are needed. A certificate is a remainder R of
A modulo the denominator F of degree less than deg F. Its top possible
coefficient divided by lc F is the required coefficient of A/F.
Residues add by common denominators, even for noncoprime polynomials.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Roots
variable {L : Type} [Field L]

def AtInfinity (F A : L[X]) (r : L) : Prop :=
  ∃ R : L[X], F ∣ (A-R) ∧ R.degree < (F.natDegree : WithBot ℕ) ∧
    R.coeff (F.natDegree-1) = F.leadingCoeff * r

theorem weighted_roots [IsAlgClosed L] {F : L[X]} (hF : F ≠ 0) (W : L[X]) :
    AtInfinity F (W * F.derivative) (F.roots.map (fun x => W.eval x)).sum := by
  generalize hn : F.natDegree = n
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    by_cases hn0 : n = 0
    · rw [eq_C_of_natDegree_eq_zero (hn.trans hn0)]
      exact ⟨0, by simp⟩
    have hd : 0 < F.degree := natDegree_pos_iff_degree_pos.mp (by omega)
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root F hd.ne'
    obtain ⟨G,rfl⟩ := dvd_iff_isRoot.mpr hx
    have hG := right_ne_zero_of_mul hF
    have hX : (X - C x) ≠ 0 := X_sub_C_ne_zero x
    rw [natDegree_mul hX hG,natDegree_X_sub_C] at hn
    obtain ⟨R,hr,hrd,hrc⟩ := ih G.natDegree (by omega) hG rfl
    refine ⟨C (W.eval x) * G + (X-C x)*R,?_,?_,?_⟩
    · have he : W * derivative ((X-C x)*G) - (C (W.eval x) * G + (X-C x)*R) =
          (W-C (W.eval x))*G + (X-C x)*(W * derivative G - R) := by
        rw [derivative_mul,derivative_sub,derivative_X,derivative_C]
        ring
      rw [he]
      exact dvd_add (mul_dvd_mul X_sub_C_dvd_sub_C_eval dvd_rfl) (mul_dvd_mul dvd_rfl hr)
    · rw [natDegree_mul hX hG,natDegree_X_sub_C,degree_lt_iff_coeff_zero,sub_mul]
      rw [degree_lt_iff_coeff_zero] at hrd
      intro m hm
      cases m with
      | zero => omega
      | succ m =>
        rw [coeff_add,coeff_C_mul,coeff_sub,coeff_X_mul,coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < m+1),
          hrd m (by omega),hrd (m+1) (by omega)]
        simp
    · rw [natDegree_mul hX hG,natDegree_X_sub_C,Nat.add_sub_cancel_left,
        leadingCoeff_mul,(monic_X_sub_C x).leadingCoeff,one_mul,roots_mul hF,roots_X_sub_C,
        Multiset.map_add,Multiset.sum_add,Multiset.map_singleton,Multiset.sum_singleton,
        sub_mul,coeff_add,coeff_C_mul,coeff_natDegree,coeff_sub,coeff_C_mul,
        (degree_lt_iff_coeff_zero _ _).mp hrd _ le_rfl]
      have hshift : (X*R).coeff G.natDegree = R.coeff (G.natDegree-1) := by
        cases he : G.natDegree with
        | zero =>
          rw [coeff_X_mul_zero,Nat.zero_sub]
          exact ((degree_lt_iff_coeff_zero _ _).mp hrd _ he.le).symm
        | succ d => rw [coeff_X_mul,Nat.succ_sub_one]
      rw [hshift,hrc]
      ring

theorem rootMoment_residue [IsAlgClosed L] {F : L[X]} (hF : F ≠ 0) :
    AtInfinity F (X * F.derivative ^ 3) (rootMoment F) := by
  have h := weighted_roots hF (X * F.derivative ^ 2)
  rw [← show X * F.derivative ^ 2 * F.derivative = X * F.derivative ^ 3 by ring]
  simpa only [rootMoment,eval_mul,eval_X,eval_pow] using h

theorem top_product {R G : L[X]} {n : ℕ} (hn : 0 < n) (h : R.degree < (n:WithBot ℕ)) :
    (R*G).natDegree < n+G.natDegree ∧
      (R*G).coeff (n+G.natDegree-1) = R.coeff (n-1)*G.leadingCoeff := by
  have hr : R.natDegree < n := by
    by_cases hr : R = 0
    · rwa [hr,natDegree_zero]
    · exact (natDegree_lt_iff_degree_lt hr).mpr h
  have hd := natDegree_mul_le (p := R) (q := G)
  refine ⟨by omega,?_⟩
  by_cases he : R.natDegree = n-1
  · rw [show n+G.natDegree-1 = R.natDegree+G.natDegree by omega, coeff_mul_degree_add_degree,
      ← he,coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : (R*G).natDegree < n+G.natDegree-1),
      coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < n-1),zero_mul]

theorem AtInfinity.add {F G A B : L[X]} {r s : L}
    (hF : 0 < F.natDegree) (hG : 0 < G.natDegree) (hr : AtInfinity F A r)
    (hs : AtInfinity G B s) : AtInfinity (F*G) (A*G+B*F) (r+s) := by
  have hf : F ≠ 0 := by intro h; rw [h,natDegree_zero] at hF; omega
  have hg : G ≠ 0 := by intro h; rw [h,natDegree_zero] at hG; omega
  obtain ⟨R,hd,hdeg,he⟩ := hr
  obtain ⟨S,hd',hdeg',he'⟩ := hs
  obtain ⟨h1,h2⟩ := top_product (G := G) hF hdeg
  obtain ⟨h3,h4⟩ := top_product (G := F) hG hdeg'
  refine ⟨R*G+S*F,?_,?_,?_⟩
  · rw [add_sub_add_comm,← sub_mul,← sub_mul]
    exact dvd_add (mul_dvd_mul hd dvd_rfl) (by rw [mul_comm F G]; exact mul_dvd_mul hd' dvd_rfl)
  · rw [natDegree_mul hf hg]
    exact (degree_le_natDegree.trans_lt (by
      have := natDegree_add_le (R*G) (S*F)
      exact_mod_cast (show (R*G+S*F).natDegree < F.natDegree + G.natDegree by omega)))
  · rw [natDegree_mul hf hg,leadingCoeff_mul,coeff_add,h2,he,Nat.add_comm F.natDegree,h4,he']
    ring

theorem AtInfinity.small {F A : L[X]} {r : L} (hr : AtInfinity F A r)
    (ha : A.natDegree < F.natDegree) :
    A.coeff (F.natDegree-1) = F.leadingCoeff * r := by
  obtain ⟨R,h,hdeg,he⟩ := hr
  have hR : R.natDegree < F.natDegree := by
    by_cases h0 : R = 0
    · rw [h0,natDegree_zero]; omega
    · exact (natDegree_lt_iff_degree_lt h0).mpr hdeg
  have h0 : A-R = 0 := by
    by_contra hne
    have hd := natDegree_le_of_dvd h hne
    have := natDegree_sub_le A R
    omega
  rwa [sub_eq_zero.mp h0]

end CP20.Roots
