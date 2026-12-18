import CP20.Monics

/-!
# An unconditional separable test

For Q(T,X)=a X+b(T), a≠0 constant, n>deg b, no finite modulus and
only a fixed leading coefficient, the long-test divisor sum is exactly
zero for every 2≤j≤n. This is a special case of the sought estimate,
not the multiple-form theorem and not a general progression result.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Divisor
variable {K : Type} [Field K] [Fintype K]

/-- Full degree-n shell with specified leading coefficient. -/
def prescribed (γ : K) (n : ℕ) : Finset K[X] :=
  (monics K n).image (fun P => C γ * P)

theorem mem_prescribed {γ : K} (hγ : γ ≠ 0) {F : K[X]} {n : ℕ} :
    F ∈ prescribed γ n ↔ F.leadingCoeff = γ ∧ F.natDegree = n := by
  rw [prescribed,Finset.mem_image]
  constructor
  · rintro ⟨P,hP,rfl⟩
    obtain ⟨hm,hd⟩ := mem_monics.mp hP
    rw [leadingCoeff_mul,leadingCoeff_C, hm.leadingCoeff,mul_one,natDegree_C_mul hγ,hd]
    simp
  · rintro ⟨hl,hd⟩
    refine ⟨C γ⁻¹ * F, mem_monics.mpr ⟨?_,?_⟩,?_⟩
    · rw [Monic,leadingCoeff_mul,leadingCoeff_C,hl,inv_mul_cancel₀ hγ]
    · rw [natDegree_C_mul (inv_ne_zero hγ),hd]
    · rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hγ,map_one,one_mul]

theorem card_prescribed {γ : K} (hγ : γ ≠ 0) (n : ℕ) :
    (prescribed γ n).card = Fintype.card K ^ n := by
  rw [prescribed,Finset.card_image_of_injective _ (mul_right_injective₀ (C_ne_zero.mpr hγ)),
    card_monics]

def affine (a : K) (b F : K[X]) := C a * F + b
def monicAffine (γ a : K) (b F : K[X]) := C ((a*γ)⁻¹) * affine a b F

theorem shift_sum {R : Type} [AddCommMonoid R] {n : ℕ} {d : K[X]} (hd : d.natDegree < n)
    (g : K[X] → R) :
    ∑ P ∈ monics K n, g (P + d) = ∑ P ∈ monics K n, g P := by
  have hshift {D P : K[X]} (he : D.natDegree < n) (hp : P ∈ monics K n) :
      P+D ∈ monics K n := by
    obtain ⟨hm,hp⟩ := mem_monics.mp hp
    have hlt : D.natDegree < P.natDegree := by omega
    exact mem_monics.mpr ⟨hm.add_of_left (degree_lt_degree hlt),
      (natDegree_add_eq_left_of_natDegree_lt hlt).trans hp⟩
  refine Finset.sum_bij (fun P _ => P+d) (fun _ hp => hshift hd hp)
    (fun _ _ _ _ he => add_right_cancel he) ?_ (fun _ _ => rfl)
  intro Y hY
  exact ⟨Y + -d,hshift (D := -d) (by rwa [natDegree_neg]) hY,by simp⟩

omit [Fintype K] in
theorem normalize_affine {γ a : K} (hγ : γ ≠ 0) (ha : a ≠ 0) (b P : K[X]) :
    monicAffine γ a b (C γ * P) = P + C ((a*γ)⁻¹) * b := by
  rw [monicAffine, affine,mul_add,← mul_assoc (C a),← map_mul,← mul_assoc,
    ← map_mul,inv_mul_cancel₀ (mul_ne_zero ha hγ),map_one,one_mul]

omit [Fintype K] in
theorem affine_associated {γ a : K} (hγ : γ ≠ 0) (ha : a ≠ 0) (b F : K[X]) :
    Associated (monicAffine γ a b F) (affine a b F) := by
  rw [monicAffine,mul_comm]
  exact associated_mul_unit_left _ _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    (inv_ne_zero (mul_ne_zero ha hγ))))

theorem affine_sum {R : Type} [AddCommMonoid R] {n : ℕ} {γ a : K}
    (hγ : γ ≠ 0) (ha : a ≠ 0) {b : K[X]} (hb : b.natDegree < n) (g : K[X] → R) :
    ∑ F ∈ prescribed γ n, g (monicAffine γ a b F) = ∑ P ∈ monics K n, g P := by
  rw [prescribed,Finset.sum_image (mul_right_injective₀ (C_ne_zero.mpr hγ)).injOn]
  simp_rw [normalize_affine hγ ha]
  exact shift_sum ((natDegree_C_mul_le _ _).trans_lt hb) g

/-- The original divisor sum of the normalized class, not a surrogate
formal power series. This vanishes identically throughout the long range. -/
theorem affine_cancellation {n j : ℕ} {γ a : K} (hγ : γ ≠ 0) (ha : a ≠ 0)
    {b : K[X]} (hb : b.natDegree < n) (h : 2 ≤ j) (hj : j ≤ n) :
    ∑ F ∈ prescribed γ n, B (monicAffine γ a b F) j = 0 := by
  rw [affine_sum hγ ha hb (fun Y => B Y j), B_sum_zero K h hj]

/-- In particular, cancellation of the actual unnormalized Möbius values. -/
theorem affine_mobius {n : ℕ} {γ a : K} (hγ : γ ≠ 0) (ha : a ≠ 0)
    {b : K[X]} (hb : b.natDegree < n) (hn : 2 ≤ n) :
    ∑ F ∈ prescribed γ n, mobius (affine a b F) = 0 := by
  simp_rw [← fun F => mobius_associated (affine_associated hγ ha b F)]
  rw [affine_sum hγ ha hb mobius]
  exact complete_cancellation K hn

end CP20.Divisor
