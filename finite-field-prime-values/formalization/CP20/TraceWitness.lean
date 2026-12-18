import CP20.DyadicTest

/-!
# A sparse specialization detecting every eligible odd weight
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Wild
variable {K : Type} [Field K] {a : K} {m d b k W l : ℕ}

def testValue (A : PowerSeries K) (W l : ℕ) := coeff W ((euler A)^3*(A⁻¹)^l)

structure TestIndices (m W l : ℕ) where
  k : ℕ
  b : ℕ
  d : ℕ
  eight : 8 ≤ d
  odd_min : 9 ≤ b
  last : d ≤ m
  before : b < m
  even : 2 ∣ d
  odd : ¬2 ∣ b
  denominator : 0 < l
  size : l ≤ k
  dyadic : ∃ r, k = 2^r
  target : W = 18+b+k*d

structure Allowed (F : K[X]) (a : K) (m : ℕ) : Prop where
  degree : F.natDegree = m
  lead : F.leadingCoeff = a
  gap : ∀ i, m-8 < i → i < m → F.coeff i = 0

def sparse (a x t : K) (d b : ℕ) : K[X] :=
  Polynomial.C a + Polynomial.X^d +
    Polynomial.C t*(Polynomial.X^9+Polynomial.C x*Polynomial.X^b)

theorem sparse_coe (a x t : K) (d b : ℕ) :
    (sparse a x t d b : PowerSeries K) = base a d + C t*odds x b := by
  simp only [sparse,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_C,
    Polynomial.coe_X,base,odds]

theorem sparse_allowed (ha : a ≠ 0) (x t : K) (h : TestIndices m W l) :
    Allowed ((sparse a x t h.d h.b).reflect m) a m := by
  have hb := h.odd_min
  have hd := h.eight
  have hb' := h.before
  have hd' := h.last
  let F := sparse a x t h.d h.b
  have hc (n : ℕ) : F.coeff n = (if n=0 then a else 0) + (if n=h.d then 1 else 0) +
      t*((if n=9 then 1 else 0)+x*(if n=h.b then 1 else 0)) := by
    simp only [F,sparse,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      Polynomial.coeff_C]
  have hm : F.natDegree ≤ m := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [hc,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega)]
    ring
  have he : (F.reflect m).coeff m = a := by
    rw [Polynomial.coeff_reflect,Polynomial.revAt_le le_rfl,Nat.sub_self,hc,
      ite_eq_left rfl,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    ring
  have hn : (F.reflect m).natDegree = m :=
    le_antisymm (Polynomial.natDegree_reflect_le.trans (max_le le_rfl hm))
      (Polynomial.le_natDegree_of_ne_zero (he ▸ ha))
  refine ⟨hn,?_,?_⟩
  · change (F.reflect m).coeff (F.reflect m).natDegree = a
    rw [hn,he]
  intro i hi hi'
  change (F.reflect m).coeff i = _
  rw [Polynomial.coeff_reflect,Polynomial.revAt_le hi'.le,hc,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega)]
  ring

variable [CharP K 2]
attribute [local instance] ps_char

theorem odd_euler (hn : ¬2 ∣ b) : euler ((X:PowerSeries K)^b) = X^b := by
  obtain ⟨i,hb⟩ : ∃ i, b = 2*i+1 := ⟨b/2,by omega⟩
  rw [euler_Xpow,hb,Nat.cast_add,(CharP.cast_eq_zero_iff K 2 _).mpr (dvd_mul_right _ _),
    Nat.cast_one,zero_add,map_one,one_mul]

theorem sparse_euler (hd : 2 ∣ d) (hb : ¬2 ∣ b) (a x t : K) :
    euler (base a d+C t*odds x b) = C t*odds x b := by
  have h1 : euler (base a d) = 0 := by
    rw [base,euler_add,euler_C,euler_Xpow,(CharP.cast_eq_zero_iff K 2 _).mpr hd,
      map_zero,zero_mul,zero_add]
  have h2 : euler (odds x b) = odds x b := by
    rw [odds,euler_add,euler_mul,euler_C,odd_euler hb,odd_euler (by decide : ¬2 ∣ 9),
      zero_mul,zero_add]
  rw [euler_add,h1,euler_mul,euler_C,h2,zero_mul,zero_add,zero_add]

theorem test_nonzero [Infinite K] (ha : a ≠ 0) (h : TestIndices m W l) :
    ∃ F : K[X], Allowed F a m ∧ testValue (rev m F) W l ≠ 0 := by
  have hd : 0 < h.d := lt_of_lt_of_le (by decide) h.eight
  have hb : 0 < h.b := lt_of_lt_of_le (by decide) h.odd_min
  obtain ⟨r,hr⟩ := h.dyadic
  have ht : coeff W (X^(18+h.b)*((base a h.d)⁻¹)^l) ≠ 0 := by
    intro he
    have hu : W = h.k*h.d+(18+h.b) := h.target.trans (add_comm _ _)
    have hx := congrArg (fun n => coeff n (X^(18+h.b)*((base a h.d)⁻¹)^l)) hu
    rw [he,coeff_X_pow_mul] at hx
    exact base_dyadic ha hd h.denominator h.size hr hx.symm
  obtain ⟨x,hx⟩ := choose_odds ht
  have ho : constantCoeff (odds x h.b) = 0 := by
    rw [odds,map_add,map_mul,map_pow,map_pow,constantCoeff_X,zero_pow hb.ne',
      zero_pow (by decide : 9 ≠ 0),mul_zero,add_zero]
  obtain ⟨t,ht,hh⟩ := nonzero_perturbation (by rw [base_const _ hd];exact ha) ho hx
  refine ⟨_,sparse_allowed ha x t h,?_⟩
  rw [testValue,rev,Polynomial.reflect_reflect,sparse_coe,sparse_euler h.even h.odd,
    mul_pow,← map_pow,mul_assoc,coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ ht) hh

end CP20.Wild
