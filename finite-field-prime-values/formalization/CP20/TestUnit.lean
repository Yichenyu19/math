import CP20.TestScalarMap

/-!
# Unit-size witnesses for the odd tests, with a prescribed leading unit
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] {a : K} {m W l s i u : ℕ}

theorem prime_closure_unit (f : AlgebraicClosure (ZMod 2) →+* K)
    {x : AlgebraicClosure (ZMod 2)} (hx : x ≠ 0) : ‖f x‖ = 1 := by
  let E := IntermediateField.adjoin (ZMod 2) ({x} : Set _)
  have : FiniteDimensional (ZMod 2) E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : Finite E := Module.finite_of_finite (ZMod 2)
  let : Fintype E := Fintype.ofFinite _
  let z : E := ⟨x,IntermediateField.mem_adjoin_simple_self _ _⟩
  have hz : z ≠ 0 := fun h => hx (congrArg (fun t : E => (t : AlgebraicClosure (ZMod 2))) h)
  exact finite_unit (f.comp E.val.toRingHom) z hz

variable [IsAlgClosed K] [CharP K 2]

theorem test_unit (ha : ‖a‖ = 1) (hm : 0 < m)
    (hw : ∃ P : (AlgebraicClosure (ZMod 2))[X],
      Allowed P 1 m ∧ testValue (rev m P) W l ≠ 0) :
    ∃ F : K[X], Allowed F a m ∧ Cap (F:PowerSeries K) 1 ∧ ‖testValue (rev m F) W l‖ = 1 := by
  let := ZMod.algebra K 2
  let f : AlgebraicClosure (ZMod 2) →+* K :=
    (IsAlgClosed.lift (R:=ZMod 2) (S:=AlgebraicClosure (ZMod 2)) (M:=K)).toRingHom
  obtain ⟨P,hp,ht⟩ := hw
  have hn := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  have hd : (P.map f).natDegree = m := by rw [Polynomial.natDegree_map,hp.degree]
  refine ⟨Polynomial.C a * P.map f,⟨(Polynomial.natDegree_C_mul hn).trans hd,?_,?_⟩,?_,?_⟩
  · rw [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,Polynomial.leadingCoeff_map,
      hp.lead,map_one,mul_one]
  · intro j hj hj'
    rw [Polynomial.coeff_C_mul,Polynomial.coeff_map,hp.gap _ hj hj',map_zero,mul_zero]
  · intro j
    rw [Polynomial.coeff_coe,Polynomial.coeff_C_mul,Polynomial.coeff_map,norm_mul,ha,one_mul]
    by_cases h : P.coeff j = 0
    · rw [h,map_zero,norm_zero];exact zero_le_one
    exact (prime_closure_unit f h).le
  have he : rev m (Polynomial.C a * P.map f) = C a * rev m (P.map f) := by
    rw [rev,Polynomial.reflect_C_mul,Polynomial.coe_mul,Polynomial.coe_C,rev]
  rw [he,test_scale hn (rev_ne hd hm),test_map_rev,test_map f (rev_ne hp.degree hm),
    norm_mul,norm_mul,norm_pow,norm_pow,norm_inv,ha,one_pow,inv_one,one_pow,one_mul,one_mul]
  exact prime_closure_unit f ht

theorem S_unit (ha : ‖a‖ = 1) (hm : 44 ≤ m) (he : 2 ∣ m) :
    ∃ F : K[X], Allowed F a m ∧ Cap (F:PowerSeries K) 1 ∧ ‖S (rev m F) m‖ = 1 :=
  test_unit (W:=m-1) (l:=2) ha (by omega) (S_nonzero one_ne_zero hm he)

theorem P_unit (ha : ‖a‖ = 1) (hm : 44 ≤ m) :
    ∃ F : K[X], Allowed F a m ∧ Cap (F:PowerSeries K) 1 ∧ ‖P (rev m F) m‖ = 1 := by
  have hw : ∃ Q : (AlgebraicClosure (ZMod 2))[X], Allowed Q 1 m ∧
      testValue (rev m Q) (2*m-1) 1 ≠ 0 := by
    simpa only [testValue,pow_one,P] using P_nonzero (K:=AlgebraicClosure (ZMod 2)) one_ne_zero hm
  simpa only [testValue,pow_one,P] using test_unit ha (by omega) hw

theorem jump_unit (ha : ‖a‖ = 1) (hm : 0 < m) (he : 2 ∣ m)
    (hi : 0 < i) (his : i < s) (hu : 2^u ∣ m) (hs : 10^5*s^2 < 2^u) :
    ∃ F : K[X], Allowed F a m ∧ Cap (F:PowerSeries K) 1 ∧
      ‖Tcoeff (rev m F) m (jump m i) i‖ = 1 := by
  simp only [Tcoeff_eq,ite_eq_left (weight_jump hm hi)]
  exact test_unit (W:=weight m (jump m i) i) (l:=2*i+2) ha hm (by
    simpa only [testValue,weight,Tcoeff_eq,ite_eq_left (weight_jump hm hi)] using
      jump_nonzero (K:=AlgebraicClosure (ZMod 2)) one_ne_zero hm he hi his hu hs)

end CP20.Tate
