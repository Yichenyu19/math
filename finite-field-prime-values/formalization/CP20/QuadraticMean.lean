import CP20.QuadraticLocal

/-!
# Corollary 2.3 on the average over actual classes

No size threshold on the binary field is needed for this discrete
identity, including positivity of the number of admissible classes.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Quadratic
open Classes Parity
attribute [local instance] binaryScalars
variable {K ι : Type} [Field K] [Fintype K] [CharP K 2] [Fintype ι]

theorem class_nonempty {F S : K[X]} {b : ℕ} (hs : S.Monic)
    (hw : b + S.natDegree ≤ F.natDegree) {c : ι → K} (hc : ∀ i, c i ≠ 0)
    (hi : Function.Injective c) :
    Nonempty (Data (∏ i, form (c i)) F S F.natDegree b) := by
  have hp : 0 < (labels (∏ i, form (c i)) F 1 S F.natDegree b).card := by
    rw [labels_card monic_one hs isCoprime_one_left hw]
    refine Nat.mul_pos (Finset.prod_pos fun P hP => ?_) (pow_pos Fintype.card_pos _)
    obtain ⟨h,hm,_⟩ := (Divisor.mem_primes hs.ne_zero).mp (Finset.mem_filter.mp hP).1
    exact Nat.sub_pos_of_lt (no_local_obstruction hc hi hm h)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hp
  exact ⟨⟨a,ha⟩⟩

omit [CharP K 2] in
theorem signs_degree {F S Y : K[X]} (hn : 0 < F.natDegree)
    {Q : K[X][X]} (hy : Y ∈ inputs Q F 1 S F.natDegree) :
    Y.natDegree = F.natDegree :=
  (degree_and_lead (show F ≠ 0 from fun he => by rw [he,natDegree_zero] at hn;omega)
    one_ne_zero (by simp) (Finset.mem_filter.mp hy).1).1

theorem class_constant {F : K[X]} (hn : 0 < F.natDegree)
    {f : ℕ} (hq : Fintype.card K = 2^f) {c : ι → K} (hc : ∀ i, c i ≠ 0)
    (S : K[X]) (b : ℕ) :
    ConstantSigns (LinearMap.ker (columns (fun i => (c i)⁻¹)))
      (fun i => form (c i)) F S F.natDegree b := by
  intro Y hy Z hz _ x hx
  have hd := (mem_ker_iff _ x).mp hx
  have hY := signs_degree hn hy
  have hZ := signs_degree hn hz
  simp only [epsilon,signs,form_eval]
  rw [products (show 0 < Y.natDegree by omega) hq hc _ hd,
    products (show 0 < Z.natDegree by omega) hq hc _ hd,hY,hZ]

variable {L : Type} [Field L] [CharP L 2] [Algebra K L]

theorem joint_correction {F S : K[X]} {b : ℕ} (hs : S.Monic)
    (hw : b + S.natDegree ≤ F.natDegree) (hn : 0 < F.natDegree)
    {f : ℕ} (hq : Fintype.card K = 2^f) {c : ι → K} (hc : ∀ i, c i ≠ 0)
    (hi : Function.Injective c) {t : L} (ht : t ≠ 0) :
    jointMean (relations (fun _ => 2) (fun i => t / (algebraMap K L (c i))))
      (fun i => form (c i)) F S F.natDegree b =
      if Odd (f * (F.natDegree/2)) ∨ InAffineHyperplane (fun i => (c i)⁻¹) then
        (2 : ℚ) ^ (Fintype.card ι -
          Module.finrank B (Submodule.span B (Set.range (fun i => (c i)⁻¹))))
      else 0 := by
  let A := Data (∏ i, form (c i)) F S F.natDegree b
  have : Nonempty A := class_nonempty hs hw hc hi
  let R := relations (fun _ => 2) (fun i => t / (algebraMap K L (c i)))
  let k : ℤ := if Odd (f * (F.natDegree/2)) ∨ InAffineHyperplane (fun i => (c i)⁻¹) then
      (2:ℤ)^(Fintype.card ι - Module.finrank B (Submodule.span B (Set.range (fun i => (c i)⁻¹))))
    else 0
  have he (a : A) : correction R (classSigns (fun i => form (c i)) a) = k := by
    have hd := signs_degree hn (representative_spec a).1
    have hh := corollary_two_three (show 0 < (representative a).natDegree by omega) hq hc ht
    rw [hd] at hh
    unfold classSigns signs
    simp only [form_eval]
    exact hh
  have hA : (Fintype.card A:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [jointMean,classMean]
  change ((∑ a : A, correction R (classSigns (fun i => form (c i)) a) : ℤ) : ℚ) /
    (Fintype.card A:ℚ) = _
  rw [Finset.sum_congr rfl (fun a _ => he a)]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,
    mul_comm,mul_div_cancel_right₀ _ hA]
  simp [k]

end CP20.Quadratic
