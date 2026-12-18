import CP20.Specialization

/-!
# Zero signs, class means, and exact exclusions

Even before squarefreeness has been established, the sum of the
parity weights for actual Möbius values is nonnegative. Indeed the
nonzero terms form the subspace supported away from the zero signs.
This observation avoids a squarefreeness premise in the exact-zero
argument; it does not supply the class-constancy theorem.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Parity
variable {K ι : Type} [Field K] [Fintype ι]

def supported (R : Submodule B (ι → B)) (μ : ι → ℤ) : Submodule B (ι → B) where
  carrier := {x | x ∈ R ∧ ∀ i, μ i = 0 → x i = 0}
  zero_mem' := ⟨R.zero_mem,fun _ _ => rfl⟩
  add_mem' := fun hx hy => ⟨R.add_mem hx.1 hy.1,fun i hi => by
    rw [Pi.add_apply,hx.2 i hi,hy.2 i hi,zero_add]⟩
  smul_mem' := fun r _ hx => ⟨R.smul_mem r hx.1,fun i hi => by
    rw [Pi.smul_apply,hx.2 i hi,smul_zero]⟩

theorem correction_univ (R : Submodule B (ι → B)) (μ : ι → ℤ) :
    correction R μ = ∑ x : R, weight μ x.val := by
  rw [correction,← List.sum_toFinset _ (vectors_nodup R),vectors,Finset.toList_toFinset]

theorem correction_supported (R : Submodule B (ι → B)) (μ : ι → ℤ) :
    correction R μ = correction (supported R μ) μ := by
  rw [correction_univ,correction_univ]
  symm
  refine Finset.sum_bij_ne_zero
    (fun x _ _ => (⟨x.val,x.property.1⟩ : R)) (fun _ _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ _ => rfl)
  · exact fun _ _ _ _ _ _ he => Subtype.ext (congrArg (fun u : R => u.val) he)
  · intro x _ hx
    have h : x.val ∈ supported R μ := by
      refine ⟨x.property,fun i hi => ?_⟩
      rcases bit (x.val i) with h|h
      · exact h
      · exact False.elim (hx (by rw [weight,epsilon,Finset.prod_eq_zero (mem_supp.mpr h) hi,mul_zero]))
    exact ⟨⟨x.val,h⟩,Finset.mem_univ _,hx,rfl⟩

theorem mobius_nonneg (R : Submodule B (ι → B)) (P : ι → K[X]) :
    0 ≤ correction R (fun i => mobius (P i)) := by
  rw [correction_supported]
  refine correction_nonneg fun x hx i hi => mobius_sq (by
    by_contra h
    exact zero_ne_one ((hx.2 i (mobius_of_not_squarefree h)).symm.trans (mem_supp.mp hi)))

end CP20.Parity

namespace CP20.Classes
open Parity Divisor
variable {K ι : Type} [Field K] [Fintype K] [Fintype ι]

def signs (Q : ι → K[X][X]) (Y : K[X]) (i : ι) := mobius ((Q i).eval Y)

def classSigns (Q : ι → K[X][X]) {F S : K[X]} {D b : ℕ}
    (a : Data (∏ i, Q i) F S D b) : ι → ℤ := signs Q (representative a)

def ConstantSigns (R : Submodule B (ι → B)) (Q : ι → K[X][X]) (F S : K[X]) (D b : ℕ) : Prop :=
  ∀ Y ∈ inputs (∏ i, Q i) F 1 S D, ∀ Z ∈ inputs (∏ i, Q i) F 1 S D,
    label 1 S D b Y = label 1 S D b Z →
    ∀ x ∈ R, epsilon (signs Q Y) x = epsilon (signs Q Z) x

def jointMean (R : Submodule B (ι → B)) (Q : ι → K[X][X]) (F S : K[X]) (D b : ℕ) : ℚ :=
  classMean R (classSigns Q (F:=F) (S:=S) (D:=D) (b:=b))

theorem jointMean_invariant {R : Submodule B (ι → B)} {Q : ι → K[X][X]}
    {F S T : K[X]} {D b m : ℕ}
    (hq : ∀ i, (Q i).IsPrimitive) (hl : (∑ i, (Q i).natDegree) < Fintype.card K)
    (hs : S.Monic) (ht : T.Monic) (hw : b+m+(S*T).natDegree ≤ D)
    (hc : ConstantSigns R Q F S D b) :
    jointMean R Q F (S*T) D (b+m) = jointMean R Q F S D b := by
  refine mean_invariant (product_primitive hq _) ((natDegree_prod_le _ Q).trans_lt hl)
    hs ht hw ?_
  intro z
  exact hc _ (forget_inputs (representative_spec z).1) _ (representative_spec (project z)).1
    (representative_spec (project z)).2.symm

/-- The exact-zero clause of Theorem 1.2 given relation constancy.
No upper bound for the prime tuple count, asymptotic, or separate
squarefreeness assumption is used. -/
theorem zero_exact {R : Submodule B (ι → B)} {Q : ι → K[X][X]}
    {F S : K[X]} {b : ℕ} (hs : S.Monic) (hd : ∀ i, 0 < (Q i).natDegree)
    (hn : S.natDegree < F.natDegree)
    (h : ∀ i, ∀ j < (Q i).natDegree, ((Q i).coeff j).natDegree < F.natDegree)
    (hc : ConstantSigns R Q F S F.natDegree b) (hz : jointMean R Q F S F.natDegree b = 0) :
    ¬ ∃ Y ∈ prescribed F.leadingCoeff F.natDegree, ∀ i, Irreducible ((Q i).eval Y) := by
  rintro ⟨Y,hy,hp⟩
  have hi := prime_input hs hd hn h hy hp
  let a : Data (∏ i, Q i) F S F.natDegree b :=
    ⟨_,Finset.mem_image.mpr ⟨Y,hi,rfl⟩⟩
  have ha : Nonempty (Data (∏ i, Q i) F S F.natDegree b) := ⟨a⟩
  have hpos : ∀ z : Data (∏ i, Q i) F S F.natDegree b, 0 ≤ correction R (classSigns Q z) :=
    fun z => mobius_nonneg R (fun i => (Q i).eval (representative z))
  have hnz : (Fintype.card (Data (∏ i, Q i) F S F.natDegree b) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [jointMean,classMean,div_eq_zero_iff,or_iff_left hnz,Int.cast_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hpos z)] at hz
  have hzero := hz a (Finset.mem_univ _)
  have he := hc _ (representative_spec a).1 Y hi (representative_spec a).2
  change correction R (signs Q (representative a)) = 0 at hzero
  rw [correction_congr he] at hzero
  change correction R (fun i => mobius ((Q i).eval Y)) = 0 at hzero
  rw [correction_of_prime R (fun i => (Q i).eval Y) hp] at hzero
  exact (pow_ne_zero _ (show (2:ℤ) ≠ 0 by decide)) hzero

end CP20.Classes
