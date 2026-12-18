import CP20.LabelMean

/-!
# Specialization degrees, admissibility and prime tuples

For n larger than the heights of the nonleading coefficients the
specialization has the exact degree d n + a and leading coefficient
lc(A) γ^d. A prime specialization of degree larger than deg S is
automatically coprime to S.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Classes
open Divisor
variable {K ι : Type} [Field K]

theorem degree_eval {Q : K[X][X]} {Y : K[X]} (hd : 0 < Q.natDegree)
    (hn : 0 < Y.natDegree) (h : ∀ i < Q.natDegree, (Q.coeff i).natDegree < Y.natDegree) :
    (Q.eval Y).natDegree = Q.natDegree*Y.natDegree + Q.leadingCoeff.natDegree ∧
    (Q.eval Y).leadingCoeff = Q.leadingCoeff.leadingCoeff * Y.leadingCoeff^Q.natDegree := by
  have hq : Q ≠ 0 := fun he => by rw [he,natDegree_zero] at hd;omega
  have hy : Y ≠ 0 := fun he => by rw [he,natDegree_zero] at hn;omega
  have hp : 0 < Q.natDegree*Y.natDegree := Nat.mul_pos hd hn
  have hl : (∑ i ∈ Finset.range Q.natDegree, Q.coeff i * Y^i).natDegree ≤
      Q.natDegree*Y.natDegree-1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have hh := Finset.mem_range.mp hi
    have hi' := h i hh
    have hb := Nat.mul_le_mul_right Y.natDegree hh
    rw [Nat.succ_mul] at hb
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow];omega
  have he : (Q.leadingCoeff * Y^Q.natDegree).natDegree =
      Q.natDegree*Y.natDegree + Q.leadingCoeff.natDegree := by
    rw [natDegree_mul (leadingCoeff_ne_zero.mpr hq) (pow_ne_zero _ hy),natDegree_pow,add_comm]
  have hlt : (∑ i ∈ Finset.range Q.natDegree, Q.coeff i * Y^i).natDegree <
      (Q.leadingCoeff * Y^Q.natDegree).natDegree := by omega
  rw [eval_eq_sum_range,Finset.sum_range_succ,coeff_natDegree,
    natDegree_add_eq_right_of_natDegree_lt hlt,he,leadingCoeff_add_of_degree_lt (degree_lt_degree hlt),
    leadingCoeff_mul,leadingCoeff_pow]
  exact ⟨rfl,rfl⟩

variable [Fintype ι]

theorem prime_admissible {Q : ι → K[X][X]} {S Y : K[X]} (hs : S ≠ 0)
    (hd : ∀ i, 0 < (Q i).natDegree) (hn : S.natDegree < Y.natDegree)
    (h : ∀ i, ∀ j < (Q i).natDegree, ((Q i).coeff j).natDegree < Y.natDegree)
    (hp : ∀ i, Irreducible ((Q i).eval Y)) :
    IsCoprime S ((∏ i, Q i).eval Y) := by
  rw [eval_prod]
  refine IsCoprime.prod_right fun i _ => IsCoprime.symm ((hp i).coprime_iff_not_dvd.mpr ?_)
  intro hh
  have he := (degree_eval (hd i) (by omega) (h i)).1
  have hi := natDegree_le_of_dvd hh hs
  have hl : Y.natDegree ≤ (Q i).natDegree*Y.natDegree :=
    Nat.le_mul_of_pos_left _ (hd i)
  omega

variable [Fintype K]

theorem full_shell {F : K[X]} (hf : F ≠ 0) :
    progression F 1 F.natDegree = prescribed F.leadingCoeff F.natDegree := by
  have hg := leadingCoeff_ne_zero.mpr hf
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro Y hy
    obtain ⟨hd,hl⟩ := degree_and_lead hf one_ne_zero (by simp) hy
    exact (mem_prescribed hg).mpr ⟨hl,hd⟩
  · rw [card_progression _ one_ne_zero,card_prescribed hg]

theorem prime_input {Q : ι → K[X][X]} {F S Y : K[X]} (hs : S.Monic)
    (hd : ∀ i, 0 < (Q i).natDegree) (hn : S.natDegree < F.natDegree)
    (h : ∀ i, ∀ j < (Q i).natDegree, ((Q i).coeff j).natDegree < F.natDegree)
    (hy : Y ∈ prescribed F.leadingCoeff F.natDegree) (hp : ∀ i, Irreducible ((Q i).eval Y)) :
    Y ∈ inputs (∏ i, Q i) F 1 S F.natDegree := by
  have hf : F ≠ 0 := fun he => by rw [he,natDegree_zero] at hn;omega
  have he := ((mem_prescribed (leadingCoeff_ne_zero.mpr hf)).mp hy).2
  rw [inputs,full_shell hf,Finset.mem_filter,one_mul]
  exact ⟨hy,prime_admissible hs.ne_zero hd (by rwa [he]) (by rw [he];exact h) hp⟩

end CP20.Classes
