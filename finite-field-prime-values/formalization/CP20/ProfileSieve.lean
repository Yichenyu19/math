import CP20.Corners
import CP20.Monics

/-!
# Opening simultaneous short divisor conditions

For the divisor profile the finite sum is regrouped by the monic
divisors themselves. Counting pairs in the opposite order costs at most
2^(sum of the degrees), without assuming coprimality of the divisors.
-/

noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid
namespace CP20.Divisor
variable {K ι : Type} [Field K]

theorem factors_card_le {Y : K[X]} (hY : Y.Monic) :
    (normalizedFactors Y).card ≤ Y.natDegree := by
  have hf : ∀ P ∈ normalizedFactors Y, P.Monic ∧ 0 < P.natDegree := by
    intro P hp
    obtain ⟨hi,hm,_⟩ := (Polynomial.mem_normalizedFactors_iff hY.ne_zero).mp hp
    exact ⟨hm,Nat.pos_of_ne_zero fun h => hi.not_isUnit (by
      rw [hm.natDegree_eq_zero.mp h];exact isUnit_one)⟩
  have he : (normalizedFactors Y).prod.natDegree =
      ((normalizedFactors Y).map natDegree).sum :=
    natDegree_multiset_prod_of_monic _ (fun _ h => (hf _ h).1)
  rw [factor_identity hY] at he
  rw [he]
  generalize normalizedFactors Y = S at hf ⊢
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons P S ih =>
    have h1 := (hf P (Multiset.mem_cons_self _ _)).2
    have h2 := ih (fun Q h => hf Q (Multiset.mem_cons_of_mem h))
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons]
    omega

theorem divisors_card_le {Y : K[X]} (hY : Y.Monic) :
    (divisors Y).card ≤ 2 ^ Y.natDegree := by
  unfold divisors
  refine (Finset.card_image_le.trans (Multiset.toFinset_card_le _)).trans ?_
  rw [Multiset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) (factors_card_le hY)

variable [Fintype ι]

def dividesAll (Y M : ι → K[X]) : Prop := ∀ i, M i ∣ Y i

theorem mubound (M : ι → K[X]) : |∏ i, mobius (M i)| ≤ 1 := by
  by_cases h : ∀ i, Squarefree (M i)
  · have e : (∏ i, mobius (M i))^2 = 1 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ => mobius_sq (h i)
    rcases sq_eq_one_iff.mp e with h'|h' <;> simp [h']
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (mobius_of_not_squarefree hi)]
    simp

variable [Fintype K]

def choices (K : Type) [Field K] [Fintype K] (t : ι → ℕ) : Finset (ι → K[X]) :=
  Fintype.piFinset (fun i => monics K (t i))

theorem choice_props {M : ι → K[X]} {t : ι → ℕ} (hm : M ∈ choices K t) :
    (∏ i, M i).Monic ∧ (∏ i, M i).natDegree = ∑ i, t i := by
  have hh : ∀ i, (M i).Monic ∧ (M i).natDegree = t i :=
    fun i => mem_monics.mp (Fintype.mem_piFinset.mp hm i)
  have h : ∀ i ∈ (Finset.univ:Finset ι), (M i).Monic := fun i _ => (hh i).1
  exact ⟨monic_prod_of_monic _ _ h,(natDegree_prod_of_monic _ _ h).trans
    (Finset.sum_congr rfl fun i _ => (hh i).2)⟩

theorem choices_count {Y : ι → K[X]} (hY : ∀ i, (Y i).Monic) (t : ι → ℕ) :
    ((choices K t).filter (dividesAll Y)).card ≤ 2 ^ ∑ i, (Y i).natDegree := by
  have hsub : (choices K t).filter (dividesAll Y) ⊆
      Fintype.piFinset (fun i => divisors (Y i)) := by
    intro M hm
    obtain ⟨hM,hd⟩ := Finset.mem_filter.mp hm
    exact Fintype.mem_piFinset.mpr fun i =>
      (mem_divisors (hY i)).mpr ⟨(mem_monics.mp (Fintype.mem_piFinset.mp hM i)).1,hd i⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => divisors_card_le (hY i)

theorem profile_expand {Y : ι → K[X]} (hY : ∀ i, (Y i).Monic) (t : ι → ℕ) :
    profileB Y t = ∑ M ∈ choices K t, if dividesAll Y M then ∏ i, mobius (M i) else 0 := by
  unfold profileB choices
  simp_rw [fun i => B_monic_filter (hY i) (t i)]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases h : dividesAll Y M
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl fun i _ => ite_eq_left (h i)
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem open_sieve {α : Type} (C : Finset α) (Y : α → ι → K[X])
    (hY : ∀ x ∈ C, ∀ i, (Y x i).Monic) (t : ι → ℕ) (f : α → ℤ) :
    ∑ x ∈ C, f x * profileB (Y x) t =
      ∑ M ∈ choices K t, (∑ x ∈ C with dividesAll (Y x) M, f x) * ∏ i, mobius (M i) := by
  calc
    _ = ∑ x ∈ C, ∑ M ∈ choices K t, if dividesAll (Y x) M then
        f x * (∏ i, mobius (M i)) else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [profile_expand (hY x hx),Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp [mul_ite]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun M _ => by rw [Finset.sum_mul,Finset.sum_filter]

theorem count_incidence {α : Type} (C : Finset α) (Y : α → ι → K[X])
    (hY : ∀ x ∈ C, ∀ i, (Y x i).Monic) (t : ι → ℕ) {N : ℕ}
    (hn : ∀ x ∈ C, (∑ i, (Y x i).natDegree) ≤ N) :
    (∑ M ∈ choices K t, (C.filter fun x => dividesAll (Y x) M).card) ≤ C.card * 2^N := by
  have he : (∑ M ∈ choices K t, (C.filter fun x => dividesAll (Y x) M).card) =
      ∑ x ∈ C, ((choices K t).filter (dividesAll (Y x))).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [he,← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx =>
    (choices_count (hY x hx) t).trans (Nat.pow_le_pow_right (by decide) (hn x hx))

end CP20.Divisor
