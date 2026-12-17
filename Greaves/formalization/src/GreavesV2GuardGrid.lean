import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open Finset Set
namespace GreavesV2

/-- Order the complete bipartite grid by diagonals, with a cyclic shift
after each block of N labels. No partial last block needs distinct vertex
counts to be estimated by asymptotics. -/
def guardGrid {N M : ℕ} (hN : 0 < N) (i : Fin M) : Fin N × Fin N :=
  (⟨i.val % N, Nat.mod_lt _ hN⟩, ⟨(i.val % N + i.val / N) % N, Nat.mod_lt _ hN⟩)

private lemma nat_eq_of_div_eq_mod_eq {x y N : ℕ}
    (hd : x/N = y/N) (hm : x%N = y%N) : x = y := by
  calc
    x = x%N + N*(x/N) := (Nat.mod_add_div _ _).symm
    _ = y%N + N*(y/N) := by rw [hd,hm]
    _ = y := Nat.mod_add_div _ _

lemma guardGrid_left_inj_on_block {N M : ℕ} {hN : 0 < N} {i j : Fin M}
    (hq : i.val/N = j.val/N) (he : (guardGrid hN i).1 = (guardGrid hN j).1) : i = j :=
  Fin.ext (nat_eq_of_div_eq_mod_eq hq (congrArg Fin.val he))

lemma guardGrid_right_inj_on_block {N M : ℕ} {hN : 0 < N} {i j : Fin M}
    (hq : i.val/N = j.val/N) (he : (guardGrid hN i).2 = (guardGrid hN j).2) : i = j := by
  have hm : i.val % N + j.val/N ≡ j.val % N + j.val/N [MOD N] := by
    have h := congrArg Fin.val he
    change i.val % N + i.val/N ≡ j.val % N + j.val/N [MOD N] at h
    rwa [hq] at h
  have hr := Nat.ModEq.add_right_cancel' _ hm
  rw [Nat.ModEq, Nat.mod_mod, Nat.mod_mod] at hr
  exact Fin.ext (nat_eq_of_div_eq_mod_eq hq hr)

lemma guardGrid_pair_inj_on_superblock {N M : ℕ} {hN : 0 < N} {i j : Fin M}
    (hq : i.val/N^2 = j.val/N^2) (he : guardGrid hN i = guardGrid hN j) : i = j := by
  have hr : i.val%N = j.val%N := congrArg (Fin.val ∘ Prod.fst) he
  have hs : i.val%N + i.val/N ≡ j.val%N + j.val/N [MOD N] :=
    congrArg (Fin.val ∘ Prod.snd) he
  rw [hr] at hs
  have hmod := Nat.ModEq.add_left_cancel' _ hs
  have hdiv : (i.val/N)/N = (j.val/N)/N := by simpa [Nat.div_div_eq_div_mul, pow_two] using hq
  exact Fin.ext (nat_eq_of_div_eq_mod_eq (nat_eq_of_div_eq_mod_eq hdiv hmod) hr)

theorem card_fiber_le_of_block {M B : ℕ} {T : Finset (Fin M)}
    (h : ∀ ⦃i j : Fin M⦄, i ∈ T → j ∈ T → i.val/B = j.val/B → i = j) :
    T.card ≤ M/B+1 := by
  rw [← card_range (M/B+1)]
  apply card_le_card_of_injOn (fun i : Fin M => i.val/B)
  · intro i _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))
  · intro i hi j hj hab
    exact h hi hj hab

theorem guardGrid_left_load {N M : ℕ} (hN : 0 < N) (x : Fin N) :
    ((univ : Finset (Fin M)).filter (fun i => (guardGrid hN i).1 = x)).card ≤ M/N+1 :=
  card_fiber_le_of_block fun ⦃_i _j⦄ hi hj hq =>
    guardGrid_left_inj_on_block hq ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem guardGrid_right_load {N M : ℕ} (hN : 0 < N) (x : Fin N) :
    ((univ : Finset (Fin M)).filter (fun i => (guardGrid hN i).2 = x)).card ≤ M/N+1 :=
  card_fiber_le_of_block fun ⦃_i _j⦄ hi hj hq =>
    guardGrid_right_inj_on_block hq ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem guardGrid_pair_load {N M : ℕ} (hN : 0 < N) (x : Fin N × Fin N) :
    ((univ : Finset (Fin M)).filter (fun i => guardGrid hN i = x)).card ≤ M/N^2+1 :=
  card_fiber_le_of_block fun ⦃_i _j⦄ hi hj hq =>
    guardGrid_pair_inj_on_superblock hq ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

def assignGuard {N M : ℕ} (hN : 0 < N) (a b : Fin N ↪ ℕ) (i : Fin M) : ℕ × ℕ :=
  (a (guardGrid hN i).1, b (guardGrid hN i).2)

theorem assignGuard_vertex_load {N M : ℕ} (hN : 0 < N) (a b : Fin N ↪ ℕ)
    (hab : ∀ x y, a x ≠ b y) (p : ℕ) :
    ((univ : Finset (Fin M)).filter
      (fun i => (assignGuard hN a b i).1 = p ∨ (assignGuard hN a b i).2 = p)).card ≤ M/N+1 := by
  classical
  apply card_fiber_le_of_block
  intro i j hi hj hq
  rcases (mem_filter.mp hi).2 with hi | hi <;> rcases (mem_filter.mp hj).2 with hj | hj
  · exact guardGrid_left_inj_on_block hq (a.injective (hi.trans hj.symm))
  · exact False.elim (hab _ _ (hi.trans hj.symm))
  · exact False.elim (hab _ _ (hj.trans hi.symm))
  · exact guardGrid_right_inj_on_block hq (b.injective (hi.trans hj.symm))

lemma prime_disjoint_product_injective {N : ℕ} (a b : Fin N ↪ ℕ)
    (ha : ∀ i, (a i).Prime) (hb : ∀ i, (b i).Prime) (hab : ∀ x y, a x ≠ b y) :
    Function.Injective (fun x : Fin N × Fin N => a x.1 * b x.2) := by
  intro i j h
  change a i.1 * b i.2 = a j.1 * b j.2 at h
  have hdiv : a i.1 ∣ a j.1 * b j.2 := h ▸ dvd_mul_right (a i.1) (b i.2)
  have he : a i.1 = a j.1 := by
    rcases (ha i.1).dvd_mul.mp hdiv with h₁ | h₂
    · exact (Nat.prime_dvd_prime_iff_eq (ha _) (ha _)).mp h₁
    · exact False.elim (hab _ _ ((Nat.prime_dvd_prime_iff_eq (ha _) (hb _)).mp h₂))
  refine Prod.ext (a.injective he) (b.injective ?_)
  rw [he] at h
  exact Nat.eq_of_mul_eq_mul_left (ha j.1).pos h

/-- Guard-pair loads are stated in the product form used by divisor recursion.
Disjoint prime banks make the unordered numeric product label unique. -/
theorem assignGuard_product_load {N M : ℕ} (hN : 0 < N) (a b : Fin N ↪ ℕ)
    (ha : ∀ i, (a i).Prime) (hb : ∀ i, (b i).Prime)
    (hab : ∀ x y, a x ≠ b y) (p : ℕ) :
    ((univ : Finset (Fin M)).filter
      (fun i => (assignGuard hN a b i).1 * (assignGuard hN a b i).2 = p)).card ≤ M/N^2+1 := by
  apply card_fiber_le_of_block
  intro i j hi hj hq
  have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  exact guardGrid_pair_inj_on_superblock hq (prime_disjoint_product_injective a b ha hb hab he)

#print axioms guardGrid_left_load
#print axioms guardGrid_right_load
#print axioms guardGrid_pair_load
#print axioms assignGuard_vertex_load
#print axioms assignGuard_product_load
end GreavesV2

#print axioms GreavesV2.nat_eq_of_div_eq_mod_eq
