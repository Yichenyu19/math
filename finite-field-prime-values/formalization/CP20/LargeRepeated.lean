import CP20.LargeShape

/-!
# Large rational repeated primes, including wild multiplicity

For P² dividing the specialization, keep the exact multiplicity e.
When p divides e, use the entire p-expanded factor P^e as a single
factor with exponent one, not P with vanishing differential. Its
cofactor remains coprime and its degree is at least D.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Separation
open Classes
variable {K : Type} [Field K] [Fintype K] {D N A : ℕ} {Q : K[X][X]} {F S Y : K[X]}

def LargeRepeated (Q : K[X][X]) (S : K[X]) (D : ℕ) (Y : K[X]) : Prop :=
  ∃ P : K[X], P.Monic ∧ Irreducible P ∧ D ≤ 2*P.natDegree ∧ P^2 ∣ Q.eval Y ∧
    IsCoprime P ((derivative Q).eval Y * S)

omit [Fintype K] in
theorem repeated_shape (p : ℕ) [Fact p.Prime] [CharP K p] (hD : 0 < D)
    (hc : 2*N ≤ A*D) (hQ : Q.eval Y ≠ 0) (hd : (Q.eval Y).natDegree ≤ N)
    (h : LargeRepeated Q S D Y) :
    ∃ J ≤ N, ∃ k ∈ ({1,p} : Finset ℕ), ∃ e ≤ A, Shape Q S D J (N+1) k e Y := by
  obtain ⟨P,hm,hi,hl,hdv,hb⟩ := h
  let e := multiplicity P (Q.eval Y)
  have hf := FiniteMultiplicity.of_not_isUnit hi.not_isUnit hQ
  have he : 2 ≤ e := hf.le_multiplicity_of_pow_dvd hdv
  obtain ⟨V,heq,hv⟩ := hf.exists_eq_pow_mul_and_not_dvd
  change Q.eval Y = P^e * V at heq
  have hpe : e * P.natDegree ≤ N := by
    rw [← natDegree_pow]
    exact (natDegree_le_of_dvd ⟨V,heq⟩ hQ).trans hd
  have hvl : V.degree < ((N+1:ℕ) : WithBot ℕ) := by
    have hv' : V ∣ Q.eval Y := by rw [heq];exact dvd_mul_left _ _
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le ((natDegree_le_of_dvd hv' hQ).trans hd))
  have ha : e ≤ A := by
    refine Nat.le_of_mul_le_mul_right (?_ : e*D ≤ A*D) hD
    calc
      _ ≤ e * (2*P.natDegree) := Nat.mul_le_mul_left e hl
      _ = 2 * (e*P.natDegree) := by ring
      _ ≤ 2*N := Nat.mul_le_mul_left 2 hpe
      _ ≤ _ := hc
  have hv' := hi.coprime_iff_not_dvd.mpr hv
  by_cases hz : (e:K) = 0
  · have hp := (Fact.out : p.Prime)
    let M := contract p (P^e)
    have hx : expand K p M = P^e := expand_contract p
      (by rw [derivative_pow,hz,map_zero,zero_mul,zero_mul]) hp.ne_zero
    have hm' : M.Monic := by
      unfold Monic
      rw [← leadingCoeff_expand hp.pos,hx]
      exact hm.pow _
    have hj : M.natDegree*p = e*P.natDegree := by rw [← natDegree_expand,hx,natDegree_pow]
    have hj' := (Nat.le_mul_of_pos_right M.natDegree hp.pos).trans (hj.le.trans hpe)
    have hd' : D ≤ M.natDegree*p := hj.symm ▸ hl.trans (Nat.mul_le_mul_right _ he)
    refine ⟨M.natDegree,hj',p,by simp,1,by omega,Or.inr
      ⟨hp.one_lt,CharP.cast_eq_zero K p,rfl,hd'⟩,M,V,hm',rfl,hvl,?_,?_,?_⟩
    · rw [hx,pow_one,heq]
    · rw [hx];exact hv'.pow_left
    · rw [hx];exact hb.pow_left
  · have hj := (Nat.le_mul_of_pos_left P.natDegree (by omega : 0 < e)).trans hpe
    refine ⟨P.natDegree,hj,1,by simp,e,ha,Or.inl ⟨rfl,he,hz,hl⟩,P,V,hm,rfl,hvl,?_,?_,?_⟩
    · rwa [expand_one]
    · rwa [expand_one]
    · rwa [expand_one]

theorem finite_cover {α β : Type} [DecidableEq α] (Z : Finset α) (I : Finset β)
    (C : β → α → Prop) [∀ i, DecidablePred (C i)] {B : ℕ}
    (h : ∀ z ∈ Z, ∃ i ∈ I, C i z)
    (hb : ∀ i ∈ I, (Z.filter (C i)).card ≤ B) : Z.card ≤ I.card*B := by
  have hs : Z ⊆ I.biUnion (fun i => Z.filter (C i)) := by
    intro z hz
    obtain ⟨i,hi,he⟩ := h z hz
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hz,he⟩⟩
  exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_card_nsmul I _ _ hb))

def largeCost (D N A d : ℕ) := (N+1)*(2*(A+1)) * incidenceCost (D+(N+(N+1))) (max (d-1) A)

theorem large_bound (p : ℕ) [Fact p.Prime] [CharP K p] (hD : 0 < D)
    (hc : 2*N ≤ A*D) (Z : Finset K[X]) (hz : ∀ Y ∈ Z, Y ∈ progression F S D)
    (hQ : ∀ Y ∈ Z, Q.eval Y ≠ 0) (hd : ∀ Y ∈ Z, (Q.eval Y).natDegree ≤ N)
    (h : ∀ Y ∈ Z, LargeRepeated Q S D Y) :
    Z.card ≤ largeCost D N A Q.natDegree * Fintype.card K ^ ((D+1)/2) := by
  let I := Finset.range (N+1) ×ˢ (({1,p} : Finset ℕ) ×ˢ Finset.range (A+1))
  have hi : I.card = (N+1)*(2*(A+1)) := by
    have hp := (Fact.out : p.Prime).one_lt
    simp [I,show 1 ≠ p from hp.ne]
  rw [largeCost,← hi,mul_assoc]
  refine finite_cover Z I (fun i => Shape Q S D i.1 (N+1) i.2.1 i.2.2) ?_ ?_
  · intro Y hy
    obtain ⟨j,hj,k,hk,e,he,hh⟩ := repeated_shape p hD hc (hQ Y hy) (hd Y hy) (h Y hy)
    exact ⟨(j,k,e),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      Finset.mem_product.mpr ⟨hk,Finset.mem_range.mpr (Nat.lt_succ_of_le he)⟩⟩,hh⟩
  · rintro ⟨j,k,e⟩ he
    have hj := Finset.mem_range.mp (Finset.mem_product.mp he).1
    have het := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp he).2).2
    change j < N+1 at hj
    change e < A+1 at het
    refine (shape_bound (Q:=Q) (J:=j) (R:=N+1) (k:=k) (e:=e) _
      (fun Y hy => hz Y (Finset.mem_filter.mp hy).1)
      (fun _ hy => (Finset.mem_filter.mp hy).2)).trans ?_
    exact Nat.mul_le_mul_right _ (incidenceCost_mono (by omega) (max_le_max le_rfl (by omega)))

end CP20.Separation
