import GreavesCanonicalScaleBounds
import GreavesCanonicalLabelPlans
import GreavesRawBridge

/-! Numerical and structural support certificates for the genuinely
new rows, independent of their arbitrary looking label arrangement. -/
noncomputable section
namespace GreavesFinite
open Finset GreavesReserves GreavesLabels GreavesBridge
open scoped BigOperators

theorem actual_label_product_shape {X : ℕ} {t : ℝ}
    (A : Finset ↥(actualRoughPrimes X t)) :
    let n := rowProduct (primeAlphabet (actualRoughPrimes X t)) A
    0 < n ∧ Rough (actualRoughPrimes X t) n ∧ omega n = A.card := by
  let P := actualRoughPrimes X t
  let v := primeAlphabet P
  let Q := A.map v
  have hp : ∀ p ∈ Q, p.Prime := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_map.mp hp
    exact (mem_actualRoughPrimes.mp q.property).2.2
  have hQ : Q ⊆ P := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_map.mp hp
    exact q.property
  have he : rowProduct v A = ∏ p ∈ Q,p :=
    (prod_map _ _ (fun p : ℕ => p)).symm
  change 0 < rowProduct v A ∧ Rough P (rowProduct v A) ∧ omega (rowProduct v A) = A.card
  rw [he,show omega (∏ p ∈ Q,p) = (∏ p ∈ Q,p).primeFactors.card from rfl,Nat.primeFactors_prod hp,show Q.card = A.card from card_map _]
  refine ⟨Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)),⟨?_,by rwa [Nat.primeFactors_prod hp]⟩,rfl⟩
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp' q hq' h
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p hp') (hp q hq')).mpr h)
  · exact fun p hp' => (hp p hp').squarefree

theorem new_row_height_from_free_band (X : ℕ) (t δ : ℝ) (K : ℕ) (hX : 1 < X)
    (ht : 0 < t) (hδ : δ ≤ 2/3) (hK : 10 ≤ (K : ℝ)*t)
    (F : Finset ℕ) (hF : ∀ p ∈ F, ActualFreeBand X t p)
    (A : Finset ↥(actualRoughPrimes X t))
    (hBase : rowProduct (primeAlphabet (actualRoughPrimes X t))
      (A \ alphabetLift (actualRoughPrimes X t) F) ≤ X)
    (hKmin : K ≤ (A ∩ alphabetLift (actualRoughPrimes X t) F).card)
    (hKmax : (A ∩ alphabetLift (actualRoughPrimes X t) F).card ≤ K+1) :
    let n := rowProduct (primeAlphabet (actualRoughPrimes X t)) A
    IntervalRoughPacket ⌊(X : ℝ)^t⌋₊ X n ∧ 0 < n ∧ n ≤ X^(K+2) ∧
      rowHeight X n + 1 + 2*δ ≤ (omega n : ℝ) := by
  classical
  let P := actualRoughPrimes X t
  let v := primeAlphabet P
  let B := A \ alphabetLift P F
  let G := A ∩ alphabetLift P F
  let n := rowProduct v A
  let j := G.card
  have hj : j ≤ K+1 := hKmax
  have hjK : (K : ℝ) ≤ j := by exact_mod_cast hKmin
  obtain ⟨hn,hR,hω⟩ := actual_label_product_shape A
  have hDis : Disjoint B G := disjoint_left.mpr (fun _ hb hg =>
    (mem_sdiff.mp hb).2 (mem_inter.mp hg).2)
  have hSet : B ∪ G = A := by
    ext p
    simp only [B,G,mem_union,mem_sdiff,mem_inter]
    tauto
  have hprod : n = rowProduct v B * rowProduct v G := by
    unfold n rowProduct
    rw [← prod_union hDis,hSet]
  have hx1 : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans hx1
  have hgX : rowProduct v G ≤ X^j := by
    calc
      _ ≤ ∏ _p ∈ G,X := Finset.prod_le_prod (fun p hp => (mem_actualRoughPrimes.mp p.property).2.1)
      _ = _ := by simp [j]
  have hgR : (rowProduct v G : ℝ) ≤ (X : ℝ)^((j : ℝ)*(1-t/3)) := by
    unfold rowProduct
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _p ∈ G,((X : ℝ)^(1-t/3)) := prod_le_prod₀ (fun _ _ => by positivity) (fun p hp =>
        (hF p.val ((mem_alphabetLift P F p).mp (mem_inter.mp hp).2)).2.2)
      _ = _ := by
        rw [prod_const,← Real.rpow_natCast,← Real.rpow_mul hx0.le,mul_comm (1-t/3)]
  have hnSize : n ≤ X^(K+2) := by
    rw [hprod]
    calc
      _ ≤ X*X^j := Nat.mul_le_mul hBase hgX
      _ ≤ X^(K+2) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by omega) (by omega)
  have hnReal : (n : ℝ) ≤ (X : ℝ)^(1+(j : ℝ)*(1-t/3)) := by
    rw [hprod,Nat.cast_mul,Real.rpow_add hx0,Real.rpow_one]
    exact mul_le_mul (by exact_mod_cast hBase) hgR (by positivity) (by positivity)
  have hHeight : rowHeight X n ≤ 1+(j : ℝ)*(1-t/3) := by
    apply (Real.rpow_le_rpow_left_iff hx1).mp
    rw [rowHeight_cast_power hX hn]
    exact hnReal
  have hω' : (j : ℝ) ≤ (omega n : ℝ) := by
    have h := card_le_card (show G ⊆ A from inter_subset_left)
    exact_mod_cast (show j ≤ omega n by rw [hω]; exact h)
  have hjt := mul_le_mul_of_nonneg_right hjK ht.le
  refine ⟨(actualRough_packet_iff hn).mp hR,hn,hnSize,?_⟩
  nlinarith only [hHeight,hω',hjt,hK,hδ]

theorem originalK_height_margin (t : ℝ) (ht : 0 < t) :
    10 ≤ (⌈10/t⌉₊ : ℝ)*t := (div_le_iff₀ ht).mp (Nat.le_ceil (10/t))

end GreavesFinite
#print axioms GreavesFinite.actual_label_product_shape
#print axioms GreavesFinite.new_row_height_from_free_band
#print axioms GreavesFinite.originalK_height_margin
