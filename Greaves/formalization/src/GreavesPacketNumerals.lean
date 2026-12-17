import GreavesProfileGeometry
import GreavesActualBulkLabels

/-! Move the smoothed law on genuine prime subsets to the actual
squarefree integer weights expected by the R37 forward proof. -/
noncomputable section
namespace GreavesResampling
open Finset GreavesPacketLaw GreavesFinite GreavesBulk GreavesReserves
open scoped BigOperators
set_option linter.unusedSectionVars false

def packetNumeral {Q : Finset ℕ} (U : Finset ↥Q) : ℕ := ∏ p ∈ U,p.val

def packetWeightNumeral {Q : Finset ℕ} (ν : Finset ↥Q → ℝ) (n : ℕ) : ℝ :=
  ∑ U : Finset ↥Q, if packetNumeral U = n then ν U else 0

def packetNumeralSupport {Q : Finset ℕ} (ν : Finset ↥Q → ℝ) : Finset ℕ :=
  (univ.filter (fun U : Finset ↥Q => ν U ≠ 0)).image packetNumeral

theorem packetNumeral_shape {Q : Finset ℕ} (hQ : ∀ p ∈ Q,p.Prime) (U : Finset ↥Q) :
    0 < packetNumeral U ∧ Squarefree (packetNumeral U) ∧
      (packetNumeral U).primeFactors = U.map (primeAlphabet Q) := by
  classical
  let A := U.map (primeAlphabet Q)
  have hA : ∀ p ∈ A, p.Prime := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_map.mp hp
    exact hQ q.val q.property
  have he : packetNumeral U = ∏ p ∈ A,p := by
    change (∏ p ∈ U, (primeAlphabet Q) p) = ∏ p ∈ A,p
    exact (prod_map U (primeAlphabet Q) (fun p : ℕ => p)).symm
  rw [he,Nat.primeFactors_prod hA]
  refine ⟨Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun p hp => (hA p hp).ne_zero)),?_,rfl⟩
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq h
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hA p hp) (hA q hq)).mpr h)
  · exact fun p hp => (hA p hp).squarefree

theorem packetNumeral_injective {Q : Finset ℕ} (hQ : ∀ p ∈ Q,p.Prime) :
    Function.Injective (packetNumeral (Q := Q)) := by
  intro A B he
  apply (Finset.map_inj (f := primeAlphabet Q)).mp
  rw [← (packetNumeral_shape hQ A).2.2,← (packetNumeral_shape hQ B).2.2,he]

theorem packetWeight_at_numeral {Q : Finset ℕ} (hQ : ∀ p ∈ Q,p.Prime)
    (ν : Finset ↥Q → ℝ) (U : Finset ↥Q) :
    packetWeightNumeral ν (packetNumeral U) = ν U := by
  classical
  unfold packetWeightNumeral
  rw [sum_eq_single U]
  · simp
  · intro T hT hn
    rw [ite_eq_right (fun h => hn (packetNumeral_injective hQ h))]
  · simp

theorem packetWeight_support_zero {Q : Finset ℕ} (ν : Finset ↥Q → ℝ) {n : ℕ}
    (hn : n ∉ packetNumeralSupport ν) : packetWeightNumeral ν n = 0 := by
  classical
  apply sum_eq_zero
  intro U hU
  by_cases he : packetNumeral U = n
  · have hz : ν U = 0 := by
      by_contra hh
      exact hn (mem_image.mpr ⟨U,mem_filter.mpr ⟨mem_univ _,hh⟩,he⟩)
    simp [he,hz]
  · simp [he]

theorem packetNumeral_mem_support {Q : Finset ℕ} {ν : Finset ↥Q → ℝ} {n : ℕ}
    (hn : n ∈ packetNumeralSupport ν) : ∃ U, ν U ≠ 0 ∧ packetNumeral U = n := by
  obtain ⟨U,hU,he⟩ := mem_image.mp hn
  exact ⟨U,(mem_filter.mp hU).2,he⟩

theorem packetNumeral_dvd_iff {Q : Finset ℕ} (hQ : ∀ p ∈ Q,p.Prime) (A B : Finset ↥Q) :
    packetNumeral A ∣ packetNumeral B ↔ A ⊆ B := by
  have hA := packetNumeral_shape hQ A
  have hB := packetNumeral_shape hQ B
  constructor
  · intro h p hp
    have hsub := Nat.primeFactors_mono h hB.1.ne'
    have hMem : p.val ∈ (packetNumeral A).primeFactors := by
      rw [hA.2.2]
      exact mem_map.mpr ⟨p,hp,rfl⟩
    have he := hsub hMem
    rw [hB.2.2] at he
    obtain ⟨q,hq,heq⟩ := mem_map.mp he
    exact (Subtype.ext heq : q = p) ▸ hq
  · exact fun h => Finset.prod_dvd_prod_of_subset _ _ _ h

theorem packetWeight_moment_eq {Q : Finset ℕ} (hQ : ∀ p ∈ Q,p.Prime)
    (ν : Finset ↥Q → ℝ) (d : ℕ) :
    moment (packetNumeralSupport ν) (packetWeightNumeral ν) d =
      ∑ U : Finset ↥Q, ν U * if d ∣ packetNumeral U then (1 : ℝ) else 0 := by
  classical
  unfold moment packetNumeralSupport
  rw [Finset.sum_filter]
  rw [sum_image (packetNumeral_injective hQ).injOn]
  simp only [packetWeight_at_numeral hQ]
  rw [sum_filter]
  apply sum_congr rfl
  intro U hU
  by_cases hn : ν U = 0 <;> by_cases hd : d ∣ packetNumeral U <;> simp [hn,hd]

theorem packetWeight_moment_of_packet {Q : Finset ℕ} (hQ : ∀ p ∈ Q,p.Prime)
    (ν : Finset ↥Q → ℝ) (A : Finset ↥Q) :
    moment (packetNumeralSupport ν) (packetWeightNumeral ν) (packetNumeral A) =
      ∑ U : Finset ↥Q, ν U * incidence A U := by
  rw [packetWeight_moment_eq hQ]
  simp only [packetNumeral_dvd_iff hQ,incidence]

theorem packetWeight_support_rough {Q P : Finset ℕ}
    (hQ : ∀ p ∈ Q,p.Prime) (ν : Finset ↥Q → ℝ)
    (hP : ∀ U, ν U ≠ 0 → ∀ p ∈ U,p.val ∈ P)
    (n : ℕ) (hn : n ∈ packetNumeralSupport ν) :
    0 < n ∧ Rough P n := by
  obtain ⟨U,hU,rfl⟩ := packetNumeral_mem_support hn
  obtain ⟨h0,hs,hE⟩ := packetNumeral_shape hQ U
  refine ⟨h0,hs,?_⟩
  rw [hE]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
  exact hP U hU q hq

theorem packetWeight_moment_off_rough_zero {Q P : Finset ℕ}
    (hQ : ∀ p ∈ Q,p.Prime) (ν : Finset ↥Q → ℝ)
    (hP : ∀ U, ν U ≠ 0 → ∀ p ∈ U,p.val ∈ P) {d : ℕ}
    (hd : ¬Rough P d) :
    moment (packetNumeralSupport ν) (packetWeightNumeral ν) d = 0 := by
  classical
  unfold moment
  apply sum_eq_zero
  intro n hn
  obtain ⟨hnC,hnd⟩ := mem_filter.mp hn
  have hR := (packetWeight_support_rough hQ ν hP n hnC).2
  exact False.elim <| hd ⟨hR.1.squarefree_of_dvd hnd,
    (Nat.primeFactors_mono hnd hR.1.ne_zero).trans hR.2⟩

theorem packet_for_rough_divisor {Q P : Finset ℕ} (S : Finset ↥Q)
    (hMap : S.map (primeAlphabet Q) = P) {d : ℕ} (hd : Rough P d) :
    ∃ A : Finset ↥Q, A ⊆ S ∧ packetNumeral A = d := by
  have hPQ : P ⊆ Q := by
    rw [← hMap]
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_map.mp hp
    exact q.property
  let A := alphabetLift Q d.primeFactors
  have hA : A.map (primeAlphabet Q) = d.primeFactors :=
    alphabetLift_map Q _ (hd.2.trans hPQ)
  refine ⟨A,?_,?_⟩
  · intro q hq
    have hp := hd.2 ((mem_alphabetLift Q d.primeFactors q).mp hq)
    rw [← hMap] at hp
    obtain ⟨p,hp,he⟩ := mem_map.mp hp
    exact (show p = q from Subtype.ext he) ▸ hp
  · change (∏ p ∈ A, (primeAlphabet Q) p) = d
    rw [← (prod_map A (primeAlphabet Q) (fun p : ℕ => p)),hA,Nat.prod_primeFactors_of_squarefree hd.1]

end GreavesResampling
#print axioms GreavesResampling.packetNumeral_shape
#print axioms GreavesResampling.packetWeight_moment_of_packet
#print axioms GreavesResampling.packetWeight_moment_off_rough_zero
#print axioms GreavesResampling.packet_for_rough_divisor
