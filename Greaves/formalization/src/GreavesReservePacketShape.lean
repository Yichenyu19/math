import GreavesPacketNumerals
import GreavesR37ClippedLaw
import GreavesR37FromPacketLaws
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Logarithmic height and divisor cardinality for the actual integer weights. -/
noncomputable section
namespace GreavesResampling
open Finset GreavesBridge GreavesFinite GreavesReserves GreavesBulk GreavesPacketLaw GreavesLabels
open scoped BigOperators
set_option maxHeartbeats 2000000

theorem packet_divisor_card {Q : Finset ℕ} (hQ : ∀ p ∈ Q,p.Prime) (A : Finset ↥Q) :
    (packetNumeral A).divisors.card = 2^A.card := by
  obtain ⟨hn,hs,hf⟩ := packetNumeral_shape hQ A
  rw [Nat.card_divisors hn.ne']
  calc
    _ = ∏ _ ∈ (packetNumeral A).primeFactors,(2 : ℕ) := by
      apply prod_congr rfl
      intro p hp
      obtain ⟨hP,hpD,_⟩ := Nat.mem_primeFactors.mp hp
      rw [Nat.factorization_eq_one_of_squarefree hs hP hpD]
    _ = _ := by rw [prod_const,hf,card_map]

theorem packet_omega_eq_card {Q : Finset ℕ} (hQ : ∀ p ∈ Q,p.Prime) (A : Finset ↥Q) :
    omega (packetNumeral A) = A.card := by
  unfold omega
  rw [(packetNumeral_shape hQ A).2.2,card_map]

theorem rowHeight_le_of_power {X n K : ℕ} (hX : 1 < X) (hn : 0 < n) (hK : n ≤ X^K) :
    rowHeight X n ≤ (K : ℝ) := by
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  apply (Real.rpow_le_rpow_left_iff hx).mp
  rw [rowHeight_cast_power hX hn,Real.rpow_natCast]
  exact_mod_cast hK

theorem power_ge_of_rowHeight {X n K : ℕ} (hX : 1 < X) (hn : 0 < n) (hK : rowHeight X n ≤ (K : ℝ)) :
    n ≤ X^K := by
  apply (Nat.cast_le (α := ℝ)).mp
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  rw [← rowHeight_cast_power hX hn,Nat.cast_pow,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx.le hK

theorem reserve_packetColumn_shape
    {X K : ℕ} {t ε : ℝ} (hX : 1 < X) (ht : 0 < t) (ht1 : t ≤ 2/3)
    (hε : 0 ≤ ε) (hK : 10 ≤ (K : ℝ)*t)
    {l : ℕ} (hl : l ∈ lowerRough (actualRoughPrimes X t) (wideFreeBand X t) (actualDst X ε))
    {s : Finset ℕ} (hs : s ∈ (wideFreeBand X t).powersetCard K ∪ (wideFreeBand X t).powersetCard (K+1)) :
    let n := packetColumn l s
    0 < n ∧ Rough (actualRoughPrimes X t) n ∧ n ≤ X^(K+2) ∧
      rowHeight X n+1+2*(2/3:ℝ) ≤ (omega n : ℝ) := by
  classical
  let P := actualRoughPrimes X t
  let F := wideFreeBand X t
  let U := l.primeFactors ∪ s
  let A := alphabetLift P U
  let emb := primeAlphabet P
  obtain ⟨hl0,hlD,hlSq,hlSub⟩ := mem_lowerRough.mp hl
  have hS : s ⊆ F ∧ (s.card = K ∨ s.card = K+1) := by
    rcases mem_union.mp hs with h|h
    · exact ⟨(mem_powersetCard.mp h).1,Or.inl (mem_powersetCard.mp h).2⟩
    · exact ⟨(mem_powersetCard.mp h).1,Or.inr (mem_powersetCard.mp h).2⟩
  have hP : F ⊆ P := by
    intro p hp
    obtain ⟨hpP,hlo,hup⟩ := mem_wideFreeBand.mp hp
    have hx : (1:ℝ) ≤ X := by exact_mod_cast hX.le
    apply mem_actualRoughPrimes.mpr
    rw [Nat.floor_lt (by positivity)]
    refine ⟨(Real.rpow_le_rpow_of_exponent_le hx (by linarith)).trans_lt hlo,?_,hpP⟩
    exact_mod_cast hup.trans (show (X : ℝ)^(1-t/3) ≤ (↑X : ℝ) by
      simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hx (show 1-t/3 ≤ 1 by linarith)))
  have hL : l.primeFactors ⊆ P := hlSub.trans sdiff_subset
  have hU : U ⊆ P := union_subset hL (hS.1.trans hP)
  have hDis : Disjoint l.primeFactors s := disjoint_left.mpr fun p hp hps =>
    (mem_sdiff.mp (hlSub hp)).2 (hS.1 hps)
  have hVal : rowProduct emb A = packetColumn l s := by
    unfold rowProduct
    change (∏ p ∈ A,emb p) = _
    rw [← (prod_map A emb (fun (p : ℕ) => p)),alphabetLift_map P U hU]
    unfold U packetColumn
    rw [prod_union hDis,Nat.prod_primeFactors_of_squarefree hlSq]
  have hBase : A \ alphabetLift P F = alphabetLift P l.primeFactors := by
    ext p
    simp only [A,U,mem_sdiff,mem_alphabetLift,mem_union]
    exact ⟨fun ⟨h,hF⟩ => h.resolve_right (fun hs => hF (hS.1 hs)),
      fun h => ⟨Or.inl h,(mem_sdiff.mp (hlSub h)).2⟩⟩
  have hFree : A ∩ alphabetLift P F = alphabetLift P s := by
    ext p
    simp only [A,U,mem_inter,mem_alphabetLift,mem_union]
    exact ⟨fun ⟨h,hF⟩ => h.resolve_left (fun hl => (mem_sdiff.mp (hlSub hl)).2 hF),
      fun h => ⟨Or.inr h,hS.1 h⟩⟩
  have hlX : l ≤ X := by
    apply (Nat.cast_le (α := ℝ)).mp
    have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX.le
    have hu := (Nat.cast_le.mpr hlD).trans (Nat.floor_le (by positivity))
    have hv : (X : ℝ)^(1-ε) ≤ X := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show 1-ε ≤ 1 by linarith)
    exact hu.trans hv
  have hB : rowProduct emb (A \ alphabetLift P F) ≤ X := by
    rw [hBase,rowProduct,← (prod_map _ emb (fun p : ℕ => p)),alphabetLift_map P l.primeFactors hL,
      Nat.prod_primeFactors_of_squarefree hlSq]
    exact hlX
  have hC : (A ∩ alphabetLift P F).card = s.card := by
    rw [hFree,← (card_map emb),alphabetLift_map P s (hS.1.trans hP)]
  have hRow := new_row_height_from_free_band X t (2/3) K hX ht le_rfl hK F
    (fun p hp => ⟨(mem_wideFreeBand.mp hp).1,(mem_wideFreeBand.mp hp).2⟩) A hB
    (by rw [hC]; rcases hS.2 with h|h <;> omega)
    (by rw [hC]; rcases hS.2 with h|h <;> omega)
  have hR := (actual_label_product_shape A).2.1
  change _ ∧ _ ∧ _ ∧ _
  rw [← hVal]
  exact ⟨hRow.2.1,hR,hRow.2.2.1,hRow.2.2.2⟩

end GreavesResampling
#print axioms GreavesResampling.packet_divisor_card
#print axioms GreavesResampling.reserve_packetColumn_shape
