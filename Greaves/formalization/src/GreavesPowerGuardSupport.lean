import GreavesPowerPacketSupport
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The guard integer is genuinely one retained power state with a
legal residual packet, so its lower probability can be applied. -/
noncomputable section
namespace GreavesV2
open Finset Filter Asymptotics GreavesFinite GreavesPowerState
open scoped BigOperators Topology
set_option maxHeartbeats 2100000

theorem eventually_guardScale_subpower :
    ∀ᶠ D : ℕ in atTop, 2 * guardScale D ≤ (D : ℝ)^(1/8:ℝ) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (s := (1/8:ℝ)) (8:ℝ) (by norm_num)).bound
    (show (0:ℝ) < 1/2 by norm_num))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop (1 : ℕ)] with D hD hD1
  have hd : (1:ℝ) < D := by exact_mod_cast hD1
  simp only [Real.norm_eq_abs] at hD
  have hpow : (Real.log (D : ℝ))^(8:ℝ) = (Real.log (D : ℝ))^(8:ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (Real.log (D : ℝ)) 8
  rw [hpow,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at hD
  unfold guardScale
  linarith

theorem higherPart_dvd_the_number {n : ℕ} (hn : n ≠ 0) : higherPart n ∣ n := by
  calc
    _ ∣ higherPart n * simpleProduct (simplePrimes n) := dvd_mul_right _ _
    _ = n := (d_eq_higher_mul_simple hn).symm

theorem simpleProduct_dvd_the_number {n : ℕ} (hn : n ≠ 0) : simpleProduct (simplePrimes n) ∣ n := by
  calc
    _ ∣ higherPart n * simpleProduct (simplePrimes n) := dvd_mul_left _ _
    _ = n := (d_eq_higher_mul_simple hn).symm

theorem higherPart_squarefull (n : ℕ) : squarefull (higherPart n) := by
  have hh := mixedTest_squarefull (d := n) (T := ∅) (empty_subset _)
  simpa [mixedTest] using hh

theorem actual_factorization_power_dvd {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    p^(n.factorization p) ∣ n := by
  by_cases hP : p ∈ n.primeFactors
  · have hdiv := Finset.dvd_prod_of_mem (fun q => q^(n.factorization q)) hP
    have he : (∏ q ∈ n.primeFactors,q^(n.factorization q)) = n := Nat.prod_factorization_pow_eq_self hn
    rwa [he] at hdiv
  · have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hP
    simp [hz]

theorem guard_has_legal_state {D l u v : ℕ} (hD : 2 ≤ D)
    (hGroom : 2*guardScale D ≤ (D : ℝ)^(1/8:ℝ))
    (hG : GreavesSampling.GoodGuard D (guardScale D) l u v)
    {B δ : ℝ} (hB : 3 ≤ B) (hδ : δ < 1/20) :
    ∃ (t : ℕ) (T : Finset ℕ), t ∣ Q D ∧ h t ≤ D ∧ T ⊆ available D t ∧
      packetInteger t T = l*u*v ∧
      (∑ p ∈ T,Real.log (p : ℝ)/Real.log (D : ℝ)) < B ∧
      1+δ < (T.card : ℝ)-∑ p ∈ T,Real.log (p : ℝ)/Real.log (D : ℝ) := by
  classical
  obtain ⟨hl,hlD,hu,hv,huv,_,huHi,_,hvHi,hlu,hlv⟩ := hG
  let A := simplePrimes l
  let S : Finset ℕ := {u,v}
  let T := A ∪ S
  have hD1 : 1 < D := by omega
  have hd : (1:ℝ) < D := by exact_mod_cast hD1
  have hd0 := zero_lt_one.trans hd
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hd
  have hPartDvd := higherPart_dvd_the_number hl.ne'
  have hPartD := (Nat.le_of_dvd hl hPartDvd).trans hlD
  obtain ⟨t,⟨ht,hLift⟩,_⟩ := squarefull_cap_state_exists (D := D) (d := higherPart l)
    (by omega) (higherPart_squarefull l) (fun p _ =>
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (higherPart_ne_zero l))
        (actual_factorization_power_dvd (higherPart_ne_zero l) p)).trans hPartD)
  have hAfac : A ⊆ l.primeFactors := filter_subset _ _
  have hStateFac : (h t).primeFactors ⊆ l.primeFactors :=
    hLift.symm ▸ Nat.primeFactors_mono hPartDvd hl.ne'
  have huNo : ¬u ∣ l := (hu.coprime_iff_not_dvd).mp hlu.symm
  have hvNo : ¬v ∣ l := (hv.coprime_iff_not_dvd).mp hlv.symm
  have huNot : u ∉ l.primeFactors := fun h => huNo (Nat.mem_primeFactors.mp h).2.1
  have hvNot : v ∉ l.primeFactors := fun h => hvNo (Nat.mem_primeFactors.mp h).2.1
  have hSdis : Disjoint A S := disjoint_left.mpr (fun p hp hps => by
    rcases mem_insert.mp hps with rfl|hh
    · exact huNot (hAfac hp)
    · have he : p = v := mem_singleton.mp hh
      subst p
      exact hvNot (hAfac hp))
  have hUreal : (u:ℝ) ≤ (D:ℝ)^(1/8:ℝ) := huHi.trans hGroom
  have hVreal : (v:ℝ) ≤ (D:ℝ)^(1/8:ℝ) := hvHi.trans hGroom
  have hPowD : (D:ℝ)^(1/8:ℝ) ≤ D := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd.le (by norm_num : (1/8:ℝ) ≤ 1)
  have huD : u ≤ D := by exact_mod_cast hUreal.trans hPowD
  have hvD : v ≤ D := by exact_mod_cast hVreal.trans hPowD
  have hAT : A ⊆ available D t := by
    intro p hp
    have hpl := Nat.mem_primeFactors.mp (hAfac hp)
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hl hpl.2.1).trans hlD,hpl.1⟩,?_⟩
    intro hh
    have hPN : (h t).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hh
    rw [hLift,higherPart_factorization,mem_simplePrimes.mp hp] at hPN
    norm_num at hPN
  have hST : S ⊆ available D t := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hv'
    · exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨huD,hu⟩,fun hh => huNot (hStateFac hh)⟩
    · have he : p = v := mem_singleton.mp hv'
      subst p
      exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hvD,hv⟩,fun hh => hvNot (hStateFac hh)⟩
  have hT : T ⊆ available D t := union_subset hAT hST
  let x (p : ℕ) := Real.log (p:ℝ)/Real.log (D:ℝ)
  have huX : x u ≤ 1/8 := by
    have hh := Real.log_le_log (Nat.cast_pos.mpr hu.pos) hUreal
    rw [Real.log_rpow hd0] at hh
    exact (div_le_iff₀ hlog).mpr hh
  have hvX : x v ≤ 1/8 := by
    have hh := Real.log_le_log (Nat.cast_pos.mpr hv.pos) hVreal
    rw [Real.log_rpow hd0] at hh
    exact (div_le_iff₀ hlog).mpr hh
  have hAlog : (∑ p ∈ A,x p) ≤ 1 := by
    have hProd : simpleProduct A ≤ D :=
      (Nat.le_of_dvd hl (simpleProduct_dvd_the_number hl.ne')).trans hlD
    have hPos := Nat.pos_of_ne_zero (simpleProduct_ne_zero
      (R := A) (fun p hp => simple_primes_prime hp))
    rw [← primePacketHeight D (fun p hp => simple_primes_prime hp)]
    apply baseHeight_le_of_le_rpow hD1 hPos
    rw [Real.rpow_one]
    exact_mod_cast hProd
  have hAcard : (∑ p ∈ A,x p) ≤ (A.card : ℝ) := by
    rw [← show (∑ _ ∈ A,(1:ℝ)) = (A.card:ℝ) by simp]
    apply sum_le_sum
    intro p hp
    apply (div_le_one hlog).mpr
    obtain ⟨hpD,hpP⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (hAT hp)).1
    exact Real.log_le_log (Nat.cast_pos.mpr hpP.pos) (by exact_mod_cast hpD)
  have hX : (∑ p ∈ T,x p) = (∑ p ∈ A,x p)+x u+x v := by
    rw [show T = A ∪ S from rfl,sum_union hSdis,show S = {u,v} from rfl,sum_pair huv]
    ring
  have hCard : (T.card : ℝ) = (A.card : ℝ)+2 := by
    rw [show T = A ∪ S from rfl,card_union_of_disjoint hSdis,show S = {u,v} from rfl,card_pair huv,Nat.cast_add]
    norm_num
  refine ⟨t,T,ht,hLift.symm ▸ hPartD,hT,?_,?_,?_⟩
  · unfold packetInteger simpleProduct
    rw [hLift,show T = A ∪ S from rfl,prod_union hSdis,show S = {u,v} from rfl,prod_pair huv]
    have he := d_eq_higher_mul_simple hl.ne'
    change l = higherPart l * (∏ p ∈ A,p) at he
    rw [← mul_assoc,← he]
    ring
  · change (∑ p ∈ T,x p) < B
    rw [hX]
    linarith only [hAlog,huX,hvX,hB]
  · change 1+δ < (T.card : ℝ)-∑ p ∈ T,x p
    rw [hX,hCard]
    linarith only [hAcard,huX,hvX,hδ]

theorem eventually_guard_has_legal_state (B δ : ℝ) (hB : 3 ≤ B) (hδ : δ < 1/20) :
    ∀ᶠ D : ℕ in atTop, ∀ l u v, GreavesSampling.GoodGuard D (guardScale D) l u v →
      ∃ (t : ℕ) (T : Finset ℕ), t ∣ Q D ∧ h t ≤ D ∧ T ⊆ available D t ∧
        packetInteger t T = l*u*v ∧
        (∑ p ∈ T,Real.log (p : ℝ)/Real.log (D : ℝ)) < B ∧
        1+δ < (T.card : ℝ)-∑ p ∈ T,Real.log (p : ℝ)/Real.log (D : ℝ) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),eventually_guardScale_subpower] with D hD hGuard l u v h
  exact guard_has_legal_state hD hGuard h hB hδ

end GreavesV2
#print axioms GreavesV2.eventually_guardScale_subpower
#print axioms GreavesV2.eventually_guard_has_legal_state
