import GreavesStatewisePackets
import GreavesPowerGuardSupport

open Finset Filter GreavesPacketLaw GreavesV2
open scoped BigOperators
noncomputable section
namespace GreavesPowerState

def jointAtoms (D : ℕ) : Finset (Σ _ : ℕ, Finset ℕ) :=
  (Q D).divisors.sigma (fun t => (available D t).powerset)

def jointMass (D : ℕ) (q : ℕ → Finset ℕ → ℝ) (x : ↥(jointAtoms D)) : ℝ :=
  repairedWeight D x.val.1 * q x.val.1 x.val.2

def jointValue (D : ℕ) (x : ↥(jointAtoms D)) : ℕ :=
  packetInteger x.val.1 x.val.2

theorem jointMass_divisor_filter (D d : ℕ) (q : ℕ → Finset ℕ → ℝ) :
    (∑ w ∈ (univ : Finset ↥(jointAtoms D)).filter (fun w => d ∣ jointValue D w),
      jointMass D q w) = jointDivisibilityProbability D (repairedWeight D) q d := by
  let F (x : Σ _ : ℕ, Finset ℕ) : ℝ :=
    if d ∣ packetInteger x.1 x.2 then repairedWeight D x.1 * q x.1 x.2 else 0
  rw [Finset.sum_filter,Finset.univ_eq_attach]
  change (∑ w ∈ (jointAtoms D).attach,F w.val) = _
  rw [Finset.sum_attach,jointAtoms,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  simp [F,mul_ite]

theorem jointMass_total {D : ℕ} {q : ℕ → Finset ℕ → ℝ} {B δ α : ℝ}
    (hD : 1 ≤ D) (hq : StatewisePackets D B δ α q) : ∑ x, jointMass D q x = 1 := by
  have he := (jointMass_divisor_filter D 1 q).trans (hq.divisibility (d := 1) zero_lt_one hD)
  simpa using he

def PositiveRepairedLaw (D : ℕ) : Prop :=
  ∀ t : ℕ, t ∣ Q D → 0 ≤ repairedWeight D t ∧
    (h t ≤ D^8 → reserveConstant / 2 / ((h t:ℝ) * Real.log D) ≤ repairedWeight D t)

theorem jointMass_nonneg {D : ℕ} {q : ℕ → Finset ℕ → ℝ} {B δ α : ℝ}
    (hp : PositiveRepairedLaw D) (hq : StatewisePackets D B δ α q)
    (x : ↥(jointAtoms D)) : 0 ≤ jointMass D q x := by
  have ht := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp x.property).1
  unfold jointMass
  by_cases hh : h x.val.1 ≤ D^8
  · exact mul_nonneg (hp x.val.1 ht).1 ((hq x.val.1 ht hh).nonneg _)
  · rw [repairedWeight_zero (lt_of_not_ge hh), zero_mul]

theorem jointMass_support {D : ℕ} {q : ℕ → Finset ℕ → ℝ} {B δ α : ℝ}
    (hD : 2 ≤ D) (hp : PositiveRepairedLaw D) (hq : StatewisePackets D B δ α q)
    (x : ↥(jointAtoms D)) (hx : 0 < jointMass D q x) :
    0 < jointValue D x ∧ ((jointValue D x : ℕ):ℝ) ≤ (D:ℝ)^(B+8) ∧
    1+δ < (GreavesFinite.distinctPrimeCount (jointValue D x):ℝ) - baseHeight D (jointValue D x) ∧
    ∀ p : ℕ, p.Prime → p ∣ jointValue D x → p ≤ D := by
  have ht := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp x.property).1
  have hcap : h x.val.1 ≤ D^8 := by
    by_contra! hlt
    rw [jointMass,repairedWeight_zero hlt,zero_mul] at hx
    exact lt_irrefl _ hx
  have hw : 0 < q x.val.1 x.val.2 := pos_of_mul_pos_right hx (hp x.val.1 ht).1
  obtain ⟨hT,hSize,hGain⟩ := (hq x.val.1 ht hcap).positive _ hw
  exact primePowerPacket_support hD ht hcap hT hSize hGain

theorem jointMass_atom_le {D : ℕ} {q : ℕ → Finset ℕ → ℝ} {B δ α : ℝ}
    (hp : PositiveRepairedLaw D) (hq : StatewisePackets D B δ α q)
    {t n : ℕ} {T : Finset ℕ} (ht : t ∣ Q D) (hT : T ⊆ available D t)
    (he : packetInteger t T = n) :
    repairedWeight D t * q t T ≤
      ∑ w ∈ (univ : Finset ↥(jointAtoms D)).filter (fun w => jointValue D w = n), jointMass D q w := by
  let x : ↥(jointAtoms D) := ⟨⟨t,T⟩,Finset.mem_sigma.mpr
    ⟨Nat.mem_divisors.mpr ⟨ht,Q_ne_zero D⟩,Finset.mem_powerset.mpr hT⟩⟩
  have hm : x ∈ (univ : Finset ↥(jointAtoms D)).filter (fun w => jointValue D w = n) :=
    mem_filter.mpr ⟨mem_univ _,he⟩
  exact Finset.single_le_sum (f := jointMass D q) (fun w _ => jointMass_nonneg hp hq w) hm

#print axioms jointMass_divisor_filter
#print axioms jointMass_total
#print axioms jointMass_nonneg
#print axioms jointMass_support
#print axioms jointMass_atom_le
end GreavesPowerState
