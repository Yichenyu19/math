import GreavesPacketLaw
import Mathlib.Tactic

/-! Marginalize the finite law by discarding atoms outside the kept set.
This is a pushforward, not conditioning, so all kept tests retain their
exact original moments. The positive old mass at a packet is a lower
bound, since it is one summand in its own fiber. -/

noncomputable section
open Finset
open scoped BigOperators

namespace GreavesPacketLaw

variable {P : Type*} [Fintype P] [DecidableEq P]

def projectedLaw (S : Finset P) (q : Finset P → ℝ) (U : Finset P) : ℝ :=
  ∑ T : Finset P, if T ∩ S = U then q T else 0

theorem projectedLaw_nonneg (S : Finset P) {q : Finset P → ℝ}
    (hq : ∀ T, 0 ≤ q T) (U : Finset P) : 0 ≤ projectedLaw S q U := by
  unfold projectedLaw
  exact Finset.sum_nonneg (fun T _ => by split; exacts [hq T,le_rfl])

theorem projectedLaw_sum_test (S : Finset P) (q f : Finset P → ℝ) :
    (∑ U : Finset P, projectedLaw S q U * f U) = ∑ T : Finset P, q T * f (T ∩ S) := by
  classical
  unfold projectedLaw
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  simp_rw [ite_mul, zero_mul]
  simp

theorem projectedLaw_norm (S : Finset P) {q : Finset P → ℝ}
    (h : ∑ T : Finset P, q T = 1) : ∑ U : Finset P, projectedLaw S q U = 1 := by
  simpa only [mul_one] using (projectedLaw_sum_test S q (fun _ => 1)).trans
    (by simpa only [mul_one] using h)

theorem projectedLaw_moment (S A : Finset P) (q : Finset P → ℝ) (hAS : A ⊆ S) :
    (∑ U : Finset P, projectedLaw S q U * incidence A U) =
      ∑ T : Finset P, q T * incidence A T := by
  rw [projectedLaw_sum_test]
  apply Finset.sum_congr rfl
  intro T _
  simp only [incidence, Finset.subset_inter_iff, hAS, and_true]

theorem projectedLaw_self_le (S T : Finset P) {q : Finset P → ℝ}
    (hq : ∀ U, 0 ≤ q U) (hT : T ⊆ S) :
    q T ≤ projectedLaw S q T := by
  unfold projectedLaw
  have hself : T ∩ S = T := Finset.inter_eq_left.mpr hT
  have hh := Finset.single_le_sum (s := (univ : Finset (Finset P)))
    (f := fun V => if V ∩ S = T then q V else 0)
    (fun U _ => by split; exacts [hq U,le_rfl]) (Finset.mem_univ T)
  simpa only [hself, ite_true] using hh

theorem projectedLaw_nonzero_source (S : Finset P) (q : Finset P → ℝ)
    {U : Finset P} (hU : projectedLaw S q U ≠ 0) :
    ∃ T : Finset P, T ∩ S = U ∧ q T ≠ 0 := by
  classical
  by_contra! h
  apply hU
  unfold projectedLaw
  apply Finset.sum_eq_zero
  intro T _
  split
  · rename_i he
    exact h T he
  · rfl

def keptBernoulliMass (θ : P → ℝ) (S U : Finset P) : ℝ :=
  (∏ p ∈ U, θ p) * ∏ p ∈ S \ U, (1-θ p)

theorem bernoulliMass_factor_kept (θ : P → ℝ) {S U : Finset P} (hU : U ⊆ S) :
    bernoulliMass θ U = keptBernoulliMass θ S U * ∏ p ∈ Sᶜ, (1-θ p) := by
  unfold bernoulliMass keptBernoulliMass
  have hdis : Disjoint (S \ U) Sᶜ := Finset.disjoint_left.mpr (fun p hp h => by
    exact (Finset.mem_compl.mp h) (Finset.mem_sdiff.mp hp).1)
  have he : Uᶜ = S \ U ∪ Sᶜ := by
    ext p
    simp only [mem_compl, mem_union, mem_sdiff]
    by_cases h : p ∈ S
    · simp [h]
    · have h' : p ∉ U := fun hu => h (hU hu)
      simp [h,h']
  rw [he, Finset.prod_union hdis, mul_assoc]

/-- Positive original mass gives a pointwise lower bound after marginalizing,
including the event of no discarded atom. -/
theorem projectedLaw_pointwise_reserve {x θ : P → ℝ} {B δ α : ℝ}
    {q : Finset P → ℝ} (h : PacketLaw x θ B δ α q)
    (S U : Finset P) (hU : U ⊆ S) (hAllowed : U ∈ allowed x B δ) :
    (α * ∏ p ∈ Sᶜ, (1-θ p)) * keptBernoulliMass θ S U ≤ projectedLaw S q U := by
  have hq := (h.2.2.2.1 U hAllowed).trans (projectedLaw_self_le S U h.1 hU)
  rw [bernoulliMass_factor_kept θ hU] at hq
  convert hq using 1
  ring

#print axioms projectedLaw_nonneg
#print axioms projectedLaw_sum_test
#print axioms projectedLaw_norm
#print axioms projectedLaw_moment
#print axioms projectedLaw_self_le
#print axioms projectedLaw_nonzero_source
#print axioms bernoulliMass_factor_kept
#print axioms projectedLaw_pointwise_reserve


omit [Fintype P] [DecidableEq P] in
theorem packetSize_scale (x : P → ℝ) (L : ℝ) (T : Finset P) :
    packetSize (fun p => L*x p) T = L*packetSize x T := by
  simp only [packetSize, Finset.mul_sum]

omit [Fintype P] in
theorem kept_gain_ge (x : P → ℝ) (S T : Finset P)
    (hDiscard : ∀ p ∉ S, 1 ≤ x p) :
    (T.card : ℝ)-packetSize x T ≤ ((T ∩ S).card : ℝ)-packetSize x (T ∩ S) := by
  have hexpr (W : Finset P) : (W.card : ℝ)-packetSize x W = ∑ p ∈ W, (1-x p) := by
    simp [packetSize, Finset.sum_sub_distrib]
  rw [hexpr,hexpr]
  have hsub : T ∩ S ⊆ T := Finset.inter_subset_left
  have hn : (∑ p ∈ T \ (T ∩ S), (1-x p)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro p hp
    have h := Finset.mem_sdiff.mp hp
    exact sub_nonpos.mpr (hDiscard p (fun hpS => h.2 (Finset.mem_inter.mpr ⟨h.1,hpS⟩)))
  linarith only [Finset.sum_sdiff hsub (f := fun p => 1-x p),hn]

/-- The only change of excess is converting log bases. Once in the new
base, dropping atoms with exponent ≥1 cannot decrease the excess. -/
theorem projectedLaw_scaled_support (S : Finset P) {x θ : P → ℝ}
    {B δ α L t : ℝ} {q : Finset P → ℝ} (hq : PacketLaw x θ B δ α q)
    (hL : 1 ≤ L) (ht : 0 < t)
    (hAtom : ∀ p, t ≤ L*x p) (hDiscard : ∀ p ∉ S, 1 ≤ L*x p)
    {U : Finset P} (hU : projectedLaw S q U ≠ 0) :
    U ⊆ S ∧ U.card ≤ ⌈(L*B)/t⌉₊ ∧
      packetSize (fun p => L*x p) U ≤ L*B ∧
      1+δ-(L-1)*B < (U.card : ℝ)-packetSize (fun p => L*x p) U := by
  classical
  obtain ⟨T,rfl,hqT⟩ := projectedLaw_nonzero_source S q hU
  have hT : T ∈ allowed x B δ := by
    by_contra hn
    exact hqT (hq.2.2.1 T hn)
  simp only [allowed, mem_filter, mem_univ, true_and] at hT
  let y := fun p => L*x p
  have hsT : packetSize y T < L*B := by
    rw [show y = (fun p => L*x p) from rfl,packetSize_scale]
    exact mul_lt_mul_of_pos_left hT.1 (by linarith)
  have hsub : T ∩ S ⊆ T := Finset.inter_subset_left
  have hsU : packetSize y (T ∩ S) ≤ packetSize y T :=
    sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => ht.le.trans (hAtom p))
  have hcard : t * ((T ∩ S).card : ℝ) ≤ packetSize y (T ∩ S) := by
    change t * ((T ∩ S).card : ℝ) ≤ ∑ p ∈ T ∩ S, y p
    rw [mul_comm,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum (fun p _ => hAtom p)
  have hcardR : ((T ∩ S).card : ℝ) ≤ (L*B)/t :=
    (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact hcard.trans (hsU.trans hsT.le))
  have hcardN : (T ∩ S).card ≤ ⌈(L*B)/t⌉₊ := by
    exact_mod_cast hcardR.trans (Nat.le_ceil _)
  have hex := kept_gain_ge y S T hDiscard
  have hLoss := mul_le_mul_of_nonneg_left hT.1.le (show 0 ≤ L-1 by linarith)
  refine ⟨Finset.inter_subset_right,hcardN,hsU.trans hsT.le,?_⟩
  change 1+δ-(L-1)*B < (((T ∩ S).card : ℕ) : ℝ)-packetSize y (T ∩ S)
  have he : packetSize y T = L*packetSize x T := packetSize_scale x L T
  linarith only [hT.2,hex,hLoss,he]

#print axioms packetSize_scale
#print axioms kept_gain_ge
#print axioms projectedLaw_scaled_support

end GreavesPacketLaw
