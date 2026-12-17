import GreavesSeparation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

/-!
# Actual finite packet tests and exact Bernoulli moments

The jump from a uniform analytic signed margin to a packet law is proved.
The analytic existence of such a margin, and its uniformity in D and prime
deletions, are not asserted here.
-/

open scoped BigOperators

namespace GreavesPacketLaw

open GreavesSeparation

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Test whether all the atoms in A occur in T. -/
def incidence (A T : Finset P) : ℝ := if A ⊆ T then 1 else 0

/-- The independent Bernoulli packet weight. -/
noncomputable def bernoulliMass (θ : P → ℝ) (T : Finset P) : ℝ :=
  (∏ p ∈ T, θ p) * ∏ p ∈ Tᶜ, (1 - θ p)

theorem bernoulliMass_nonneg (θ : P → ℝ) (h₀ : ∀ p, 0 ≤ θ p)
    (h₁ : ∀ p, θ p ≤ 1) (T : Finset P) : 0 ≤ bernoulliMass θ T :=
  mul_nonneg (Finset.prod_nonneg (fun p _ => h₀ p))
    (Finset.prod_nonneg (fun p _ => sub_nonneg.mpr (h₁ p)))

theorem bernoulliMass_pos (θ : P → ℝ) (h₀ : ∀ p, 0 < θ p)
    (h₁ : ∀ p, θ p < 1) (T : Finset P) : 0 < bernoulliMass θ T :=
  mul_pos (Finset.prod_pos (fun p _ => h₀ p))
    (Finset.prod_pos (fun p _ => sub_pos.mpr (h₁ p)))

/-- Independent product moments, including the empty moment, proved rather
than supplied to the convex-separation step as an assumption. -/
theorem bernoulli_moment (θ : P → ℝ) (A : Finset P) :
    (∑ T : Finset P, bernoulliMass θ T * incidence A T) = ∏ p ∈ A, θ p := by
  classical
  let g : P → ℝ := fun p => if p ∈ A then 0 else 1-θ p
  have hprod := Finset.prod_add θ g (Finset.univ : Finset P)
  rw [Finset.powerset_univ] at hprod
  calc
    _ = ∑ T : Finset P, ((∏ p ∈ T, θ p) * ∏ p ∈ Finset.univ \ T, g p) := by
      apply Finset.sum_congr rfl
      intro T _hT
      by_cases h : A ⊆ T
      · simp only [incidence, ite_eq_left h, mul_one, bernoulliMass, Finset.compl_eq_univ_sdiff]
        congr 1
        apply Finset.prod_congr rfl
        intro p hp
        have hn : p ∉ T := (Finset.mem_sdiff.mp hp).2
        simp only [g, ite_eq_right (fun ha => hn (h ha))]
      · obtain ⟨p, hpA, hpT⟩ := Finset.not_subset.mp h
        have hp : p ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpT⟩
        have hz : g p = 0 := ite_eq_left hpA
        simp only [incidence, ite_eq_right h, mul_zero, Finset.prod_eq_zero hp hz]
    _ = ∏ p, (θ p + g p) := hprod.symm
    _ = ∏ p ∈ A, θ p := by
      calc
        _ = ∏ p : P, if p ∈ A then θ p else 1 := by
          apply Finset.prod_congr rfl
          intro p _
          by_cases h : p ∈ A <;> simp [g, h]
        _ = _ := by rw [← Finset.prod_filter]; simp

theorem bernoulli_norm (θ : P → ℝ) : ∑ T : Finset P, bernoulliMass θ T = 1 := by
  simpa only [incidence, Finset.empty_subset, ite_true, mul_one, Finset.prod_empty]
    using bernoulli_moment θ ∅

/-- An additive exponent budget, e.g. the sum of log_D p. -/
def packetSize (x : P → ℝ) (T : Finset P) : ℝ := ∑ p ∈ T, x p

/-- The tests may examine precisely those subpackets of size at most one. -/
abbrev ShortTests (x : P → ℝ) := {A : Finset P // packetSize x A ≤ 1}

/-- Allowed packets in R36. Use any finite prime family, including one
after a deletion. The inequalities in the manuscript remain strict. -/
noncomputable def allowed (x : P → ℝ) (B δ : ℝ) : Finset (Finset P) :=
  Finset.univ.filter (fun T =>
    packetSize x T < B ∧ 1 + δ < (T.card : ℝ) - packetSize x T)

/-- A level-one linear combination of the inclusion tests indexed by all
short subpackets. -/
noncomputable def packetTest (x : P → ℝ) (a : ShortTests x → ℝ) (T : Finset P) : ℝ :=
  test a (fun A => incidence A.val T)

/-- The precise finite signed-margin assumption, corresponding to (3.2)
in the companion manuscript's prime.tex. -/
def SignedPacketMargin (x θ : P → ℝ) (B δ α : ℝ) : Prop :=
  ∀ a : ShortTests x → ℝ, (∀ T ∈ allowed x B δ, packetTest x a T ≤ 0) →
    (∑ T : Finset P, bernoulliMass θ T * packetTest x a T) ≤
      -α * ∑ T : Finset P, bernoulliMass θ T * |packetTest x a T|

/-- The complete finite conclusion of R36's strict finite-packet law, with
zero probability outside allowed support and independent moments on all
tests of level one. -/
def PacketLaw (x θ : P → ℝ) (B δ α : ℝ) (q : Finset P → ℝ) : Prop :=
  (∀ T, 0 ≤ q T) ∧
  (∑ T : Finset P, q T = 1) ∧
  (∀ T, T ∉ allowed x B δ → q T = 0) ∧
  (∀ T ∈ allowed x B δ, α * bernoulliMass θ T ≤ q T) ∧
  (∀ A : Finset P, packetSize x A ≤ 1 →
    ∑ T : Finset P, q T * incidence A T = ∏ p ∈ A, θ p)

/-- Construct the law from the signed-margin inequality, using actual
monomial tests. The case A=∅ furnishes the constant coordinate. -/
theorem packetLaw_of_signed_margin
    (x θ : P → ℝ) (B δ α : ℝ) (h₀ : ∀ p, 0 ≤ θ p)
    (h₁ : ∀ p, θ p ≤ 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hmargin : SignedPacketMargin x θ B δ α) : ∃ p, PacketLaw x θ B δ α p := by
  classical
  let S := allowed x B δ
  let f : Finset P → ShortTests x → ℝ := fun T A => incidence A.val T
  let i₀ : ShortTests x := ⟨∅, by simp [packetSize]⟩
  have hunit (T : Finset P) : f T i₀ = 1 := by simp [f, i₀, incidence]
  obtain ⟨q, hq, hreserve⟩ :=
    exactLaw_with_reserve_of_signed_margin S f i₀ hunit (bernoulliMass θ)
      (bernoulliMass_nonneg θ h₀ h₁) (bernoulli_norm θ) α hα₀ hα₁ hmargin
  obtain ⟨hq₀, hq₁, hqm⟩ := hq
  let p (T : Finset P) : ℝ := if h : T ∈ S then q ⟨T,h⟩ else 0
  have psum (g : Finset P → ℝ) :
      (∑ T : Finset P, p T * g T) = ∑ T : S, q T * g T.val := by
    rw [← Finset.sum_subset S.subset_univ (fun t _ ht => by simp [p, ht])]
    rw [Finset.univ_eq_attach S, ← Finset.sum_attach S (fun T => p T * g T)]
    apply Finset.sum_congr rfl
    intro T _
    simp [p, T.property]
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro T
    by_cases hT : T ∈ S
    · simpa [p, hT] using hq₀ ⟨T,hT⟩
    · simp [p, hT]
  · simpa only [mul_one] using (psum fun _ => 1).trans (by simpa only [mul_one] using hq₁)
  · intro T hT
    exact dite_eq_right hT
  · intro T hT
    have hTS : T ∈ S := hT
    simpa only [p, dite_eq_left hTS] using hreserve ⟨T,hTS⟩
  · intro A hA
    rw [psum]
    exact (hqm ⟨A,hA⟩).trans (bernoulli_moment θ A)

/-- An allowed packet has genuinely positive mass when α and the Bernoulli
probabilities are in their open intervals. -/
theorem PacketLaw.pos_of_mem {x θ : P → ℝ} {B δ α : ℝ} {q : Finset P → ℝ}
    (h : PacketLaw x θ B δ α q) (hα : 0 < α) (hθ₀ : ∀ p, 0 < θ p)
    (hθ₁ : ∀ p, θ p < 1) {T : Finset P} (hT : T ∈ allowed x B δ) :
    0 < q T :=
  (mul_pos hα (bernoulliMass_pos θ hθ₀ hθ₁ T)).trans_le (h.2.2.2.1 T hT)

/-- The actual prime sizes sum to the logarithm of the actual squarefree
product divided by log D. No grid or synthetic prime replacement is used. -/
theorem prime_packet_size (Q : Finset ℕ) (hprime : ∀ p ∈ Q, p.Prime)
    (D : ℝ) (T : Finset Q) :
    packetSize (fun p : Q => Real.log (p.val : ℝ) / Real.log D) T =
      Real.log (∏ p ∈ T, (p.val : ℝ)) / Real.log D := by
  unfold packetSize
  rw [Real.log_prod (fun p _ => Nat.cast_ne_zero.mpr (hprime p.val p.property).ne_zero)]
  simp [div_eq_mul_inv, Finset.sum_mul]

/-- R36: permit every Bernoulli probability between 1/(p+1) and 1/p
on the actual finite prime family, with a fixed strict reserve coefficient. -/
theorem actual_prime_packet_law (Q : Finset ℕ) (hprime : ∀ p ∈ Q, p.Prime)
    (D B δ α : ℝ) (θ : Q → ℝ) (hα : 0 < α) (hα₁ : α < 1)
    (h₀ : ∀ p : Q, 1 / ((p.val : ℝ)+1) ≤ θ p)
    (h₁ : ∀ p : Q, θ p ≤ 1 / (p.val : ℝ))
    (hmargin : SignedPacketMargin
      (fun p : Q => Real.log (p.val : ℝ) / Real.log D) θ B δ α) :
    ∃ q, PacketLaw (fun p : Q => Real.log (p.val : ℝ) / Real.log D) θ B δ α q ∧
      ∀ T ∈ allowed (fun p : Q => Real.log (p.val : ℝ) / Real.log D) B δ, 0 < q T := by
  have hp1 (p : Q) : 1 < (p.val : ℝ) := by exact_mod_cast (hprime p.val p.property).one_lt
  have hθ₀ (p : Q) : 0 < θ p :=
    (div_pos zero_lt_one (by linarith [hp1 p])).trans_le (h₀ p)
  have hθ₁ (p : Q) : θ p < 1 :=
    (h₁ p).trans_lt ((div_lt_iff₀ (zero_lt_one.trans (hp1 p))).mpr (by simpa using hp1 p))
  obtain ⟨q, hq⟩ := packetLaw_of_signed_margin _ θ B δ α
    (fun p => (hθ₀ p).le) (fun p => (hθ₁ p).le) hα.le hα₁ hmargin
  exact ⟨q, hq, fun T hT => hq.pos_of_mem hα hθ₀ hθ₁ hT⟩

/-- R37 uses θ_p=1/p; the moments are the reciprocal of the product d. -/
theorem reciprocal_moment (Q : Finset ℕ) (A : Finset Q) :
    (∏ p ∈ A, 1 / (p.val : ℝ)) = 1 / (∏ p ∈ A, (p.val : ℝ)) := by
  simpa only [one_div] using Finset.prod_inv_distrib (s := A) (fun p : Q => (p.val : ℝ))

#print axioms bernoulli_moment
#print axioms bernoulli_norm
#print axioms packetLaw_of_signed_margin
#print axioms PacketLaw.pos_of_mem
#print axioms prime_packet_size
#print axioms actual_prime_packet_law
#print axioms reciprocal_moment

/-- Increasing the size budget enlarges the allowed states, so the original
margin hypothesis continues to hold with the very same α. -/
theorem SignedPacketMargin.mono_size {x θ : P → ℝ} {B B' δ α : ℝ}
    (h : SignedPacketMargin x θ B δ α) (hBB : B ≤ B') :
    SignedPacketMargin x θ B' δ α := by
  intro a ha
  apply h a
  intro T hT
  apply ha T
  simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
  exact ⟨hT.1.trans_le hBB, hT.2⟩

/-- Specialization used in R37, with Θ_p=1/p and exact moments equal
to the reciprocal of the actual product. The assumptions contain only
the signed margin, not a sought packet law or its support conclusion. -/
theorem R37_prime_packet_law (Q : Finset ℕ) (hprime : ∀ p ∈ Q, p.Prime)
    (D B δ α : ℝ) (hα : 0 < α) (hα₁ : α < 1)
    (hmargin : SignedPacketMargin
      (fun p : Q => Real.log (p.val : ℝ) / Real.log D)
      (fun p : Q => 1 / (p.val : ℝ)) B δ α) :
    ∃ q, (PacketLaw (fun p : Q => Real.log (p.val : ℝ) / Real.log D)
      (fun p : Q => 1 / (p.val : ℝ)) B δ α q) ∧
      ∀ A : Finset Q, Real.log (∏ p ∈ A, (p.val : ℝ)) / Real.log D ≤ 1 →
        ∑ T : Finset Q, q T * incidence A T = 1 / (∏ p ∈ A, (p.val : ℝ)) := by
  have hl (p : Q) : 1 / ((p.val : ℝ) + 1) ≤ 1 / (p.val : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr (hprime p.val p.property).pos) (by linarith)
  obtain ⟨q, hq, _⟩ := actual_prime_packet_law Q hprime D B δ α
    (fun p => 1 / (p.val : ℝ)) hα hα₁ hl (fun _ => le_rfl) hmargin
  refine ⟨q, hq, fun A hA => ?_⟩
  rw [← prime_packet_size Q hprime D A] at hA
  exact (hq.2.2.2.2 A hA).trans (reciprocal_moment Q A)

#print axioms SignedPacketMargin.mono_size
#print axioms R37_prime_packet_law

/-- The subtype-indexed test is exactly the manuscript's powerset sum
when full coefficients are extended by zero beyond level one. -/
theorem packetTest_eq_powerset_sum
    (x : P → ℝ) (coeff : Finset P → ℝ)
    (hz : ∀ A : Finset P, 1 < packetSize x A → coeff A = 0) (T : Finset P) :
    packetTest x (fun A => coeff A.val) T = ∑ A ∈ T.powerset, coeff A := by
  classical
  have hs :
      (∑ A ∈ Finset.univ.filter (fun A : Finset P => packetSize x A ≤ 1),
        coeff A * incidence A T) =
      ∑ A : ShortTests x, coeff A.val * incidence A.val T :=
    Finset.sum_subtype _ (fun A => by simp) (fun A => coeff A * incidence A T)
  change (∑ A : ShortTests x, coeff A.val * incidence A.val T) = _
  rw [← hs, Finset.sum_filter]
  calc
    _ = ∑ A : Finset P, coeff A * incidence A T := by
      apply Finset.sum_congr rfl
      intro A _
      by_cases h : packetSize x A ≤ 1
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h, hz A (lt_of_not_ge h), zero_mul]
    _ = ∑ A ∈ T.powerset, coeff A * incidence A T := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro A _ hA
      simp only [incidence, Finset.mem_powerset] at hA ⊢
      simp only [ite_eq_right hA, mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A hA
      simp only [incidence, ite_eq_left (Finset.mem_powerset.mp hA), mul_one]

/-- Coefficient extension with exact short support. -/
noncomputable def extendTest (x : P → ℝ) (a : ShortTests x → ℝ) (A : Finset P) : ℝ :=
  if h : packetSize x A ≤ 1 then a ⟨A,h⟩ else 0

omit [Fintype P] [DecidableEq P] in
theorem extendTest_zero (x : P → ℝ) (a : ShortTests x → ℝ) {A : Finset P}
    (h : 1 < packetSize x A) : extendTest x a A = 0 := by
  exact dite_eq_right (not_le_of_gt h)

theorem packetTest_as_full_kernel (x : P → ℝ) (a : ShortTests x → ℝ) (T : Finset P) :
    packetTest x a T = ∑ A ∈ T.powerset, extendTest x a A := by
  have h := packetTest_eq_powerset_sum x (extendTest x a)
    (fun _ h => extendTest_zero x a h) T
  have he : (fun A : ShortTests x => extendTest x a A.val) = a := by
    funext A
    exact dite_eq_left A.property
  rwa [he] at h

/-- Exact equivalence with the signed margin in the paper, which
quantifies over all coefficients supported on subpackets of size ≤1. -/
theorem signedMargin_iff_full_kernel (x θ : P → ℝ) (B δ α : ℝ) :
    SignedPacketMargin x θ B δ α ↔
      ∀ coeff : Finset P → ℝ, (∀ A : Finset P, 1 < packetSize x A → coeff A = 0) →
      let W := fun T : Finset P => ∑ A ∈ T.powerset, coeff A
      (∀ T ∈ allowed x B δ, W T ≤ 0) →
        (∑ T : Finset P, bernoulliMass θ T * W T) ≤
          -α * ∑ T : Finset P, bernoulliMass θ T * |W T| := by
  constructor
  · intro h coeff hz W hW
    dsimp [W] at hW ⊢
    simpa only [packetTest_eq_powerset_sum x coeff hz] using
      h (fun A => coeff A.val) (by simpa only [packetTest_eq_powerset_sum x coeff hz] using hW)
  · intro h a ha
    have hw (T : Finset P) := packetTest_as_full_kernel x a T
    simpa only [← hw] using
      h (extendTest x a) (fun A hA => extendTest_zero x a hA)
        (by simpa only [← hw] using ha)

#print axioms packetTest_eq_powerset_sum
#print axioms packetTest_as_full_kernel
#print axioms signedMargin_iff_full_kernel

end GreavesPacketLaw
