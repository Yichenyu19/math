import GreavesPacketProjection
import GreavesMertensProduct

/-! The R37 finite packet law before bin resampling. Real D is a legitimate
sieve level: the underlying primes are all p ≤ floor D. A generic D with a
fixed log ratio is separated from the eventual sequence version. -/
noncomputable section
open Finset Filter
open scoped BigOperators

namespace GreavesPacketLaw

open GreavesMertens

def initialRoughAlphabet (X : ℕ) (t : ℝ) (D : ℝ) : Finset ℕ :=
  primeBand ((X : ℝ)^t) D

def keptRoughAlphabet (X : ℕ) (t : ℝ) (D : ℝ) : Finset (initialRoughAlphabet X t D) :=
  univ.filter (fun p => p.val ≤ X)

def logSize {P : Finset ℕ} (D : ℝ) (p : P) : ℝ :=
  Real.log (p.val : ℝ) / Real.log D

def recipAtom {P : Finset ℕ} (p : P) : ℝ := 1/(p.val : ℝ)

theorem initialRoughAlphabet_prime (X : ℕ) (t D : ℝ) (hD : 0 ≤ D)
    (p : initialRoughAlphabet X t D) : p.val.Prime :=
  ((mem_primeBand (by positivity) hD).mp p.property).2.2

theorem mem_keptRoughAlphabet {X : ℕ} {t D : ℝ} (p : initialRoughAlphabet X t D) :
    p ∈ keptRoughAlphabet X t D ↔ p.val ≤ X := by simp [keptRoughAlphabet]

theorem logSize_change_base {P : Finset ℕ} {X D L : ℝ}
    (hX : 1 < X) (hL : 0 < L) (hD : D = X^L) (p : P) :
    L * logSize D p = logSize X p := by
  unfold logSize
  rw [hD, Real.log_rpow (zero_lt_one.trans hX)]
  field_simp [hL.ne', (Real.log_pos hX).ne']

theorem packet_exponents_from_actual_cut {X : ℕ} {D t : ℝ}
    (hX : 1 < X) (hD : 0 ≤ D) (p : initialRoughAlphabet X t D) :
    t ≤ logSize (X : ℝ) p ∧
      (p ∉ keptRoughAlphabet X t D → 1 ≤ logSize (X : ℝ) p) := by
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans hx
  have hp : (0 : ℝ) < (p.val : ℝ) := by
    exact_mod_cast (initialRoughAlphabet_prime X t D hD p).pos
  have hprim := (mem_primeBand (by positivity) hD).mp p.property
  have hpt := Real.log_le_log (Real.rpow_pos_of_pos hx0 t) hprim.1.le
  rw [Real.log_rpow hx0] at hpt
  refine ⟨(le_div_iff₀ (Real.log_pos hx)).mpr hpt, ?_⟩
  intro h
  have hn : X < p.val := lt_of_not_ge (fun hp => h ((mem_keptRoughAlphabet p).mpr hp))
  apply (le_div_iff₀ (Real.log_pos hx)).mpr
  simpa only [one_mul] using Real.log_le_log hx0 (by exact_mod_cast hn.le)

theorem initialRoughAlphabet_keep_map {X : ℕ} {D t : ℝ} (hD : (X : ℝ) ≤ D) :
    (keptRoughAlphabet X t D).map
        (⟨Subtype.val,Subtype.val_injective⟩ : initialRoughAlphabet X t D ↪ ℕ) =
      primeBand ((X : ℝ)^t) (X : ℝ) := by
  classical
  have hD0 : 0 ≤ D := (Nat.cast_nonneg X).trans hD
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hlo,_,hprime⟩ := (mem_primeBand (by positivity) hD0).mp q.property
    exact (mem_primeBand (by positivity) (by positivity)).mpr
      ⟨hlo, by exact_mod_cast (mem_keptRoughAlphabet q).mp hq,hprime⟩
  · intro hp
    obtain ⟨hlo,hup,hprime⟩ := (mem_primeBand (by positivity) (by positivity)).mp hp
    have hpQ : p ∈ initialRoughAlphabet X t D :=
      (mem_primeBand (by positivity) hD0).mpr ⟨hlo,hup.trans hD,hprime⟩
    exact Finset.mem_map.mpr ⟨⟨p,hpQ⟩,(mem_keptRoughAlphabet _).mpr (by exact_mod_cast hup),rfl⟩

/-- Uniform positive probability of all excluded atoms in any set being
absent. Uses the whole (X^t,X²] inverse-prime mass, independent of a later
window partition or smoothing thickness. -/
theorem eventual_rough_absence_product {t : ℝ} (ht : 0 < t) (ht2 : t < 2) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop,
      ∀ D : ℝ, 0 ≤ D → D ≤ (X : ℝ)^(2 : ℝ) →
        ∀ U : Finset (initialRoughAlphabet X t D),
          e ≤ ∏ p ∈ U, (1 - recipAtom p) := by
  let C := 2*(2-t)/t
  refine ⟨Real.exp (-2*C),Real.exp_pos _,?_⟩
  have h := tendsto_natCast_atTop_atTop.eventually (reciprocal_power_band_eventually ht ht2)
  filter_upwards [h] with X hX
  intro D hD hDX U
  let emb : initialRoughAlphabet X t D ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  let V := U.map emb
  have hSub : V ⊆ primeBand ((X : ℝ)^t) ((X : ℝ)^(2 : ℝ)) := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_map.mp hp
    obtain ⟨hlo,hup,hprime⟩ := (mem_primeBand (by positivity) hD).mp q.property
    exact (mem_primeBand (by positivity) (by positivity)).mpr ⟨hlo,hup.trans hDX,hprime⟩
  have hp (p : ℕ) (hp : p ∈ V) : p.Prime :=
    ((mem_primeBand (by positivity) (by positivity)).mp (hSub hp)).2.2
  have hR : ∑ p ∈ V, (1 : ℝ)/(p : ℝ) ≤ C :=
    (Finset.sum_le_sum_of_subset_of_nonneg hSub (by intros; positivity)).trans hX.2
  have hP := (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hR (by norm_num : (-2:ℝ) ≤ 0))).trans
    (prime_product_rough_bounds V hp).1
  simpa only [V, primeProduct, Finset.prod_map, recipAtom, emb, Function.Embedding.coeFn_mk] using hP

/-- Exact pre-resampling interface. In the reserve condition work directly
with the old allowed sets, retaining the same strict inequalities. -/
def ClippedRoughLaw (X : ℕ) (t D L B δ ρ : ℝ)
    (ν : Finset (initialRoughAlphabet X t D) → ℝ) : Prop :=
  (∀ U, 0 ≤ ν U) ∧ (∑ U, ν U) = 1 ∧
  (∀ U, ν U ≠ 0 → U ⊆ keptRoughAlphabet X t D ∧
    U.card ≤ ⌈(L*B)/t⌉₊ ∧ packetSize (logSize (X : ℝ)) U ≤ L*B ∧
    1+δ-(L-1)*B < (U.card : ℝ)-packetSize (logSize (X : ℝ)) U) ∧
  (∀ A, A ⊆ keptRoughAlphabet X t D → (∏ p ∈ A, (p.val : ℝ)) ≤ D →
    (∑ U, ν U * incidence A U) = ∏ p ∈ A, recipAtom p) ∧
  (∀ U, U ⊆ keptRoughAlphabet X t D →
    U ∈ allowed (logSize D) B δ → ρ * ∏ p ∈ U, recipAtom p ≤ ν U) ∧
  (∀ U, U ⊆ keptRoughAlphabet X t D →
    packetSize (logSize (X : ℝ)) U < B →
    1+δ < (U.card : ℝ)-packetSize (logSize (X : ℝ)) U →
      ρ * ∏ p ∈ U, recipAtom p ≤ ν U)

theorem clip_actual_prime_law {X : ℕ} {D L t B δ α e : ℝ}
    (hX : 1 < X) (hL : 1 ≤ L) (ht : 0 < t) (hD : D = (X : ℝ)^L)
    (hα : 0 ≤ α) (hPrimeProd : ∀ U : Finset (initialRoughAlphabet X t D),
      e ≤ ∏ p ∈ U, (1-recipAtom p))
    {q : Finset (initialRoughAlphabet X t D) → ℝ}
    (hq : PacketLaw (logSize D) recipAtom B δ α q) :
    ClippedRoughLaw X t D L B δ (α*e) (projectedLaw (keptRoughAlphabet X t D) q) := by
  classical
  let S := keptRoughAlphabet X t D
  let ν := projectedLaw S q
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans hx
  have hL0 : 0 < L := by linarith
  have hd : 1 < D := by
    rw [hD]
    exact Real.one_lt_rpow hx hL0
  have hpr (p : ℕ) (hp : p ∈ initialRoughAlphabet X t D) : p.Prime :=
    initialRoughAlphabet_prime X t D (by linarith) ⟨p,hp⟩
  have hEq : (fun p : initialRoughAlphabet X t D => L*logSize D p) = logSize (X : ℝ) :=
    funext (logSize_change_base hx hL0 hD)
  have hn (U : Finset (initialRoughAlphabet X t D)) :
      (0 : ℝ) ≤ ∏ p ∈ U, recipAtom p := Finset.prod_nonneg (by intros; unfold recipAtom; positivity)
  have hReserve (U : Finset (initialRoughAlphabet X t D)) (hU : U ⊆ S)
      (hAllow : U ∈ allowed (logSize D) B δ) :
      (α*e) * ∏ p ∈ U, recipAtom p ≤ ν U := by
    have h := projectedLaw_self_le S U hq.1 hU
    calc
      _ = α * ((∏ p ∈ U, recipAtom p)*e) := by ring
      _ ≤ α * ((∏ p ∈ U, recipAtom p) * ∏ p ∈ Uᶜ, (1-recipAtom p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hPrimeProd Uᶜ) (hn U)) hα
      _ ≤ q U := hq.2.2.2.1 U hAllow
      _ ≤ _ := h
  refine ⟨projectedLaw_nonneg S hq.1,projectedLaw_norm S hq.2.1,?_,?_,hReserve,?_⟩
  · intro U hU
    have h := projectedLaw_scaled_support S hq hL ht
      (fun p => by
        rw [logSize_change_base hx hL0 hD p]
        exact (packet_exponents_from_actual_cut hX (zero_lt_one.trans hd).le p).1)
      (fun p hp => by
        rw [logSize_change_base hx hL0 hD p]
        exact (packet_exponents_from_actual_cut hX (zero_lt_one.trans hd).le p).2 hp)
      hU
    rwa [hEq] at h
  · intro A hAS hA
    rw [projectedLaw_moment S A q hAS]
    apply hq.2.2.2.2
    rw [show packetSize (logSize D) A = _ from prime_packet_size _ hpr D A]
    apply (div_le_iff₀ (Real.log_pos hd)).mpr
    rw [one_mul]
    apply Real.log_le_log _ hA
    exact Finset.prod_pos (fun p _ => Nat.cast_pos.mpr (hpr p.val p.property).pos)
  · intro U hU hsz hgain
    apply hReserve U hU
    have hOld : 0 ≤ packetSize (logSize D) U := by
      apply sum_nonneg
      intro p _
      apply div_nonneg _ (Real.log_pos hd).le
      exact Real.log_nonneg (by exact_mod_cast (hpr p.val p.property).one_lt.le)
    have hSize : packetSize (logSize D) U ≤ packetSize (logSize (X : ℝ)) U := by
      rw [← hEq,packetSize_scale]
      nlinarith only [mul_nonneg (show 0 ≤ L-1 by linarith) hOld]
    apply mem_filter.mpr
    exact ⟨mem_univ _,hSize.trans_lt hsz,by linarith only [hSize,hgain]⟩

#print axioms initialRoughAlphabet_keep_map
#print axioms eventual_rough_absence_product
#print axioms clip_actual_prime_law


/-- The exact uniform R36 input used here, in the special case θ=1/p.
No statement of this proposition as true is required for this module. -/
def UniformDeletedReciprocalMargin (h B δ α : ℝ) : Prop :=
  ∀ᶠ D : ℝ in atTop, ∀ E : Finset ℕ,
    E ⊆ Nat.primesLE ⌊D^h⌋₊ →
      SignedPacketMargin
        (logSize D : ↥(Nat.primesLE ⌊D⌋₊ \ E) → ℝ)
        recipAtom B δ α

/-- Choose the positive uniform lower reserve coefficient before c and
before any bin refinement. If the R36 margin is eventually uniform under
deleting small primes, it produces the genuine R37 pre-resampling law. -/
theorem eventually_clipped_R37_law {h t B δ α : ℝ}
    (ht : 0 < t) (hth : t ≤ h) (ht2 : t < 2) (hα : 0 < α) (hα1 : α < 1)
    (hMargin : UniformDeletedReciprocalMargin h B δ α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      ∀ᶠ X : ℕ in atTop, ∃ ν,
        ClippedRoughLaw X t ((X : ℝ)^(1+c)) (1+c) B δ ρ ν := by
  obtain ⟨e,he,heEv⟩ := eventual_rough_absence_product ht ht2
  refine ⟨α*e,mul_pos hα he,?_⟩
  intro c hc hc1
  let L := 1+c
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 < L := by linarith
  have hL2 : L ≤ 2 := by dsimp [L]; linarith
  have htL : t ≤ L*h := by
    have hh := ht.trans_le hth
    nlinarith only [hth,mul_nonneg (show 0 ≤ L-1 by linarith) hh.le]
  have hDtop : Tendsto (fun X : ℕ => (X : ℝ)^L) atTop atTop :=
    (tendsto_rpow_atTop hL0).comp tendsto_natCast_atTop_atTop
  filter_upwards [heEv,hDtop.eventually hMargin,eventually_gt_atTop (1 : ℕ)] with X hprod hm hX
  let D := (X : ℝ)^L
  let E := Nat.primesLE ⌊(X : ℝ)^t⌋₊
  let Q := initialRoughAlphabet X t D
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans hx
  have hDX : D ≤ (X : ℝ)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le hL2
  have hD0 : 0 ≤ D := Real.rpow_nonneg hx0.le _
  have hE : E ⊆ Nat.primesLE ⌊D^h⌋₊ := by
    have hsc : (X : ℝ)^t ≤ D^h := by
      dsimp [D]
      rw [← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx.le htL
    intro p hp
    obtain ⟨hsize,hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hsize.trans (Nat.floor_mono hsc),hprime⟩
  have hQm : SignedPacketMargin
      (logSize D : Q → ℝ) recipAtom B δ α := hm E hE
  have hpr (p : ℕ) (hp : p ∈ Q) : p.Prime := initialRoughAlphabet_prime X t D hD0 ⟨p,hp⟩
  have hmin (p : Q) : 1/((p.val : ℝ)+1) ≤ recipAtom p :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr (hpr p.val p.property).pos) (by linarith)
  obtain ⟨q,hq,_⟩ := actual_prime_packet_law Q hpr D B δ α recipAtom hα hα1 hmin
    (fun _ => le_rfl) hQm
  exact ⟨projectedLaw (keptRoughAlphabet X t D) q,
    clip_actual_prime_law hX hL ht rfl hα.le (hprod D hD0 hDX) hq⟩

#print axioms eventually_clipped_R37_law


/-- Exact abbreviated moment tested by R37 bins: short additive X-height
1+c means the actual distinct-prime product does not exceed D. -/
theorem ClippedRoughLaw.moment_of_X_size {X : ℕ} {t D L B δ ρ : ℝ}
    {ν : Finset (initialRoughAlphabet X t D) → ℝ} (h : ClippedRoughLaw X t D L B δ ρ ν)
    (hX : 1 < X) (hD : D = (X : ℝ)^L) {A : Finset (initialRoughAlphabet X t D)}
    (hAS : A ⊆ keptRoughAlphabet X t D)
    (hs : packetSize (logSize (X : ℝ)) A ≤ L) :
    (∑ U, ν U * incidence A U) = ∏ p ∈ A, recipAtom p := by
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans hx
  have hd0 : 0 ≤ D := hD.symm ▸ Real.rpow_nonneg hx0.le _
  have hp (p : ℕ) (hp : p ∈ initialRoughAlphabet X t D) : p.Prime :=
    initialRoughAlphabet_prime X t D hd0 ⟨p,hp⟩
  have hprod : 0 < ∏ p ∈ A, (p.val : ℝ) := Finset.prod_pos
    (fun p _ => Nat.cast_pos.mpr (hp p.val p.property).pos)
  have hs' := hs
  rw [show packetSize (logSize (X : ℝ)) A = _ from prime_packet_size _ hp (X : ℝ) A] at hs'
  apply h.2.2.2.1 A hAS
  refine le_trans ?_ hD.symm.le
  apply (Real.log_le_log_iff hprod (Real.rpow_pos_of_pos hx0 _)).mp
  rw [Real.log_rpow hx0]
  exact (div_le_iff₀ (Real.log_pos hx)).mp hs'

#print axioms ClippedRoughLaw.moment_of_X_size


/-- The form of the R36 margin matching its exact integer-level
quantifier. A larger fixed B is handled by the existing monotonicity. -/
def UniformDeletedReciprocalMarginNat (h B δ α : ℝ) : Prop :=
  ∀ᶠ D : ℕ in atTop, ∀ E : Finset ℕ,
    E ⊆ Nat.primesLE ⌊(D : ℝ)^h⌋₊ →
      SignedPacketMargin
        (logSize (D : ℝ) : ↥(Nat.primesLE D \ E) → ℝ)
        recipAtom B δ α

/-- The corresponding finite law itself, i.e. the conclusion of the
original R36 finite proposition specialized to reciprocal probabilities. -/
def UniformDeletedReciprocalPacketLawNat (h B δ α : ℝ) : Prop :=
  ∀ᶠ D : ℕ in atTop, ∀ E : Finset ℕ,
    E ⊆ Nat.primesLE ⌊(D : ℝ)^h⌋₊ →
      ∃ q, PacketLaw (logSize (D : ℝ) : ↥(Nat.primesLE D \ E) → ℝ) recipAtom B δ α q

theorem UniformDeletedReciprocalMarginNat.to_law {h B δ α : ℝ}
    (hMargin : UniformDeletedReciprocalMarginNat h B δ α) (hα : 0 < α) (hα1 : α < 1) :
    UniformDeletedReciprocalPacketLawNat h B δ α := by
  filter_upwards [hMargin] with D hD
  intro E hE
  let Q := Nat.primesLE D \ E
  have hp (p : ℕ) (hp : p ∈ Q) : p.Prime :=
    (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hmin (p : Q) : 1/((p.val : ℝ)+1) ≤ recipAtom p :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr (hp p.val p.property).pos) (by linarith)
  obtain ⟨q,hq,_⟩ := actual_prime_packet_law Q hp (D : ℝ) B δ α recipAtom hα hα1 hmin
    (fun _ => le_rfl) (hD E hE)
  exact ⟨q,hq⟩

/-- The actual original D=ceil(X^(1+c)), with the slight enlargement due
to ceil accounted for. The short tests extend to positive window width c
and the loss incurred in H is at most 2cB. -/
theorem eventually_clipped_R37_law_nat_of_law {h t B δ α : ℝ}
    (ht : 0 < t) (hth : t ≤ h) (ht2 : t < 2) (hα : 0 < α)
    (hLaw : UniformDeletedReciprocalPacketLawNat h B δ α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ c : ℝ, 0 < c → c ≤ 1/2 →
      ∀ᶠ X : ℕ in atTop,
        let D : ℕ := ⌈(X : ℝ)^(1+c)⌉₊
        let L : ℝ := Real.log (D : ℝ)/Real.log (X : ℝ)
        1+c ≤ L ∧ L ≤ 1+2*c ∧ (D : ℝ) = (X : ℝ)^L ∧
        ∃ ν, ClippedRoughLaw X t D L B δ ρ ν := by
  obtain ⟨e,he,heEv⟩ := eventual_rough_absence_product ht ht2
  refine ⟨α*e,mul_pos hα he,?_⟩
  intro c hc hc1
  let D (X : ℕ) : ℕ := ⌈(X : ℝ)^(1+c)⌉₊
  have hExp := (tendsto_rpow_atTop (show 0 < 1+c by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hDtop : Tendsto D atTop atTop := by
    refine tendsto_atTop.mpr (fun k => ?_)
    filter_upwards [hExp.eventually_ge_atTop (k : ℝ)] with x hx
    exact_mod_cast hx.trans (Nat.le_ceil ((x : ℝ)^(1+c)))
  have hroom := ((tendsto_rpow_atTop hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [heEv,hDtop.eventually hLaw,eventually_gt_atTop (1 : ℕ),hroom]
    with X hprod hm hX hroom
  let L : ℝ := Real.log (D X : ℝ)/Real.log (X : ℝ)
  let E := Nat.primesLE ⌊(X : ℝ)^t⌋₊
  let Q := initialRoughAlphabet X t (D X : ℝ)
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have hPow1 : 1 < (X : ℝ)^(1+c) := Real.one_lt_rpow hx (by linarith)
  have hlo : (X : ℝ)^(1+c) ≤ (D X : ℝ) := Nat.le_ceil _
  have hd1 : 1 < (D X : ℝ) := hPow1.trans_le hlo
  have hd0 : 0 ≤ (D X : ℝ) := Nat.cast_nonneg _
  have hhi : (D X : ℝ) ≤ (X : ℝ)^(1+2*c) := calc
    _ ≤ (X : ℝ)^(1+c)+1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ 2*(X : ℝ)^(1+c) := by linarith only [hPow1]
    _ ≤ (X : ℝ)^c * (X : ℝ)^(1+c) :=
      mul_le_mul_of_nonneg_right hroom (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0,show c + (1+c) = 1+2*c by ring]
  have hLow : 1+c ≤ L := by
    apply (le_div_iff₀ hlog).mpr
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (by positivity) hlo
  have hHigh : L ≤ 1+2*c := by
    apply (div_le_iff₀ hlog).mpr
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (zero_lt_one.trans hd1) hhi
  have hL : 1 ≤ L := by linarith
  have hDL : (D X : ℝ) = (X : ℝ)^L := by
    apply (Real.log_injOn_pos (zero_lt_one.trans hd1) (Real.rpow_pos_of_pos hx0 _))
    rw [Real.log_rpow hx0]
    dsimp [L]
    field_simp [hlog.ne']
  have hDX : (D X : ℝ) ≤ (X : ℝ)^(2 : ℝ) :=
    hhi.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
  have htH : t ≤ L*h := by
    nlinarith only [hth,mul_nonneg (show 0 ≤ L-1 by linarith) (ht.le.trans hth)]
  have hDel : E ⊆ Nat.primesLE ⌊(D X : ℝ)^h⌋₊ := by
    have he : (X : ℝ)^t ≤ (D X : ℝ)^h := calc
      _ ≤ (X : ℝ)^(L*h) := Real.rpow_le_rpow_of_exponent_le hx.le htH
      _ = ((X : ℝ)^L) ^ h := Real.rpow_mul hx0.le _ _
      _ = _ := congrArg (fun y : ℝ => y^h) hDL.symm
    intro p hp
    obtain ⟨hsize,hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hsize.trans (Nat.floor_mono he),hprime⟩
  have hQ : Q = Nat.primesLE (D X) \ E := by
    change (Nat.primesLE ⌊(D X : ℝ)⌋₊ \ E) = _
    rw [Nat.floor_natCast]
  have hRaw : ∃ q, PacketLaw (logSize (D X : ℝ) : ↥Q → ℝ) recipAtom B δ α q := by
    rw [hQ]
    exact hm E hDel
  obtain ⟨q,hq⟩ := hRaw
  exact ⟨hLow,hHigh,hDL,projectedLaw (keptRoughAlphabet X t (D X : ℝ)) q,
    clip_actual_prime_law hX hL ht hDL hα.le (hprod (D X : ℝ) hd0 hDX) hq⟩

/-- For consumers which have the stronger R36 signed-margin formulation
rather than a preconstructed law. -/
theorem eventually_clipped_R37_law_nat {h t B δ α : ℝ}
    (ht : 0 < t) (hth : t ≤ h) (ht2 : t < 2) (hα : 0 < α) (hα1 : α < 1)
    (hMargin : UniformDeletedReciprocalMarginNat h B δ α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ c : ℝ, 0 < c → c ≤ 1/2 →
      ∀ᶠ X : ℕ in atTop,
        let D : ℕ := ⌈(X : ℝ)^(1+c)⌉₊
        let L : ℝ := Real.log (D : ℝ)/Real.log (X : ℝ)
        1+c ≤ L ∧ L ≤ 1+2*c ∧ (D : ℝ) = (X : ℝ)^L ∧
        ∃ ν, ClippedRoughLaw X t D L B δ ρ ν :=
  eventually_clipped_R37_law_nat_of_law ht hth ht2 hα (hMargin.to_law hα hα1)

#print axioms UniformDeletedReciprocalMarginNat.to_law
#print axioms eventually_clipped_R37_law_nat_of_law
#print axioms eventually_clipped_R37_law_nat

end GreavesPacketLaw
