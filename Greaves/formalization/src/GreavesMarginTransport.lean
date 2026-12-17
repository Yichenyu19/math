import GreavesSignMean
import GreavesR37ClippedLaw
import GreavesCanonicalBases

/-! Relabel the finite signed margin from subtype-valued tests to the actual
integer-indexed coefficient sums used by the sign and compactness steps. -/
noncomputable section
namespace GreavesMertens
open Finset Filter GreavesPacketLaw GreavesReserves
open scoped BigOperators Topology
set_option maxHeartbeats 1800000

theorem alphabet_map_range (Q : Finset ℕ) :
    (univ : Finset ↥Q).map (primeAlphabet Q) = Q := by
  ext p
  exact ⟨fun h => by obtain ⟨q,_,rfl⟩ := mem_map.mp h; exact q.property,
    fun h => mem_map.mpr ⟨⟨p,h⟩,mem_univ _,rfl⟩⟩

theorem alphabet_lift_map (Q : Finset ℕ) (T : Finset ↥Q) :
    alphabetLift Q (T.map (primeAlphabet Q)) = T := by
  ext p
  rw [mem_alphabetLift]
  constructor
  · intro h
    obtain ⟨q,hq,hq'⟩ := mem_map.mp h
    exact (show q = p from Subtype.ext hq') ▸ hq
  · exact fun h => mem_map.mpr ⟨p,h,rfl⟩

theorem powerset_map_exact {P Q : Type*} (f : P ↪ Q) (T : Finset P) :
    (T.map f).powerset = T.powerset.map (Finset.mapEmbedding f).toEmbedding := by
  classical
  ext A
  constructor
  · intro hA
    let B := T.filter (fun p => f p ∈ A)
    have h : B.map f = A := by
      ext p
      constructor
      · intro hp
        obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
        exact (mem_filter.mp hq).2
      · intro hp
        obtain ⟨q,hq,he⟩ := mem_map.mp ((mem_powerset.mp hA) hp)
        exact mem_map.mpr ⟨q,mem_filter.mpr ⟨hq,he ▸ hp⟩,he⟩
    exact mem_map.mpr ⟨B,mem_powerset.mpr (filter_subset _ _),h⟩
  · intro hA
    obtain ⟨B,hB,rfl⟩ := mem_map.mp hA
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hB))

def nativeMarginCoefficient {D : ℝ} {Q : Finset ℕ}
    (a : ShortTests (logSize D : ↥Q → ℝ) → ℝ) (A : Finset ℕ) : ℝ :=
  if h : GreavesPacketLaw.packetSize (logSize D) (alphabetLift Q A) ≤ 1
  then a ⟨alphabetLift Q A,h⟩ else 0

theorem nativePacketSize_map (D : ℝ) (Q : Finset ℕ) (T : Finset ↥Q) :
    packetSize (primePosition D) (T.map (primeAlphabet Q)) =
      GreavesPacketLaw.packetSize (logSize D) T := by
  unfold packetSize GreavesPacketLaw.packetSize
  rw [sum_map]
  rfl

theorem native_margin_kernel_map {D : ℝ} {Q : Finset ℕ}
    (a : ShortTests (logSize D : ↥Q → ℝ) → ℝ) (T : Finset ↥Q) :
    coefficientKernel (nativeMarginCoefficient a) (T.map (primeAlphabet Q)) = packetTest (logSize D) a T := by
  classical
  unfold coefficientKernel
  rw [powerset_map_exact,sum_map]
  change (∑ A ∈ T.powerset,nativeMarginCoefficient a (A.map (primeAlphabet Q))) = _
  simp only [nativeMarginCoefficient,alphabet_lift_map]
  unfold packetTest GreavesSeparation.test incidence
  let f (A : Finset ↥Q) :=
    if h : GreavesPacketLaw.packetSize (logSize D) A ≤ 1
      then a ⟨A,h⟩ * (if A ⊆ T then 1 else 0) else 0
  have he : (univ.filter fun A : Finset ↥Q => A ⊆ T) = T.powerset := by ext A; simp
  calc
    _ = ∑ A ∈ univ.filter (fun A : Finset ↥Q => A ⊆ T), f A := by
      rw [he]
      apply sum_congr rfl
      intro A hA
      simp only [mem_powerset] at hA
      simp [f,hA]
    _ = ∑ A : Finset ↥Q, f A := by
      rw [sum_filter]
      apply sum_congr rfl
      intro A _
      by_cases h : A ⊆ T <;> simp [f,h]
    _ = ∑ A ∈ univ.filter (fun A : Finset ↥Q => GreavesPacketLaw.packetSize (logSize D) A ≤ 1), f A := by
      rw [sum_filter]
      apply sum_congr rfl
      intro A _
      by_cases h : GreavesPacketLaw.packetSize (logSize D) A ≤ 1 <;> simp [f,h]
    _ = _ := by
      rw [Finset.sum_subtype _ (p := fun A : Finset ↥Q => GreavesPacketLaw.packetSize (logSize D) A ≤ 1)
        (fun A => by simp) f]
      apply sum_congr rfl
      intro A _
      simp [f,A.property]

theorem bernoulli_eq_norm_odds {P : Type*} [Fintype P] [DecidableEq P]
    (θ : P → ℝ) (hθ : ∀ p, θ p < 1) (T : Finset P) :
    bernoulliMass θ T = (∏ p : P,(1-θ p))*(∏ p ∈ T, θ p/(1-θ p)) := by
  classical
  unfold bernoulliMass
  rw [← prod_mul_prod_compl T (fun p => 1-θ p)]
  rw [mul_right_comm,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro p hp
  field_simp [sub_ne_zero.mpr (hθ p).ne']

theorem native_signed_margin_counterexample {D : ℕ} {Q : Finset ℕ} {B δ α : ℝ}
    (hQ : ∀ p ∈ Q, p.Prime)
    (a : ShortTests (logSize (D : ℝ) : ↥Q → ℝ) → ℝ)
    (hsign : ∀ T ∈ allowed (logSize (D : ℝ)) B δ,
      packetTest (logSize (D : ℝ)) a T ≤ 0)
    (hviolate : -α*(∑ T, bernoulliMass (recipAtom : ↥Q → ℝ) T*|packetTest (logSize (D : ℝ)) a T|) <
      ∑ T, bernoulliMass (recipAtom : ↥Q → ℝ) T*packetTest (logSize (D : ℝ)) a T) :
    let c := nativeMarginCoefficient a
    let θ : ℕ → ℝ := fun p => 1/(p : ℝ)
    (∀ A ⊆ Q, 1 < packetSize (primePosition (D : ℝ)) A → c A = 0) ∧
    (∀ A ⊆ Q, packetSize (primePosition (D : ℝ)) A < B →
      1+δ < (A.card:ℝ)-packetSize (primePosition (D : ℝ)) A → coefficientKernel c A ≤ 0) ∧
    -α*packetNorm Q (odds θ) (coefficientKernel c) < smallKernelMean Q (odds θ) c := by
  classical
  let c := nativeMarginCoefficient a
  let θ : ℕ → ℝ := fun p => 1/(p : ℝ)
  let Z := ∏ p : ↥Q,(1-recipAtom p)
  have hθ (p : ↥Q) : recipAtom p < 1 := by
    have h2 : (2:ℝ) ≤ p.val := by exact_mod_cast (hQ p.val p.property).two_le
    have hp : (0:ℝ) < p.val := by linarith
    unfold recipAtom
    exact (div_lt_one hp).mpr (by linarith)
  have hZ : 0 < Z := prod_pos fun p _ => sub_pos.mpr (hθ p)
  have hmap (A : Finset ℕ) (hA : A ⊆ Q) :
      (alphabetLift Q A).map (primeAlphabet Q) = A := alphabetLift_map Q A hA
  refine ⟨?_,?_,?_⟩
  · intro A hA hSize
    have h := nativePacketSize_map (D : ℝ) Q (alphabetLift Q A)
    rw [hmap A hA] at h
    unfold nativeMarginCoefficient
    exact dite_eq_right (not_le_of_gt (h ▸ hSize))
  · intro A hA hSize hGain
    have h := nativePacketSize_map (D : ℝ) Q (alphabetLift Q A)
    have hc : (alphabetLift Q A).card = A.card := by
      rw [← card_map (primeAlphabet Q),hmap A hA]
    rw [hmap A hA] at h
    have hh := native_margin_kernel_map a (alphabetLift Q A)
    rw [hmap A hA] at hh
    rw [hh]
    exact hsign _ (mem_filter.mpr ⟨mem_univ _,h ▸ hSize,by rwa [← h,hc]⟩)
  · let e := primeAlphabet Q
    have hSet : Q.powerset = (univ : Finset (Finset ↥Q)).map (Finset.mapEmbedding e).toEmbedding := by
      calc
        _ = ((univ : Finset ↥Q).map e).powerset := congrArg Finset.powerset (alphabet_map_range Q).symm
        _ = _ := by rw [powerset_map_exact,powerset_univ]
    have hSum (f : ℝ → ℝ) :
        (∑ T : Finset ↥Q, bernoulliMass (recipAtom : ↥Q → ℝ) T*f (packetTest (logSize (D : ℝ)) a T)) =
        Z*(∑ T ∈ Q.powerset, packetWeight (odds θ) T*f (coefficientKernel c T)) := by
      rw [hSet,sum_map,mul_sum]
      apply sum_congr rfl
      intro T _
      rw [bernoulli_eq_norm_odds _ hθ, mul_assoc]
      congr 1
      change _ = packetWeight (odds θ) (T.map e)*f (coefficientKernel c (T.map e))
      rw [native_margin_kernel_map]
      unfold packetWeight
      rw [prod_map]
      rfl
    have h1 := hSum abs
    have h2 := hSum id
    dsimp only [id] at h2
    rw [h1,h2] at hviolate
    change -α*(Z*packetNorm Q (odds θ) (coefficientKernel c)) <
      Z*smallKernelMean Q (odds θ) c at hviolate
    by_contra! hneg
    have hh := mul_le_mul_of_nonneg_left hneg hZ.le
    nlinarith only [hviolate,hh]

theorem native_signed_general_counterexample {D : ℕ} {Q : Finset ℕ} {B δ α : ℝ}
    (θ : ℕ → ℝ) (hθ : ∀ p ∈ Q, θ p < 1)
    (a : ShortTests (logSize (D : ℝ) : ↥Q → ℝ) → ℝ)
    (hsign : ∀ T ∈ allowed (logSize (D : ℝ)) B δ,
      packetTest (logSize (D : ℝ)) a T ≤ 0)
    (hviolate : -α*(∑ T, bernoulliMass (fun p : ↥Q => θ p.val) T*|packetTest (logSize (D : ℝ)) a T|) <
      ∑ T, bernoulliMass (fun p : ↥Q => θ p.val) T*packetTest (logSize (D : ℝ)) a T) :
    let c := nativeMarginCoefficient a
    (∀ A ⊆ Q, 1 < packetSize (primePosition (D : ℝ)) A → c A = 0) ∧
    (∀ A ⊆ Q, packetSize (primePosition (D : ℝ)) A < B →
      1+δ < (A.card:ℝ)-packetSize (primePosition (D : ℝ)) A → coefficientKernel c A ≤ 0) ∧
    -α*packetNorm Q (odds θ) (coefficientKernel c) < smallKernelMean Q (odds θ) c := by
  classical
  let c := nativeMarginCoefficient a
  let Z := ∏ p : ↥Q,(1-θ p.val)
  have hθ' (p : ↥Q) : θ p.val < 1 := hθ p.val p.property
  have hZ : 0 < Z := prod_pos fun p _ => sub_pos.mpr (hθ' p)
  have hmap (A : Finset ℕ) (hA : A ⊆ Q) :
      (alphabetLift Q A).map (primeAlphabet Q) = A := alphabetLift_map Q A hA
  refine ⟨?_,?_,?_⟩
  · intro A hA hSize
    have h := nativePacketSize_map (D : ℝ) Q (alphabetLift Q A)
    rw [hmap A hA] at h
    unfold nativeMarginCoefficient
    exact dite_eq_right (not_le_of_gt (h ▸ hSize))
  · intro A hA hSize hGain
    have h := nativePacketSize_map (D : ℝ) Q (alphabetLift Q A)
    have hc : (alphabetLift Q A).card = A.card := by
      rw [← card_map (primeAlphabet Q),hmap A hA]
    rw [hmap A hA] at h
    have hh := native_margin_kernel_map a (alphabetLift Q A)
    rw [hmap A hA] at hh
    rw [hh]
    exact hsign _ (mem_filter.mpr ⟨mem_univ _,h ▸ hSize,by rwa [← h,hc]⟩)
  · let e := primeAlphabet Q
    have hSet : Q.powerset = (univ : Finset (Finset ↥Q)).map (Finset.mapEmbedding e).toEmbedding := by
      calc
        _ = ((univ : Finset ↥Q).map e).powerset := congrArg Finset.powerset (alphabet_map_range Q).symm
        _ = _ := by rw [powerset_map_exact,powerset_univ]
    have hSum (f : ℝ → ℝ) :
        (∑ T : Finset ↥Q, bernoulliMass (fun p : ↥Q => θ p.val) T*f (packetTest (logSize (D : ℝ)) a T)) =
        Z*(∑ T ∈ Q.powerset, packetWeight (odds θ) T*f (coefficientKernel c T)) := by
      rw [hSet,sum_map,mul_sum]
      apply sum_congr rfl
      intro T _
      rw [bernoulli_eq_norm_odds _ hθ', mul_assoc]
      congr 1
      change _ = packetWeight (odds θ) (T.map e)*f (coefficientKernel c (T.map e))
      rw [native_margin_kernel_map]
      unfold packetWeight
      rw [prod_map]
      rfl
    have h1 := hSum abs
    have h2 := hSum id
    dsimp only [id] at h2
    rw [h1,h2] at hviolate
    change -α*(Z*packetNorm Q (odds θ) (coefficientKernel c)) <
      Z*smallKernelMean Q (odds θ) c at hviolate
    by_contra! hneg
    have hh := mul_le_mul_of_nonneg_left hneg hZ.le
    nlinarith only [hviolate,hh]


end GreavesMertens
#print axioms GreavesMertens.native_margin_kernel_map
#print axioms GreavesMertens.native_signed_margin_counterexample
#print axioms GreavesMertens.native_signed_general_counterexample
