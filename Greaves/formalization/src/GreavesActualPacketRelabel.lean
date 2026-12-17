import GreavesR37ClippedLaw
import GreavesPowerStateCutoff

open Finset
open scoped BigOperators
namespace GreavesPacketLaw
noncomputable section
set_option maxHeartbeats 1300000

def physicalPacketEmbedding (P : Finset ℕ) : Finset P ↪ Finset ℕ :=
  (Finset.mapEmbedding (Function.Embedding.subtype (· ∈ P))).toEmbedding

def physicalLift (P T : Finset ℕ) : Finset P := T.subtype (· ∈ P)

def physicalLaw (P : Finset ℕ) (q : Finset P → ℝ) (T : Finset ℕ) : ℝ :=
  if T ⊆ P then q (physicalLift P T) else 0

def physicalLogSize (D : ℕ) (T : Finset ℕ) : ℝ :=
  ∑ p ∈ T, Real.log (p:ℝ) / Real.log (D:ℝ)

theorem physicalPacketEmbedding_subset (P : Finset ℕ) (T : Finset P) :
    physicalPacketEmbedding P T ⊆ P := by
  intro p hp
  change p ∈ T.map (Function.Embedding.subtype (· ∈ P)) at hp
  exact T.property_of_mem_map_subtype hp

theorem physicalLift_right {P T : Finset ℕ} (hT : T ⊆ P) :
    physicalPacketEmbedding P (physicalLift P T) = T :=
  Finset.subtype_map_of_mem hT

@[simp] theorem physicalLift_left (P : Finset ℕ) (T : Finset P) :
    physicalLift P (physicalPacketEmbedding P T) = T := by
  apply (physicalPacketEmbedding P).injective
  exact physicalLift_right (physicalPacketEmbedding_subset P T)

@[simp] theorem physicalLaw_map (P : Finset ℕ) (q : Finset P → ℝ) (T : Finset P) :
    physicalLaw P q (physicalPacketEmbedding P T) = q T := by
  rw [physicalLaw,if_pos (physicalPacketEmbedding_subset P T),physicalLift_left]

theorem physicalPowerset_map (P : Finset ℕ) :
    P.powerset = Finset.univ.map (physicalPacketEmbedding P) := by
  ext T
  simp only [Finset.mem_powerset,Finset.mem_map,Finset.mem_univ,true_and]
  exact ⟨fun h => ⟨physicalLift P T,physicalLift_right h⟩,
    fun ⟨T',he⟩ => he ▸ physicalPacketEmbedding_subset P T'⟩

theorem physicalLift_subset_iff {P T : Finset ℕ} (hT : T ⊆ P) (A : Finset P) :
    physicalLift P T ⊆ A ↔ T ⊆ physicalPacketEmbedding P A := by
  have he : physicalPacketEmbedding P (physicalLift P T) = T := physicalLift_right hT
  calc
    _ ↔ physicalPacketEmbedding P (physicalLift P T) ⊆ physicalPacketEmbedding P A :=
      Finset.map_subset_map.symm
    _ ↔ _ := by rw [he]

theorem physical_packetLogSize (P : Finset ℕ) (D : ℕ) (A : Finset P) :
    packetSize (logSize (D:ℝ)) A = physicalLogSize D (physicalPacketEmbedding P A) := by
  unfold packetSize physicalLogSize
  change _ = ∑ p ∈ A.map (Function.Embedding.subtype (· ∈ P)), Real.log (p:ℝ)/Real.log (D:ℝ)
  rw [Finset.sum_map]
  rfl

theorem physical_logSize_eq_log_prod {D : ℕ} {P T : Finset ℕ}
    (hP : P ⊆ Nat.primesLE D) (hT : T ⊆ P) :
    physicalLogSize D T = Real.log (∏ p ∈ T, (p:ℝ))/Real.log (D:ℝ) := by
  unfold physicalLogSize
  rw [Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE (hP (hT hp))).ne_zero)]
  simp [div_eq_mul_inv,Finset.sum_mul]

theorem physical_short {D : ℕ} {P T : Finset ℕ} (hD : 2 ≤ D)
    (hP : P ⊆ Nat.primesLE D) (hT : T ⊆ P) (ht : ∏ p ∈ T, p ≤ D) :
    physicalLogSize D T ≤ 1 := by
  rw [physical_logSize_eq_log_prod hP hT]
  have hd : 1 < (D:ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hpos : 0 < ∏ p ∈ T, (p:ℝ) := Finset.prod_pos (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primesLE (hP (hT hp))).pos)
  have hCast : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (D:ℝ) := by exact_mod_cast ht
  have hCast' : (∏ p ∈ T, (p:ℝ)) ≤ (D:ℝ) := by simpa only [Nat.cast_prod] using hCast
  exact (div_le_iff₀ (Real.log_pos hd)).mpr (by
    simpa only [one_mul] using Real.log_le_log hpos hCast')

theorem physicalLaw_moment {D : ℕ} {P T : Finset ℕ} {θ : ℕ → ℝ} {B δ α : ℝ}
    {q : Finset P → ℝ}
    (hq : PacketLaw (logSize (D:ℝ)) (fun p : P => θ p.val) B δ α q)
    (hD : 2 ≤ D) (hP : P ⊆ Nat.primesLE D) (hT : T ⊆ P) (hLe : ∏ p ∈ T, p ≤ D) :
    (∑ U ∈ P.powerset.filter (fun U => T ⊆ U), physicalLaw P q U) = ∏ p ∈ T, θ p := by
  classical
  let S := physicalLift P T
  have hS : packetSize (logSize (D:ℝ)) S ≤ 1 := by
    rw [physical_packetLogSize,physicalLift_right hT]
    exact physical_short hD hP hT hLe
  have h := hq.2.2.2.2 S hS
  unfold incidence at h
  simp_rw [mul_ite,mul_one,mul_zero] at h
  rw [Finset.sum_filter,physicalPowerset_map,Finset.sum_map]
  simp only [physicalLaw_map,← physicalLift_subset_iff hT]
  change (∑ U : Finset P, if S ⊆ U then q U else 0) = ∏ p ∈ T, θ p
  rw [h]
  conv_rhs => rw [← physicalLift_right hT]
  change (∏ p ∈ S, θ p.val) = ∏ p ∈ S.map (Function.Embedding.subtype (· ∈ P)), θ p
  rw [Finset.prod_map]
  rfl

theorem physical_bernoulli_absence {D : ℕ} {P : Finset ℕ} {θ : ℕ → ℝ}
    (hD : 2 ≤ D) (hP : P ⊆ Nat.primesLE D)
    (hθ : ∀ p ∈ P, θ p ≤ 1/(p:ℝ)) :
    GreavesPowerState.reserveConstant / Real.log (D:ℝ) ≤ ∏ p ∈ P, (1-θ p) := by
  have hd : (2:ℝ) ≤ D := by exact_mod_cast hD
  have hB := (GreavesMertens.smallPrimeProduct_mertens hd).1
  unfold GreavesMertens.smallPrimeProduct GreavesMertens.primeProduct at hB
  rw [Nat.floor_natCast] at hB
  change GreavesPowerState.reserveConstant / Real.log (D:ℝ) ≤
    ∏ p ∈ Nat.primesLE D, (1-1/(p:ℝ)) at hB
  refine hB.trans (?_ : (∏ p ∈ Nat.primesLE D, (1-1/(p:ℝ))) ≤ ∏ p ∈ P, (1-θ p))
  have hp (p : ℕ) (hp : p ∈ Nat.primesLE D) : 0 ≤ 1-1/(p:ℝ) := by
    have hh := Nat.prime_of_mem_primesLE hp
    apply sub_nonneg.mpr
    exact (div_le_one (by exact_mod_cast hh.pos)).mpr (by exact_mod_cast hh.one_lt.le)
  refine (Finset.prod_le_prod_of_subset_of_le_one₀ hP hp
    (fun _ _ _ => sub_le_self _ (by positivity))).trans ?_
  exact Finset.prod_le_prod₀ (fun p hp' => hp p (hP hp')) (fun p hp' => sub_le_sub_left (hθ p hp') 1)

theorem physical_bernoulli_reserve {D : ℕ} {P : Finset ℕ} {θ : ℕ → ℝ}
    (hD : 2 ≤ D) (hP : P ⊆ Nat.primesLE D)
    (hθ : ∀ p ∈ P, 1/((p:ℝ)+1) ≤ θ p ∧ θ p ≤ 1/(p:ℝ)) (A : Finset P) :
    (GreavesPowerState.reserveConstant / Real.log (D:ℝ)) *
      (∏ p ∈ A, 1/(p.val:ℝ)) ≤ bernoulliMass (fun p : P => θ p.val) A := by
  let x (p : P) : ℝ := 1/(p.val:ℝ)
  let z (p : P) : ℝ := 1-θ p.val
  have hpos (p : P) : 0 < (p.val:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primesLE (hP p.property)).pos
  have hz (p : P) : 0 ≤ z p := sub_nonneg.mpr <| (hθ _ p.property).2.trans <|
    (div_le_one (hpos p)).mpr (by exact_mod_cast (Nat.prime_of_mem_primesLE (hP p.property)).one_lt.le)
  have hx (p : P) : 0 ≤ x p := div_nonneg zero_le_one (hpos p).le
  have hle (p : P) : x p*z p ≤ θ p.val := by
    have hh := (div_le_iff₀ (show 0 < (p.val:ℝ)+1 by linarith [hpos p])).mp (hθ _ p.property).1
    unfold x z
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (hpos p)]
    nlinarith only [hh]
  have hA : GreavesPowerState.reserveConstant / Real.log (D:ℝ) ≤ ∏ p : P, z p := by
    have hh := physical_bernoulli_absence hD hP (fun p hp => (hθ p hp).2)
    have e : (∏ p : P, z p) = ∏ p ∈ P, (1-θ p) := by
      unfold z
      rw [← Finset.prod_attach P (fun p => 1-θ p)]
      rw [Finset.univ_eq_attach P]
    rwa [e]
  change _ ≤ (∏ p ∈ A, θ p.val) * ∏ p ∈ Aᶜ, z p
  calc
    _ ≤ (∏ p, z p) * ∏ p ∈ A, x p := mul_le_mul_of_nonneg_right hA (Finset.prod_nonneg fun p _ => hx p)
    _ = (∏ p ∈ A, x p*z p) * ∏ p ∈ Aᶜ, z p := by
      rw [Finset.prod_mul_distrib,mul_assoc,Finset.prod_mul_prod_compl A z]
      exact mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
      (fun p _ => mul_nonneg (hx p) (hz p)) (fun p _ => hle p))
      (Finset.prod_nonneg fun p _ => hz p)

structure PhysicalPrimePacketLaw (D : ℕ) (P : Finset ℕ) (θ : ℕ → ℝ) (B δ α : ℝ)
    (w : Finset ℕ → ℝ) : Prop where
  nonneg : ∀ T, 0 ≤ w T
  mass : ∑ T ∈ P.powerset, w T = 1
  moment : ∀ T ⊆ P, (∏ p ∈ T, p) ≤ D →
    (∑ U ∈ P.powerset.filter (fun U => T ⊆ U), w U) = ∏ p ∈ T, θ p
  positive : ∀ T, 0 < w T → T ⊆ P ∧
    physicalLogSize D T < B ∧ 1+δ < (T.card:ℝ)-physicalLogSize D T
  reserve : ∀ T ⊆ P, physicalLogSize D T < B → 1+δ < (T.card:ℝ)-physicalLogSize D T →
    α * GreavesPowerState.reserveConstant / (Real.log (D:ℝ)*(∏ p ∈ T, (p:ℝ))) ≤ w T

theorem physicalLaw_of_PacketLaw {D : ℕ} {P : Finset ℕ} {θ : ℕ → ℝ} {B δ α : ℝ}
    {q : Finset P → ℝ}
    (hq : PacketLaw (logSize (D:ℝ)) (fun p : P => θ p.val) B δ α q)
    (hD : 2 ≤ D) (hP : P ⊆ Nat.primesLE D) (hα : 0 ≤ α)
    (hθ : ∀ p ∈ P, 1/((p:ℝ)+1) ≤ θ p ∧ θ p ≤ 1/(p:ℝ)) :
    PhysicalPrimePacketLaw D P θ B δ α (physicalLaw P q) := by
  refine ⟨?_,?_,fun T hT hLe => physicalLaw_moment hq hD hP hT hLe,?_,?_⟩
  · intro T
    unfold physicalLaw
    split
    · exact hq.1 _
    · exact le_rfl
  · rw [physicalPowerset_map,Finset.sum_map]
    simpa only [physicalLaw_map] using hq.2.1
  · intro T hT
    have hsub : T ⊆ P := by
      by_contra hh
      rw [physicalLaw,if_neg hh] at hT
      exact (lt_irrefl _ hT)
    refine ⟨hsub,?_⟩
    have hAl : physicalLift P T ∈ allowed (logSize (D:ℝ)) B δ := by
      by_contra h
      rw [physicalLaw,if_pos hsub,hq.2.2.1 _ h] at hT
      exact (lt_irrefl _ hT)
    have hA := (Finset.mem_filter.mp hAl).2
    have hc : (physicalLift P T).card = T.card := by
      calc
        _ = (physicalPacketEmbedding P (physicalLift P T)).card :=
          (Finset.card_map (Function.Embedding.subtype (· ∈ P))).symm
        _ = _ := congrArg Finset.card (physicalLift_right hsub)
    rw [physical_packetLogSize,physicalLift_right hsub,hc] at hA
    exact hA
  · intro T hT hSize hdef
    let A := physicalLift P T
    have hc : A.card = T.card := by
      calc
        _ = (physicalPacketEmbedding P A).card := (Finset.card_map _).symm
        _ = _ := congrArg Finset.card (physicalLift_right hT)
    have hA : A ∈ allowed (logSize (D:ℝ)) B δ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [physical_packetLogSize,physicalLift_right hT,hc]
      exact ⟨hSize,hdef⟩
    have hr := physical_bernoulli_reserve hD hP hθ A
    have he : (∏ p ∈ A, 1/(p.val:ℝ)) = 1/(∏ p ∈ T, (p:ℝ)) := by
      rw [reciprocal_moment]
      congr 1
      conv_rhs => rw [← physicalLift_right hT]
      change (∏ p ∈ A, (p.val:ℝ)) = ∏ p ∈ A.map (Function.Embedding.subtype (· ∈ P)), (p:ℝ)
      rw [Finset.prod_map]
      rfl
    rw [he] at hr
    rw [physicalLaw,if_pos hT]
    calc
      _ = α*((GreavesPowerState.reserveConstant / Real.log (D:ℝ))*(1/(∏ p ∈ T, (p:ℝ)))) := by
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      _ ≤ α * bernoulliMass (fun p : P => θ p.val) A := mul_le_mul_of_nonneg_left hr hα
      _ ≤ _ := hq.2.2.2.1 A hA

#print axioms physicalPowerset_map
#print axioms physicalLaw_moment
#print axioms physical_bernoulli_absence
#print axioms physical_bernoulli_reserve
#print axioms physicalLaw_of_PacketLaw
end
end GreavesPacketLaw
