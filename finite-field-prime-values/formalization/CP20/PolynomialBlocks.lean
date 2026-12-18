import CP20.TangentRank

/-!
# Polynomial coordinates for the large-factor incidence

The three variable blocks are the free part of the progression,
the low coefficients of a monic polynomial, and the cofactor.
The second block may be expanded in T^k, using only J coordinates.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Separation
variable {K : Type} [Field K] {D J R k : ℕ}

def decode (K : Type) [Field K] (D : ℕ) : (Fin D → K) →ₗ[K] K[X] :=
  (degreeLT K D).subtype.comp (degreeLTEquiv K D).symm.toLinearMap

theorem decode_degree (u : Fin D → K) : (decode K D u).degree < (D : WithBot ℕ) :=
  mem_degreeLT.mp ((degreeLTEquiv K D).symm u).property

theorem decode_injective : Function.Injective (decode K D) :=
  fun _ _ he => (degreeLTEquiv K D).symm.injective (Subtype.ext he)

theorem decode_exists {P : K[X]} (hp : P.degree < (D : WithBot ℕ)) :
    ∃ u, decode K D u = P :=
  ⟨degreeLTEquiv K D ⟨P,mem_degreeLT.mpr hp⟩, by simp [decode]⟩

theorem decode_monic {P : K[X]} (hp : P.Monic) (hd : P.natDegree = J) :
    ∃ u, P = X^J + decode K J u := by
  have h : P.degree = ↑J := (degree_eq_natDegree hp.ne_zero).trans (by rw [hd])
  have he := degree_sub_lt_left (h.trans (degree_X_pow J).symm) hp.ne_zero
    (hp.trans (monic_X_pow J).symm)
  rw [h] at he
  obtain ⟨u,hu⟩ := decode_exists he
  exact ⟨u,by rw [hu,add_sub_cancel]⟩

abbrev Axis (D J R : ℕ) := Fin D ⊕ Fin J ⊕ Fin R

def first (K : Type) [Field K] (D J R : ℕ) : (Axis D J R → K) →ₗ[K] K[X] :=
  (decode K D).comp (LinearMap.funLeft K K Sum.inl)

def second (K : Type) [Field K] (D J R k : ℕ) : (Axis D J R → K) →ₗ[K] K[X] :=
  (expand K k).toLinearMap.comp ((decode K J).comp
    (LinearMap.funLeft K K (fun i => Sum.inr (Sum.inl i))))

def third (K : Type) [Field K] (D J R : ℕ) : (Axis D J R → K) →ₗ[K] K[X] :=
  (decode K R).comp (LinearMap.funLeft K K (fun i => Sum.inr (Sum.inr i)))

theorem blocks_injective (hk : 0 < k) (w : Axis D J R → K)
    (hu : first K D J R w = 0) (hh : second K D J R k w = 0)
    (hg : third K D J R w = 0) : w = 0 := by
  have eq (n : ℕ) (v : Fin n → K) (h : decode K n v = 0) : v = 0 :=
    decode_injective (h.trans (map_zero _).symm)
  have ea := eq D (fun i => w (Sum.inl i)) hu
  have eb := eq J (fun i => w (Sum.inr (Sum.inl i)))
    (expand_injective hk (hh.trans (map_zero _).symm))
  have ec := eq R (fun i => w (Sum.inr (Sum.inr i))) hg
  funext i
  rcases i with i|i|i
  · exact congrFun ea i
  · exact congrFun eb i
  · exact congrFun ec i

theorem blocks_exist {U P V : K[X]} (hu : U.degree < (D : WithBot ℕ))
    (hp : P.Monic) (hj : P.natDegree = J) (hv : V.degree < (R : WithBot ℕ)) (k : ℕ) :
    ∃ w : Axis D J R → K, U = first K D J R w ∧
      expand K k P = expand K k (X^J) + second K D J R k w ∧ V = third K D J R w := by
  obtain ⟨u,eu⟩ := decode_exists hu
  obtain ⟨m,em⟩ := decode_monic hp hj
  obtain ⟨v,ev⟩ := decode_exists hv
  refine ⟨Sum.elim u (Sum.elim m v),eu.symm,?_,ev.symm⟩
  rw [em,map_add]
  rfl

theorem second_degree (w : Axis D J R → K) (hk : 0 < k) :
    (second K D J R k w).degree < ((J*k:ℕ) : WithBot ℕ) := by
  let P := decode K J (fun i => w (Sum.inr (Sum.inl i)))
  change (expand K k P).degree < _
  by_cases h : P = 0
  · simp only [h,map_zero,degree_zero]; exact WithBot.bot_lt_coe _
  refine degree_le_natDegree.trans_lt ?_
  rw [natDegree_expand]
  exact_mod_cast Nat.mul_lt_mul_of_pos_right
    ((natDegree_lt_iff_degree_lt h).mpr (decode_degree _)) hk

theorem second_shift_degree (w : Axis D J R → K) (hk : 1 < k) :
    (X*second K D J R k w).degree < ((J*k:ℕ) : WithBot ℕ) := by
  let P := decode K J (fun i => w (Sum.inr (Sum.inl i)))
  change (X*expand K k P).degree < _
  by_cases h : P = 0
  · simp only [h,map_zero,mul_zero,degree_zero]; exact WithBot.bot_lt_coe _
  have hh : expand K k P ≠ 0 := fun he => h (expand_injective (by omega : 0 < k)
    (he.trans (map_zero _).symm))
  refine degree_le_natDegree.trans_lt ?_
  rw [natDegree_X_mul hh,natDegree_expand]
  have hd := (natDegree_lt_iff_degree_lt h).mpr (decode_degree _)
  have hd' := Nat.mul_le_mul_right k hd
  rw [Nat.succ_mul] at hd'
  exact_mod_cast (by omega : P.natDegree*k+1 < J*k)

theorem second_derivative (w : Axis D J R → K) (hk : (k:K) = 0) :
    derivative (second K D J R k w) = 0 := by
  have h : (k:K[X]) = 0 := by rw [← map_natCast (C : K →+* K[X]),hk,map_zero]
  change derivative (expand K k _) = _
  rw [derivative_expand,h,zero_mul,mul_zero]

end CP20.Separation
