import CP20.PolynomialBlocks

/-!
# A uniform half-dimensional bound for the incidence tangent space
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Separation
variable {K : Type} [Field K] [Fintype K] {D J R k e : ℕ}

def permitted (K : Type) [Field K] (D J k e : ℕ) : Prop :=
  (k = 1 ∧ 2 ≤ e ∧ (e:K) ≠ 0 ∧ D ≤ 2*J) ∨
  (1 < k ∧ (k:K) = 0 ∧ e = 1 ∧ D ≤ J*k)

def inputBlock (S : K[X]) (D J R : ℕ) :=
  (LinearMap.mulLeft K S).comp (first K D J R)

theorem incidence_rank (R : ℕ) (Q : K[X][X]) (S Y V M : K[X])
    (h : permitted K D J k e) (hm : M ≠ 0) (hj : M.natDegree = J*k)
    (ha : IsCoprime M V) (hb : IsCoprime M ((derivative Q).eval Y * S)) :
    Module.finrank K (divided Q e Y Y M M V (inputBlock S D J R)
      (second K D J R k) (third K D J R)).ker ≤ (D+1)/2 := by
  let W := (divided Q e Y Y M M V (inputBlock S D J R)
    (second K D J R k) (third K D J R)).ker
  let U := (first K D J R).domRestrict W
  let H := (second K D J R k).domRestrict W
  let G := (third K D J R).domRestrict W
  have hk : 0 < k := by rcases h with ⟨rfl,_⟩|⟨h,_⟩ <;> omega
  have hu (x : W) : (U x).degree < (D:WithBot ℕ) := decode_degree _
  have hh (x : W) : (H x).degree < (M.natDegree : WithBot ℕ) := by
    rw [hj]; exact second_degree x.val hk
  have hi (x : W) (u : U x = 0) (m : H x = 0) (v : G x = 0) : x = 0 :=
    Subtype.ext (blocks_injective hk x.val u m v)
  have he (x : W) : (derivative Q).eval Y * S * U x =
      e * M^(e-1) * V * H x + M^e * G x := by
    have hw := LinearMap.mem_ker.mp x.property
    rw [divided_self,tangent,sub_sub,sub_eq_zero] at hw
    rw [mul_assoc]
    exact hw
  rcases h with ⟨rfl,ht,hn,hd⟩|⟨hp,hp0,rfl,hd⟩
  · have ht' : IsUnit (e:K[X]) := by
      rw [← map_natCast (C : K →+* K[X]),isUnit_C]
      exact isUnit_iff_ne_zero.mpr hn
    have ha' := (isCoprime_mul_unit_left_right ht' M V).mpr ha
    have hd' : D ≤ 2 * (M^(e-1)).natDegree := by
      rw [natDegree_pow,hj,mul_one]
      exact hd.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
    refine tame_rank U H G hu hi hm ha' hb hh hd' ?_
    intro x
    rw [he,show M^e = M^(e-1)*M from by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    ring
  · refine wild_rank U H G hu hi hm ha hb hh ?_ (fun x => second_derivative x.val hp0)
      (by rwa [hj]) ?_
    · intro x
      rw [hj]; exact second_shift_degree x.val hp
    · intro x
      simpa using he x

end CP20.Separation
