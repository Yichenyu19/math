import CP20.HighTransitivity
import CP20.RootAction

/-!
# Generic alternating group without the inertia calculation

The actual root action contains Alt whenever the number t of
generic low coefficients is at least eight and the degree N lies
in the nonvacuous window t ≤ N ≤ floor(t/4)².
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Monodromy
variable {K E : Type} [Field K] [Field E] [Algebra K E] {m t : ℕ}
variable {A : E[X]} {H B : K[X]} {c : K}

theorem family_degree (hc : c ≠ 0) (ht : 0 < t) (hd : A.degree < (t:WithBot ℕ))
    (hh : t ≤ H.natDegree) (hn : 1 < H.natDegree * B.natDegree) :
    (family B H c A).natDegree = H.natDegree * B.natDegree := by
  have ha : A.natDegree < (H.map (algebraMap K E)).natDegree := by
    rw [natDegree_map]
    refine lt_of_lt_of_le ?_ hh
    by_cases hz : A = 0
    · simpa [hz] using ht
    rw [degree_eq_natDegree hz] at hd
    exact Nat.cast_lt.mp hd
  have he : ((H.map (algebraMap K E)+A).comp (B.map (algebraMap K E))).natDegree =
      H.natDegree * B.natDegree := by
    rw [natDegree_comp,natDegree_add_eq_left_of_natDegree_lt ha,natDegree_map,natDegree_map]
  rw [family,natDegree_sub_eq_left_of_natDegree_lt,he]
  rw [he,natDegree_C_mul_X _ ((map_ne_zero_iff _ (algebraMap K E).injective).mpr hc)]
  exact hn

theorem generic_contains_alternating [IsAlgClosed E] (hb : derivative B = 0)
    (hc : c ≠ 0) (hd : A.degree < (t:WithBot ℕ))
    (ha : IsTranscendenceBasis K (low A t))
    (ht : 8 ≤ t) (hh : t ≤ H.natDegree) (hl : t ≤ H.natDegree * B.natDegree)
    (hu : H.natDegree * B.natDegree ≤ (t/4)^2) :
    alternatingGroup (Letters (family B H c A)) ≤ rootGroup K A (family B H c A) := by
  have hn : Nat.card (Letters (family B H c A)) = H.natDegree * B.natDegree := by
    rw [Nat.card_eq_fintype_card,letter_count (family_separable hb hc),
      family_degree hc (by omega : 0 < t) hd hh (by omega)]
  exact highly_transitive_alternating (generic_transitivity hb hc hd ha)
    (by rwa [hn]) ht (by rwa [hn])

theorem large_window {d : ℕ} (hm : 50 ≤ m) (hd : 25*d ≤ m) :
    m*d ≤ ((m-7)/4)^2 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 25)
  calc
    _ = m*(25*d) := by ring
    _ ≤ m*m := Nat.mul_le_mul_left _ hd
    _ = m^2 := by ring
    _ ≤ (5*((m-7)/4))^2 := Nat.pow_le_pow_left (by omega) 2
    _ = _ := by ring

theorem section_six_alternating [IsAlgClosed E] {e : ℕ} {a : K}
    (he : 0 < e) (hp : (e:K) = 0) (hb : 0 < B.natDegree)
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : A.degree < ((m-7:ℕ):WithBot ℕ))
    (hx : IsTranscendenceBasis K (low A (m-7)))
    (hm : 50 ≤ m) (hs : 25*(e*B.natDegree) ≤ m) :
    alternatingGroup (Letters (family (B^e) (C a*X^m) c A)) ≤
      rootGroup K A (family (B^e) (C a*X^m) c A) := by
  have hd' : derivative (B^e) = 0 := by rw [derivative_pow,hp,map_zero,zero_mul,zero_mul]
  have hl : m ≤ m*(e*B.natDegree) := Nat.le_mul_of_pos_right _ (Nat.mul_pos he hb)
  apply generic_contains_alternating hd' hc hd hx (by omega)
  · rw [natDegree_C_mul_X_pow _ a ha]
    omega
  · rw [natDegree_C_mul_X_pow _ a ha,natDegree_pow]
    omega
  · rw [natDegree_C_mul_X_pow _ a ha,natDegree_pow]
    exact large_window hm hs

end CP20.Monodromy
