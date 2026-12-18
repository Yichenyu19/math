import CP20.IncidenceRank

/-!
# Rational inputs with a specified large-factor shape

We count inputs rather than divisors. Choose one witness for each
input; recovering the input from the first block makes this injective.
The other blocks are controlled at the differential level.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Separation
open Classes
variable {K : Type} [Field K] [Fintype K] {D J R k e : ℕ}

def Shape (Q : K[X][X]) (S : K[X]) (D J R k e : ℕ) (Y : K[X]) : Prop :=
  permitted K D J k e ∧ ∃ P V : K[X], P.Monic ∧ P.natDegree = J ∧
    V.degree < (R : WithBot ℕ) ∧
    Q.eval Y = (expand K k P)^e * V ∧ IsCoprime (expand K k P) V ∧
    IsCoprime (expand K k P) ((derivative Q).eval Y * S)

def incidenceCost (m d : ℕ) := 2^m * 2^(m + 2*(m*d))

theorem incidenceCost_mono {m m' d d' : ℕ} (hm : m ≤ m') (hd : d ≤ d') :
    incidenceCost m d ≤ incidenceCost m' d' :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hm) (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add hm (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hd))))

theorem shape_bound {Q : K[X][X]} {F S : K[X]} (Z : Finset K[X])
    (hz : ∀ Y ∈ Z, Y ∈ progression F S D)
    (hs : ∀ Y ∈ Z, Shape Q S D J R k e Y) :
    Z.card ≤ incidenceCost (D+(J+R)) (max (Q.natDegree-1) e) * Fintype.card K ^ ((D+1)/2) := by
  have h (a : ↥Z) := hs a a.property
  choose P V hp hj hv he ha hb using fun a => (h a).2
  have hy (a : ↥Z) : ∃ U ∈ short K D, F + S * U = a.val :=
    Finset.mem_image.mp (hz a a.property)
  choose U hu hu' using hy
  choose x ex ey ez using fun a => blocks_exist (mem_short.mp (hu a)) (hp a) (hj a) (hv a) k
  have hy' (a : ↥Z) : a.val = F + inputBlock S D J R (x a) := by
    rw [← hu' a,ex]
    rfl
  have hinj : Function.Injective x := by
    intro a b hab
    exact Subtype.ext ((hy' a).trans (by rw [hab,← hy']))
  have hi (a : ↥Z) := incidence_rank R Q S a.val (V a) (expand K k (P a)) (h a).1
    (fun hz => (hp a).ne_zero (expand_injective (by
      rcases (h a).1 with ⟨h',_⟩|⟨h',_⟩ <;> omega : 0 < k) (hz.trans (map_zero _).symm)))
    (by rw [natDegree_expand,hj]) (ha a) (hb a)
  have hw := lowrank_incidence x hinj Subtype.val (fun a => expand K k (P a)) V
    (inputBlock S D J R) (second K D J R k) (third K D J R)
    (V₀:=0) hy' ey (fun a => by rw [zero_add];exact ez a) Q e he hi
  rw [Fintype.card_coe] at hw
  simpa only [Axis,Fintype.card_sum,Fintype.card_fin,incidenceCost,mul_assoc,
    mul_left_comm,mul_comm] using hw

end CP20.Separation
