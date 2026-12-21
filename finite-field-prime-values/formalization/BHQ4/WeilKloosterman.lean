import BHQ4.Correlation
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap

/-!
# Unconditional Proof of the Characteristic-2 Weil–Kloosterman Bound (`WeilKloostermanAll`)

This module proves `BHQ4.weilKloostermanAll_holds : WeilKloostermanAll` unconditionally
 via Hasse's quadratic-form method on the ordinary
characteristic-2 elliptic curve

  `E_c : Y^2 + X Y = X^3 + c X`  (`c = u * v ≠ 0`)

over the function field `F = K(E_c)`.

Key ingredients:
1. For every `(m, n) ∈ ℤ × ℤ`, the point `Q(m, n) = m • P₀ + n • P_q ∈ E_c(F)` satisfies
   `σ(Q(m, n)) = -Q(m, n)` under the hyperelliptic involution `σ : Y ↦ Y + X`, so its
   `x`-coordinate lies in `K(X)`.
2. Because `E_c` is defined over the constant field `K` with `Δ = c^2 ∈ Kˣ`, Mathlib's
   `WeierstrassCurve.Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x` yields the *exact*
   parallelogram equality with zero error constant:
     `h(P + Q) + h(P - Q) = 2 * h(P) + 2 * h(Q)`.
3. Using the Artin–Schreier telescoping identity for `s = Y / X` (`s^2 + s = X + c X⁻¹`),
   we compute `x(P_q - P₀) = N₁(X) / D₁(X)` explicitly in `K(X)`, prove `deg N₁ = 2 q`,
   `deg D₁ = 2 q - 1`, and `deg gcd(N₁, D₁) = 2 * #{t ∈ Kˣ : Tr(t + c t⁻¹) = 1}`,
   yielding the exact identity `h(P_q - P₀) = q + 1 + Kl(u, v)`.
4. Non-negativity of the resulting integer quadratic form `m^2 - Kl(u, v) * m * n + q * n^2 ≥ 0`
   immediately gives `Kl(u, v)^2 ≤ 4 q`, i.e., `|Kl(u, v)| ≤ 2 √q`.
-/

noncomputable section
open scoped Classical
open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace BHQ4

namespace WeilKloostermanProof

/-! ## Section 1: Parallelogram law to positive semidefinite quadratic form -/

/-- Any `h : ℤ → ℤ` with constant second difference `2 * C` is a quadratic polynomial in `n`. -/
lemma quadratic_of_second_diff (h : ℤ → ℤ) (C : ℤ)
    (hdiff : ∀ n : ℤ, h (n + 1) + h (n - 1) = 2 * h n + 2 * C) :
    ∀ n : ℤ, h n = h 0 + n * (h 0 + C - h (-1)) + n ^ 2 * C := by
  have hstep_pos : ∀ k : ℕ,
      h (k : ℤ) = h 0 + (k : ℤ) * (h 0 + C - h (-1)) + (k : ℤ) ^ 2 * C ∧
      h ((k : ℤ) - 1) = h 0 + ((k : ℤ) - 1) * (h 0 + C - h (-1)) + ((k : ℤ) - 1) ^ 2 * C := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp
      · simp; ring
    | succ k ih =>
      obtain ⟨hk, hk1⟩ := ih
      have hd := hdiff (k : ℤ)
      refine ⟨?_, ?_⟩
      · push_cast
        linarith [hd, hk, hk1]
      · push_cast
        simpa [add_sub_cancel_right] using hk
  have hstep_neg : ∀ k : ℕ,
      h (-(k : ℤ)) = h 0 + (-(k : ℤ)) * (h 0 + C - h (-1)) + (-(k : ℤ)) ^ 2 * C ∧
      h (-(k : ℤ) - 1) = h 0 + (-(k : ℤ) - 1) * (h 0 + C - h (-1)) + (-(k : ℤ) - 1) ^ 2 * C := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp
      · simp; ring
    | succ k ih =>
      obtain ⟨hk, hk1⟩ := ih
      have hd := hdiff (-(k : ℤ) - 1)
      have hsub : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
      rw [hsub] at hd
      refine ⟨?_, ?_⟩
      · push_cast
        have : -((k : ℤ) + 1) = -(k : ℤ) - 1 := by ring
        rw [this]
        exact hk1
      · push_cast
        have : -((k : ℤ) + 1) - 1 = -(k : ℤ) - 1 - 1 := by ring
        rw [this]
        linarith [hd, hk, hk1]
  intro n
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact (hstep_pos k).1
  · exact (hstep_neg k).1

/-- Any function `g : ℤ × ℤ → ℤ` vanishing at `(0, 0)` and satisfying the parallelogram law
is an exact homogeneous quadratic form. -/
lemma quadratic_of_parallelogram (g : ℤ × ℤ → ℤ)
    (h0 : g (0, 0) = 0)
    (hpar : ∀ a₁ b₁ a₂ b₂ : ℤ,
      g (a₁ + a₂, b₁ + b₂) + g (a₁ - a₂, b₁ - b₂) = 2 * g (a₁, b₁) + 2 * g (a₂, b₂)) :
    ∀ m n : ℤ,
      g (m, n) = m ^ 2 * g (1, 0) + m * n * (g (1, 0) + g (0, 1) - g (1, -1)) + n ^ 2 * g (0, 1) := by
  have hneg : ∀ a b : ℤ, g (-a, -b) = g (a, b) := by
    intro a b
    have h := hpar 0 0 a b
    simp [h0] at h
    linarith
  have hm0 : ∀ m : ℤ, g (m, 0) = m ^ 2 * g (1, 0) := by
    intro m
    have hq := quadratic_of_second_diff (fun k => g (k, 0)) (g (1, 0)) (fun k => by
      have h := hpar k 0 1 0
      simpa using h) m
    have h1 : g (-1, 0) = g (1, 0) := by simpa using hneg 1 0
    rw [h0, h1] at hq
    linarith
  have hlin : ∀ m : ℤ,
      g (m, 0) + g (0, 1) - g (m, -1) = m * (g (1, 0) + g (0, 1) - g (1, -1)) := by
    intro m
    set L : ℤ → ℤ := fun k => g (k, 0) + g (0, 1) - g (k, -1)
    have hL0 : L 0 = 0 := by
      dsimp [L]
      have h01 : g (0, -1) = g (0, 1) := by simpa using hneg 0 1
      rw [h0, h01]
      ring
    have hLdiff : ∀ k : ℤ, L (k + 1) + L (k - 1) = 2 * L k + 2 * 0 := by
      intro k
      dsimp [L]
      have h1 := hpar k 0 1 0
      have h2 := hpar k (-1) 1 0
      simp at h1 h2
      linarith
    have hLq := quadratic_of_second_diff L 0 hLdiff m
    have hLneg1 : L (-1) = -L 1 := by
      have h := hLdiff 0
      simp [hL0] at h
      linarith
    rw [hL0, hLneg1] at hLq
    dsimp [L] at hLq ⊢
    linarith
  intro m n
  have hqn := quadratic_of_second_diff (fun k => g (m, k)) (g (0, 1)) (fun k => by
    have h := hpar m k 0 1
    simpa using h) n
  rw [hlin m, hm0 m] at hqn
  linarith

/-- Non-negativity of `m^2 + B * m * n + q * n^2` for all `m, n : ℤ` implies `B^2 ≤ 4 * q`. -/
lemma sq_le_four_mul_of_quad_nonneg (B q : ℤ)
    (h : ∀ m n : ℤ, 0 ≤ m ^ 2 + B * m * n + q * n ^ 2) :
    B ^ 2 ≤ 4 * q := by
  have hspec := h (-B) 2
  linarith

/-! ## Section 2: Projective heights on `K[X]^2` and `K[X]^3` -/

section PolyHeight

variable {K : Type*} [Field K]

/-- Projective height of a nonzero pair `(a, b) ∈ K[X]^2`. -/
def pairHeight (a b : K[X]) : ℕ :=
  max a.natDegree b.natDegree - (gcd a b).natDegree

/-- Projective height of a nonzero triple `(s, t, u) ∈ K[X]^3`. -/
def tripleHeight (s t u : K[X]) : ℕ :=
  max s.natDegree (max t.natDegree u.natDegree) - (gcd s (gcd t u)).natDegree

lemma natDegree_eq_of_associated {p q : K[X]} (h : Associated p q) :
    p.natDegree = q.natDegree := by
  rcases h with ⟨u, rfl⟩
  have hu0 : (u : K[X]) ≠ 0 := u.ne_zero
  by_cases hp : p = 0
  · simp [hp]
  · rw [natDegree_mul hp hu0]
    have hdeg_u : (u : K[X]).natDegree = 0 := by
      have h1 : (u : K[X]) * (u⁻¹ : K[X]ˣ) = 1 := by exact_mod_cast u.mul_inv
      have h2 := congr_arg Polynomial.natDegree h1
      rw [natDegree_mul hu0 u⁻¹.ne_zero, natDegree_one] at h2
      omega
    omega

lemma natDegree_normalize (p : K[X]) : (normalize p).natDegree = p.natDegree :=
  natDegree_eq_of_associated (normalize_associated p)

lemma gcd_ne_zero_of_or {a b : K[X]} (hab : a ≠ 0 ∨ b ≠ 0) : gcd a b ≠ 0 := by
  intro h0
  rcases hab with ha | hb
  · exact ha (zero_dvd_iff.mp (h0 ▸ gcd_dvd_left a b))
  · exact hb (zero_dvd_iff.mp (h0 ▸ gcd_dvd_right a b))

lemma gcd3_ne_zero_of_or {s t u : K[X]} (hstu : s ≠ 0 ∨ t ≠ 0 ∨ u ≠ 0) :
    gcd s (gcd t u) ≠ 0 := by
  intro h0
  have hs0 : s = 0 := zero_dvd_iff.mp (h0 ▸ gcd_dvd_left s _)
  have htu0 : gcd t u = 0 := zero_dvd_iff.mp (h0 ▸ gcd_dvd_right s _)
  rcases hstu with hs | ht | hu
  · exact hs hs0
  · exact ht (zero_dvd_iff.mp (htu0 ▸ gcd_dvd_left t u))
  · exact hu (zero_dvd_iff.mp (htu0 ▸ gcd_dvd_right t u))

lemma gcd_natDegree_le_max (a b : K[X]) (hab : a ≠ 0 ∨ b ≠ 0) :
    (gcd a b).natDegree ≤ max a.natDegree b.natDegree := by
  rcases hab with ha | hb
  · exact (natDegree_le_of_dvd (gcd_dvd_left a b) ha).trans (le_max_left _ _)
  · exact (natDegree_le_of_dvd (gcd_dvd_right a b) hb).trans (le_max_right _ _)

lemma gcd3_natDegree_le_max (s t u : K[X]) (hstu : s ≠ 0 ∨ t ≠ 0 ∨ u ≠ 0) :
    (gcd s (gcd t u)).natDegree ≤ max s.natDegree (max t.natDegree u.natDegree) := by
  rcases hstu with hs | ht | hu
  · exact (natDegree_le_of_dvd (gcd_dvd_left s _) hs).trans (le_max_left _ _)
  · exact (natDegree_le_of_dvd ((gcd_dvd_right s _).trans (gcd_dvd_left t u)) ht).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (natDegree_le_of_dvd ((gcd_dvd_right s _).trans (gcd_dvd_right t u)) hu).trans
      ((le_max_right _ _).trans (le_max_right _ _))

lemma max_natDegree_mul_left (h a b : K[X]) (hh : h ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0) :
    max (h * a).natDegree (h * b).natDegree = h.natDegree + max a.natDegree b.natDegree := by
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := hab.resolve_left (not_not.mpr rfl)
    simp [natDegree_mul hh hb]
  · by_cases hb : b = 0
    · subst hb
      simp [natDegree_mul hh ha]
    · simp [natDegree_mul hh ha, natDegree_mul hh hb, Nat.add_max_add_left]

lemma max3_natDegree_mul_left (h s t u : K[X]) (hh : h ≠ 0) (hstu : s ≠ 0 ∨ t ≠ 0 ∨ u ≠ 0) :
    max (h * s).natDegree (max (h * t).natDegree (h * u).natDegree) =
      h.natDegree + max s.natDegree (max t.natDegree u.natDegree) := by
  by_cases htu : t ≠ 0 ∨ u ≠ 0
  · rw [max_natDegree_mul_left h t u hh htu]
    by_cases hs : s = 0
    · subst hs
      simp
    · rw [natDegree_mul hh hs, Nat.add_max_add_left]
  · push Not at htu
    rcases htu with ⟨rfl, rfl⟩
    have hs : s ≠ 0 := hstu.resolve_right (by simp)
    simp [natDegree_mul hh hs]

lemma gcd_mul_left_natDegree (h a b : K[X]) (hh : h ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0) :
    (gcd (h * a) (h * b)).natDegree = h.natDegree + (gcd a b).natDegree := by
  have hgne : gcd a b ≠ 0 := gcd_ne_zero_of_or hab
  have hnh : normalize h ≠ 0 := by
    intro h0
    exact hh (normalize_eq_zero.mp h0)
  rw [gcd_mul_left, natDegree_mul hnh hgne, natDegree_normalize]

lemma gcd3_mul_left_natDegree (h s t u : K[X]) (hh : h ≠ 0) (hstu : s ≠ 0 ∨ t ≠ 0 ∨ u ≠ 0) :
    (gcd (h * s) (gcd (h * t) (h * u))).natDegree =
      h.natDegree + (gcd s (gcd t u)).natDegree := by
  have hgne : gcd s (gcd t u) ≠ 0 := gcd3_ne_zero_of_or hstu
  have hassoc1 : Associated (gcd (h * t) (h * u)) (h * gcd t u) := by
    rw [gcd_mul_left]
    exact (normalize_associated h).mul_right (gcd t u)
  have hassoc2 : Associated (gcd (h * s) (gcd (h * t) (h * u))) (gcd (h * s) (h * gcd t u)) :=
    associated_of_dvd_dvd
      (dvd_gcd (gcd_dvd_left _ _) ((gcd_dvd_right _ _).trans hassoc1.dvd))
      (dvd_gcd (gcd_dvd_left _ _) ((gcd_dvd_right _ _).trans hassoc1.symm.dvd))
  have hassoc3 : Associated (gcd (h * s) (h * gcd t u)) (h * gcd s (gcd t u)) := by
    rw [gcd_mul_left]
    exact (normalize_associated h).mul_right _
  rw [natDegree_eq_of_associated (hassoc2.trans hassoc3), natDegree_mul hh hgne]

lemma pairHeight_mul_left (h a b : K[X]) (hh : h ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0) :
    pairHeight (h * a) (h * b) = pairHeight a b := by
  unfold pairHeight
  rw [max_natDegree_mul_left h a b hh hab, gcd_mul_left_natDegree h a b hh hab]
  omega

lemma tripleHeight_mul_left (h s t u : K[X]) (hh : h ≠ 0) (hstu : s ≠ 0 ∨ t ≠ 0 ∨ u ≠ 0) :
    tripleHeight (h * s) (h * t) (h * u) = tripleHeight s t u := by
  unfold tripleHeight
  rw [max3_natDegree_mul_left h s t u hh hstu, gcd3_mul_left_natDegree h s t u hh hstu]
  omega

lemma pairHeight_zero_right (a : K[X]) : pairHeight a 0 = 0 := by
  unfold pairHeight
  rw [natDegree_zero, gcd_zero_right, natDegree_normalize]
  omega

lemma pairHeight_zero_left (b : K[X]) : pairHeight 0 b = 0 := by
  unfold pairHeight
  rw [natDegree_zero, gcd_zero_left, natDegree_normalize]
  omega

lemma pairHeight_eq_of_cross_mul {a₁ b₁ a₂ b₂ : K[X]}
    (h1 : a₁ ≠ 0 ∨ b₁ ≠ 0) (h2 : a₂ ≠ 0 ∨ b₂ ≠ 0) (heq : a₁ * b₂ = b₁ * a₂) :
    pairHeight a₁ b₁ = pairHeight a₂ b₂ := by
  by_cases hb1 : b₁ = 0
  · subst hb1
    have ha1 : a₁ ≠ 0 := h1.resolve_right (not_not.mpr rfl)
    have hb2 : b₂ = 0 := by
      have : a₁ * b₂ = 0 := by simpa using heq
      exact (mul_eq_zero.mp this).resolve_left ha1
    subst hb2
    rw [pairHeight_zero_right a₁, pairHeight_zero_right a₂]
  · by_cases hb2 : b₂ = 0
    · subst hb2
      have ha2 : a₂ ≠ 0 := h2.resolve_right (not_not.mpr rfl)
      have : b₁ * a₂ = 0 := by simpa using heq.symm
      exact absurd ((mul_eq_zero.mp this).resolve_right ha2) hb1
    · rw [← pairHeight_mul_left b₂ a₁ b₁ hb2 h1, ← pairHeight_mul_left b₁ a₂ b₂ hb1 h2]
      have hfst : b₂ * a₁ = b₁ * a₂ := by rw [mul_comm b₂ a₁, heq]
      have hsnd : b₂ * b₁ = b₁ * b₂ := mul_comm b₂ b₁
      rw [hfst, hsnd]

lemma tripleHeight_eq_of_proportional {s₁ t₁ u₁ s₂ t₂ u₂ : K[X]}
    (h1 : s₁ ≠ 0 ∨ t₁ ≠ 0 ∨ u₁ ≠ 0) (h2 : s₂ ≠ 0 ∨ t₂ ≠ 0 ∨ u₂ ≠ 0)
    (hst : s₁ * t₂ = t₁ * s₂) (hsu : s₁ * u₂ = u₁ * s₂) (htu : t₁ * u₂ = u₁ * t₂) :
    tripleHeight s₁ t₁ u₁ = tripleHeight s₂ t₂ u₂ := by
  have eq_of_nonzero_coord : ∀ (w₁ w₂ : K[X]), w₁ ≠ 0 → w₂ ≠ 0 →
      w₂ * s₁ = w₁ * s₂ → w₂ * t₁ = w₁ * t₂ → w₂ * u₁ = w₁ * u₂ →
      tripleHeight s₁ t₁ u₁ = tripleHeight s₂ t₂ u₂ := by
    intro w₁ w₂ hw1 hw2 hs ht hu
    rw [← tripleHeight_mul_left w₂ s₁ t₁ u₁ hw2 h1, ← tripleHeight_mul_left w₁ s₂ t₂ u₂ hw1 h2,
      hs, ht, hu]
  by_cases hs1 : s₁ ≠ 0
  · by_cases hs2 : s₂ ≠ 0
    · exact eq_of_nonzero_coord s₁ s₂ hs1 hs2 (mul_comm s₂ s₁)
        (by rw [mul_comm s₂ t₁, ← hst, mul_comm]) (by rw [mul_comm s₂ u₁, ← hsu, mul_comm])
    · push Not at hs2
      subst hs2
      have ht2 : t₂ = 0 := (mul_eq_zero.mp (by simpa using hst)).resolve_left hs1
      have hu2 : u₂ = 0 := (mul_eq_zero.mp (by simpa using hsu)).resolve_left hs1
      exact absurd h2 (by simp [ht2, hu2])
  · push Not at hs1
    subst hs1
    by_cases ht1 : t₁ ≠ 0
    · by_cases ht2 : t₂ ≠ 0
      · have hs2 : s₂ = 0 := (mul_eq_zero.mp (by simpa using hst.symm)).resolve_left ht1
        subst hs2
        exact eq_of_nonzero_coord t₁ t₂ ht1 ht2 (by simp) (mul_comm t₂ t₁)
          (by rw [mul_comm t₂ u₁, ← htu, mul_comm])
      · push Not at ht2
        subst ht2
        have hs2 : s₂ = 0 := (mul_eq_zero.mp (by simpa using hst.symm)).resolve_left ht1
        have hu2 : u₂ = 0 := (mul_eq_zero.mp (by simpa using htu)).resolve_left ht1
        exact absurd h2 (by simp [hs2, hu2])
    · push Not at ht1
      subst ht1
      have hu1 : u₁ ≠ 0 := h1.resolve_left (not_not.mpr rfl) |>.resolve_left (not_not.mpr rfl)
      have hs2 : s₂ = 0 := (mul_eq_zero.mp (by simpa using hsu.symm)).resolve_left hu1
      have ht2 : t₂ = 0 := (mul_eq_zero.mp (by simpa using htu.symm)).resolve_left hu1
      subst hs2; subst ht2
      have hu2 : u₂ ≠ 0 := h2.resolve_left (not_not.mpr rfl) |>.resolve_left (not_not.mpr rfl)
      exact eq_of_nonzero_coord u₁ u₂ hu1 hu2 (by simp) (by simp) (mul_comm u₂ u₁)

/-- Existence of a coprime primitive representative for a nonzero pair in `K[X]^2`. -/
lemma exists_primitive_pair {a b : K[X]} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ (g a₀ b₀ : K[X]), g ≠ 0 ∧ a = g * a₀ ∧ b = g * b₀ ∧
      (a₀ ≠ 0 ∨ b₀ ≠ 0) ∧ IsUnit (gcd a₀ b₀) := by
  set g := gcd a b
  have hg : g ≠ 0 := gcd_ne_zero_of_or hab
  obtain ⟨a₀, ha₀⟩ := gcd_dvd_left a b
  obtain ⟨b₀, hb₀⟩ := gcd_dvd_right a b
  have hab₀ : a₀ ≠ 0 ∨ b₀ ≠ 0 := by
    rcases hab with ha | hb
    · left; intro h0; rw [h0, mul_zero] at ha₀; exact ha ha₀
    · right; intro h0; rw [h0, mul_zero] at hb₀; exact hb hb₀
  have hunit : IsUnit (gcd a₀ b₀) := by
    have hassoc : Associated (gcd (g * a₀) (g * b₀)) (g * gcd a₀ b₀) := by
      rw [gcd_mul_left]
      exact (normalize_associated g).mul_right _
    rw [← ha₀, ← hb₀] at hassoc
    have hdvd : g * gcd a₀ b₀ ∣ g * 1 := by
      rw [mul_one]
      exact hassoc.symm.dvd
    have hd1 : gcd a₀ b₀ ∣ 1 := (mul_dvd_mul_iff_left hg).mp hdvd
    exact isUnit_of_dvd_one hd1
  exact ⟨g, a₀, b₀, hg, ha₀, hb₀, hab₀, hunit⟩

/-- Existence of a coprime primitive representative for a nonzero triple in `K[X]^3`. -/
lemma exists_primitive_triple {s t u : K[X]} (hstu : s ≠ 0 ∨ t ≠ 0 ∨ u ≠ 0) :
    ∃ (g s₀ t₀ u₀ : K[X]), g ≠ 0 ∧ s = g * s₀ ∧ t = g * t₀ ∧ u = g * u₀ ∧
      (s₀ ≠ 0 ∨ t₀ ≠ 0 ∨ u₀ ≠ 0) ∧ IsUnit (gcd s₀ (gcd t₀ u₀)) := by
  set g := gcd s (gcd t u)
  have hg : g ≠ 0 := gcd3_ne_zero_of_or hstu
  obtain ⟨s₀, hs₀⟩ := gcd_dvd_left s (gcd t u)
  obtain ⟨t₀, ht₀⟩ := (gcd_dvd_right s (gcd t u)).trans (gcd_dvd_left t u)
  obtain ⟨u₀, hu₀⟩ := (gcd_dvd_right s (gcd t u)).trans (gcd_dvd_right t u)
  have hstu₀ : s₀ ≠ 0 ∨ t₀ ≠ 0 ∨ u₀ ≠ 0 := by
    rcases hstu with hs | ht | hu
    · left; intro h0; rw [h0, mul_zero] at hs₀; exact hs hs₀
    · right; left; intro h0; rw [h0, mul_zero] at ht₀; exact ht ht₀
    · right; right; intro h0; rw [h0, mul_zero] at hu₀; exact hu hu₀
  have hunit : IsUnit (gcd s₀ (gcd t₀ u₀)) := by
    have hassoc1 : Associated (gcd (g * t₀) (g * u₀)) (g * gcd t₀ u₀) := by
      rw [gcd_mul_left]
      exact (normalize_associated g).mul_right _
    have hassoc2 : Associated (gcd (g * s₀) (gcd (g * t₀) (g * u₀))) (gcd (g * s₀) (g * gcd t₀ u₀)) :=
      associated_of_dvd_dvd
        (dvd_gcd (gcd_dvd_left _ _) ((gcd_dvd_right _ _).trans hassoc1.dvd))
        (dvd_gcd (gcd_dvd_left _ _) ((gcd_dvd_right _ _).trans hassoc1.symm.dvd))
    have hassoc3 : Associated (gcd (g * s₀) (g * gcd t₀ u₀)) (g * gcd s₀ (gcd t₀ u₀)) := by
      rw [gcd_mul_left]
      exact (normalize_associated g).mul_right _
    have hassoc := hassoc2.trans hassoc3
    rw [← hs₀, ← ht₀, ← hu₀] at hassoc
    have hdvd : g * gcd s₀ (gcd t₀ u₀) ∣ g * 1 := by
      rw [mul_one]
      exact hassoc.symm.dvd
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg).mp hdvd)
  exact ⟨g, s₀, t₀, u₀, hg, hs₀, ht₀, hu₀, hstu₀, hunit⟩

lemma natDegree_eq_zero_of_isUnit {p : K[X]} (hp : IsUnit p) : p.natDegree = 0 := by
  have h1 : p * (hp.unit⁻¹ : K[X]ˣ) = 1 := by exact_mod_cast hp.unit.mul_inv
  have h2 := congr_arg Polynomial.natDegree h1
  rw [natDegree_mul hp.ne_zero hp.unit⁻¹.ne_zero, natDegree_one] at h2
  omega

/-- A nonzero non-unit polynomial in `K[X]` has a prime (irreducible) divisor. -/
lemma exists_prime_dvd_of_not_isUnit {d : K[X]} (hd0 : d ≠ 0) (hdu : ¬ IsUnit d) :
    ∃ π : K[X], Prime π ∧ π ∣ d := by
  obtain ⟨π, hirr, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hdu hd0
  exact ⟨π, UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr, hdvd⟩

/-- Key identity 1: `tripleHeight` of the symmetric product of two pairs equals the sum of their `pairHeight`s. -/
lemma tripleHeight_sym2x {a b a' b' : K[X]} (hab : a ≠ 0 ∨ b ≠ 0) (hab' : a' ≠ 0 ∨ b' ≠ 0) :
    tripleHeight (a * a') (a * b' + b * a') (b * b') = pairHeight a b + pairHeight a' b' := by
  obtain ⟨g₁, a₀, b₀, hg₁, rfl, rfl, hab₀, hu₁⟩ := exists_primitive_pair hab
  obtain ⟨g₂, a₁, b₁, hg₂, rfl, rfl, hab₁, hu₂⟩ := exists_primitive_pair hab'
  have hfac :
      (g₁ * a₀) * (g₂ * a₁) = (g₁ * g₂) * (a₀ * a₁) ∧
      (g₁ * a₀) * (g₂ * b₁) + (g₁ * b₀) * (g₂ * a₁) = (g₁ * g₂) * (a₀ * b₁ + b₀ * a₁) ∧
      (g₁ * b₀) * (g₂ * b₁) = (g₁ * g₂) * (b₀ * b₁) := by
    refine ⟨by ring, by ring, by ring⟩
  have hnz : a₀ * a₁ ≠ 0 ∨ a₀ * b₁ + b₀ * a₁ ≠ 0 ∨ b₀ * b₁ ≠ 0 := by
    rcases hab₀ with ha0 | hb0 <;> rcases hab₁ with ha1 | hb1
    · left; exact mul_ne_zero ha0 ha1
    · by_cases ha1' : a₁ = 0
      · subst ha1'; right; left; simpa using mul_ne_zero ha0 hb1
      · left; exact mul_ne_zero ha0 ha1'
    · by_cases ha0' : a₀ = 0
      · subst ha0'; right; left; simpa using mul_ne_zero hb0 ha1
      · left; exact mul_ne_zero ha0' ha1
    · right; right; exact mul_ne_zero hb0 hb1
  rw [hfac.1, hfac.2.1, hfac.2.2,
    tripleHeight_mul_left (g₁ * g₂) _ _ _ (mul_ne_zero hg₁ hg₂) hnz,
    pairHeight_mul_left g₁ a₀ b₀ hg₁ hab₀,
    pairHeight_mul_left g₂ a₁ b₁ hg₂ hab₁]
  -- Now both `(a₀, b₀)` and `(a₁, b₁)` are coprime!
  have hgcd_unit : IsUnit (gcd (a₀ * a₁) (gcd (a₀ * b₁ + b₀ * a₁) (b₀ * b₁))) := by
    by_contra hnu
    have hgnz : gcd (a₀ * a₁) (gcd (a₀ * b₁ + b₀ * a₁) (b₀ * b₁)) ≠ 0 := gcd3_ne_zero_of_or hnz
    obtain ⟨π, hπ, hd⟩ := exists_prime_dvd_of_not_isUnit hgnz hnu
    have hdaa : π ∣ a₀ * a₁ := hd.trans (gcd_dvd_left _ _)
    have hdab : π ∣ a₀ * b₁ + b₀ * a₁ := hd.trans ((gcd_dvd_right _ _).trans (gcd_dvd_left _ _))
    have hdbb : π ∣ b₀ * b₁ := hd.trans ((gcd_dvd_right _ _).trans (gcd_dvd_right _ _))
    rcases hπ.dvd_or_dvd hdaa with hda0 | hda1
    · have hnb0 : ¬ π ∣ b₀ := fun hdb0 => hπ.not_isUnit (isUnit_of_dvd_unit (dvd_gcd hda0 hdb0) hu₁)
      have hdb1 : π ∣ b₁ := (hπ.dvd_or_dvd hdbb).resolve_left hnb0
      have hdb0a1 : π ∣ b₀ * a₁ := by
        have := dvd_sub hdab (dvd_mul_of_dvd_left hda0 b₁)
        simpa using this
      have hda1 : π ∣ a₁ := (hπ.dvd_or_dvd hdb0a1).resolve_left hnb0
      exact hπ.not_isUnit (isUnit_of_dvd_unit (dvd_gcd hda1 hdb1) hu₂)
    · have hnb1 : ¬ π ∣ b₁ := fun hdb1 => hπ.not_isUnit (isUnit_of_dvd_unit (dvd_gcd hda1 hdb1) hu₂)
      have hdb0 : π ∣ b₀ := (hπ.dvd_or_dvd hdbb).resolve_right hnb1
      have hda0b1 : π ∣ a₀ * b₁ := by
        have := dvd_sub hdab (dvd_mul_of_dvd_right hda1 b₀)
        simpa using this
      have hda0 : π ∣ a₀ := (hπ.dvd_or_dvd hda0b1).resolve_right hnb1
      exact hπ.not_isUnit (isUnit_of_dvd_unit (dvd_gcd hda0 hdb0) hu₁)
  unfold tripleHeight pairHeight
  rw [natDegree_eq_zero_of_isUnit hgcd_unit, natDegree_eq_zero_of_isUnit hu₁,
    natDegree_eq_zero_of_isUnit hu₂, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero]
  -- Show max of natDegrees equals sum of maxes
  apply le_antisymm
  · refine max_le ?_ (max_le ?_ ?_)
    · exact (natDegree_mul_le).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_mul_le).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
      · exact (natDegree_mul_le).trans (add_le_add (le_max_right _ _) (le_max_left _ _))
    · exact (natDegree_mul_le).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  · by_cases ha0 : a₀ = 0
    · subst ha0
      have hb0 : b₀ ≠ 0 := hab₀.resolve_left (not_not.mpr rfl)
      have hb0u : IsUnit b₀ := by
        rw [gcd_zero_left] at hu₁
        exact (normalize_associated b₀).isUnit_iff.mp hu₁
      have hdb0 : b₀.natDegree = 0 := natDegree_eq_zero_of_isUnit hb0u
      simp only [natDegree_zero, hdb0, max_self, zero_add, zero_mul]
      rcases hab₁ with ha1 | hb1
      · by_cases hb1' : b₁ = 0
        · subst hb1'
          simp [natDegree_mul hb0 ha1, hdb0]
        · rw [max_le_iff]
          constructor
          · exact le_trans (by rw [natDegree_mul hb0 ha1, hdb0, zero_add])
              ((le_max_left _ _).trans (le_max_right _ _))
          · exact le_trans (by rw [natDegree_mul hb0 hb1', hdb0, zero_add])
              ((le_max_right _ _).trans (le_max_right _ _))
      · by_cases ha1' : a₁ = 0
        · subst ha1'
          simp [natDegree_mul hb0 hb1, hdb0]
        · rw [max_le_iff]
          constructor
          · exact le_trans (by rw [natDegree_mul hb0 ha1', hdb0, zero_add])
              ((le_max_left _ _).trans (le_max_right _ _))
          · exact le_trans (by rw [natDegree_mul hb0 hb1, hdb0, zero_add])
              ((le_max_right _ _).trans (le_max_right _ _))
    · by_cases hb0 : b₀ = 0
      · subst hb0
        have ha0u : IsUnit a₀ := by
          rw [gcd_zero_right] at hu₁
          exact (normalize_associated a₀).isUnit_iff.mp hu₁
        have hda0 : a₀.natDegree = 0 := natDegree_eq_zero_of_isUnit ha0u
        simp only [natDegree_zero, hda0, max_self, zero_add, zero_mul, add_zero]
        rcases hab₁ with ha1 | hb1
        · by_cases hb1' : b₁ = 0
          · subst hb1'
            simp [natDegree_mul ha0 ha1, hda0]
          · rw [max_le_iff]
            constructor
            · exact le_trans (by rw [natDegree_mul ha0 ha1, hda0, zero_add]) (le_max_left _ _)
            · exact le_trans (by rw [natDegree_mul ha0 hb1', hda0, zero_add])
                ((le_max_left _ _).trans (le_max_right _ _))
        · by_cases ha1' : a₁ = 0
          · subst ha1'
            simp [natDegree_mul ha0 hb1, hda0]
          · rw [max_le_iff]
            constructor
            · exact le_trans (by rw [natDegree_mul ha0 ha1', hda0, zero_add]) (le_max_left _ _)
            · exact le_trans (by rw [natDegree_mul ha0 hb1, hda0, zero_add])
                ((le_max_left _ _).trans (le_max_right _ _))
      · by_cases ha1 : a₁ = 0
        · subst ha1
          have hb1 : b₁ ≠ 0 := hab₁.resolve_left (not_not.mpr rfl)
          have hb1u : IsUnit b₁ := by
            rw [gcd_zero_left] at hu₂
            exact (normalize_associated b₁).isUnit_iff.mp hu₂
          have hdb1 : b₁.natDegree = 0 := natDegree_eq_zero_of_isUnit hb1u
          simp only [natDegree_zero, hdb1, max_self, add_zero, mul_zero]
          rw [max_le_iff]
          constructor
          · exact le_trans (by rw [natDegree_mul ha0 hb1, hdb1, add_zero])
              ((le_max_left _ _).trans (le_max_right _ _))
          · exact le_trans (by rw [natDegree_mul hb0 hb1, hdb1, add_zero])
              ((le_max_right _ _).trans (le_max_right _ _))
        · by_cases hb1 : b₁ = 0
          · subst hb1
            have ha1u : IsUnit a₁ := by
              rw [gcd_zero_right] at hu₂
              exact (normalize_associated a₁).isUnit_iff.mp hu₂
            have hda1 : a₁.natDegree = 0 := natDegree_eq_zero_of_isUnit ha1u
            simp only [natDegree_zero, hda1, max_self, add_zero, mul_zero, zero_add]
            rw [max_le_iff]
            constructor
            · exact le_trans (by rw [natDegree_mul ha0 ha1, hda1, add_zero]) (le_max_left _ _)
            · exact le_trans (by rw [natDegree_mul hb0 ha1, hda1, add_zero])
                ((le_max_left _ _).trans (le_max_right _ _))
          · -- All four `a₀, b₀, a₁, b₁` are nonzero!
            rcases le_or_gt b₀.natDegree a₀.natDegree with h0 | h0 <;>
            rcases le_or_gt b₁.natDegree a₁.natDegree with h1 | h1
            · rw [max_eq_left h0, max_eq_left h1, ← natDegree_mul ha0 ha1]
              exact le_max_left _ _
            · rw [max_eq_left h0, max_eq_right h1.le]
              rcases lt_or_eq_of_le h0 with h0lt | h0eq
              · have hlt : (b₀ * a₁).natDegree < (a₀ * b₁).natDegree := by
                  rw [natDegree_mul hb0 ha1, natDegree_mul ha0 hb1]; omega
                have hdeg : (a₀ * b₁ + b₀ * a₁).natDegree = a₀.natDegree + b₁.natDegree := by
                  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_mul ha0 hb1]
                exact hdeg ▸ ((le_max_left _ _).trans (le_max_right _ _))
              · rw [← h0eq, ← natDegree_mul hb0 hb1]
                exact (le_max_right _ _).trans (le_max_right _ _)
            · rw [max_eq_right h0.le, max_eq_left h1]
              rcases lt_or_eq_of_le h1 with h1lt | h1eq
              · have hlt : (a₀ * b₁).natDegree < (b₀ * a₁).natDegree := by
                  rw [natDegree_mul ha0 hb1, natDegree_mul hb0 ha1]; omega
                have hdeg : (a₀ * b₁ + b₀ * a₁).natDegree = b₀.natDegree + a₁.natDegree := by
                  rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_mul hb0 ha1]
                exact hdeg ▸ ((le_max_left _ _).trans (le_max_right _ _))
              · rw [← h1eq, ← natDegree_mul hb0 hb1]
                exact (le_max_right _ _).trans (le_max_right _ _)
            · rw [max_eq_right h0.le, max_eq_right h1.le, ← natDegree_mul hb0 hb1]
              exact (le_max_right _ _).trans (le_max_right _ _)

/-- Key identity 2: For `c ≠ 0` in `K`, the `E_c` addSubMap `![(s + c u)^2, s u, t^2]`
doubles `tripleHeight` with ZERO error constant! -/
lemma tripleHeight_addSubMap_Ec {c : K} (hc : c ≠ 0) {s t u : K[X]}
    (hstu : s ≠ 0 ∨ t ≠ 0 ∨ u ≠ 0) :
    tripleHeight ((s + C c * u) ^ 2) (s * u) (t ^ 2) = 2 * tripleHeight s t u := by
  obtain ⟨g, s₀, t₀, u₀, hg, rfl, rfl, rfl, hstu₀, hu⟩ := exists_primitive_triple hstu
  have hfac :
      (g * s₀ + C c * (g * u₀)) ^ 2 = g ^ 2 * (s₀ + C c * u₀) ^ 2 ∧
      (g * s₀) * (g * u₀) = g ^ 2 * (s₀ * u₀) ∧
      (g * t₀) ^ 2 = g ^ 2 * t₀ ^ 2 := by
    refine ⟨by ring, by ring, by ring⟩
  have hnz : (s₀ + C c * u₀) ^ 2 ≠ 0 ∨ s₀ * u₀ ≠ 0 ∨ t₀ ^ 2 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2, h3⟩
    have ht0 : t₀ = 0 := eq_zero_of_pow_eq_zero h3
    have hsum : s₀ + C c * u₀ = 0 := eq_zero_of_pow_eq_zero h1
    rcases mul_eq_zero.mp h2 with hs0 | hu0
    · rw [hs0, zero_add] at hsum
      have hu0 : u₀ = 0 := (mul_eq_zero.mp hsum).resolve_left (C_ne_zero.mpr hc)
      exact absurd hstu₀ (by simp [hs0, ht0, hu0])
    · rw [hu0, mul_zero, add_zero] at hsum
      exact absurd hstu₀ (by simp [hsum, ht0, hu0])
  rw [hfac.1, hfac.2.1, hfac.2.2,
    tripleHeight_mul_left (g ^ 2) _ _ _ (pow_ne_zero 2 hg) hnz,
    tripleHeight_mul_left g s₀ t₀ u₀ hg hstu₀]
  have hgcd_unit : IsUnit (gcd ((s₀ + C c * u₀) ^ 2) (gcd (s₀ * u₀) (t₀ ^ 2))) := by
    by_contra hnu
    have hgnz : gcd ((s₀ + C c * u₀) ^ 2) (gcd (s₀ * u₀) (t₀ ^ 2)) ≠ 0 := gcd3_ne_zero_of_or hnz
    obtain ⟨π, hπ, hd⟩ := exists_prime_dvd_of_not_isUnit hgnz hnu
    have hd1 : π ∣ s₀ + C c * u₀ := hπ.dvd_of_dvd_pow (hd.trans (gcd_dvd_left _ _))
    have hd2 : π ∣ s₀ * u₀ := hd.trans ((gcd_dvd_right _ _).trans (gcd_dvd_left _ _))
    have hd3 : π ∣ t₀ := hπ.dvd_of_dvd_pow (hd.trans ((gcd_dvd_right _ _).trans (gcd_dvd_right _ _)))
    have hcu : IsUnit (C c) := (isUnit_iff_ne_zero.mpr hc).map C
    rcases hπ.dvd_or_dvd hd2 with hds | hdu
    · have hdcu : π ∣ C c * u₀ := by
        have := dvd_sub hd1 hds
        simpa using this
      have hdu : π ∣ u₀ := (hcu.dvd_mul_left).mp hdcu
      exact hπ.not_isUnit (isUnit_of_dvd_unit (dvd_gcd hds (dvd_gcd hd3 hdu)) hu)
    · have hds : π ∣ s₀ := by
        have := dvd_sub hd1 (dvd_mul_of_dvd_right hdu (C c))
        simpa using this
      exact hπ.not_isUnit (isUnit_of_dvd_unit (dvd_gcd hds (dvd_gcd hd3 hdu)) hu)
  unfold tripleHeight
  rw [natDegree_eq_zero_of_isUnit hgcd_unit, natDegree_eq_zero_of_isUnit hu,
    Nat.sub_zero, Nat.sub_zero]
  set M := max s₀.natDegree (max t₀.natDegree u₀.natDegree)
  have hsM : s₀.natDegree ≤ M := le_max_left _ _
  have htM : t₀.natDegree ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have huM : u₀.natDegree ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  apply le_antisymm
  · refine max_le ?_ (max_le ?_ ?_)
    · have hdeg1 : (s₀ + C c * u₀).natDegree ≤ M := by
        refine (natDegree_add_le _ _).trans (max_le hsM ?_)
        exact (natDegree_C_mul_le c u₀).trans huM
      calc ((s₀ + C c * u₀) ^ 2).natDegree
          ≤ 2 * (s₀ + C c * u₀).natDegree := natDegree_pow_le
        _ ≤ 2 * M := Nat.mul_le_mul_left 2 hdeg1
    · calc (s₀ * u₀).natDegree
          ≤ s₀.natDegree + u₀.natDegree := natDegree_mul_le
        _ ≤ M + M := add_le_add hsM huM
        _ = 2 * M := by omega
    · calc (t₀ ^ 2).natDegree
          ≤ 2 * t₀.natDegree := natDegree_pow_le
        _ ≤ 2 * M := Nat.mul_le_mul_left 2 htM
  · by_cases hM0 : M = 0
    · simp [hM0]
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
      by_cases ht_eq : t₀.natDegree = M
      · have htne : t₀ ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at ht_eq; omega
        have hdeg : (t₀ ^ 2).natDegree = 2 * M := by
          rw [natDegree_pow, ht_eq]
        exact hdeg ▸ ((le_max_right _ _).trans (le_max_right _ _))
      · have ht_lt : t₀.natDegree < M := lt_of_le_of_ne htM ht_eq
        by_cases hs_eq : s₀.natDegree = M
        · by_cases hu_eq : u₀.natDegree = M
          · have hsne : s₀ ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hs_eq; omega
            have hune : u₀ ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hu_eq; omega
            have hdeg : (s₀ * u₀).natDegree = 2 * M := by
              rw [natDegree_mul hsne hune, hs_eq, hu_eq]; omega
            exact hdeg ▸ ((le_max_left _ _).trans (le_max_right _ _))
          · have hu_lt : u₀.natDegree < M := lt_of_le_of_ne huM hu_eq
            have hcu_lt : (C c * u₀).natDegree < s₀.natDegree := by
              rw [hs_eq]; exact (natDegree_C_mul_le c u₀).trans_lt hu_lt
            have hsum_deg : (s₀ + C c * u₀).natDegree = M := by
              rw [natDegree_add_eq_left_of_natDegree_lt hcu_lt, hs_eq]
            have hsum_ne : s₀ + C c * u₀ ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hsum_deg; omega
            have hdeg : ((s₀ + C c * u₀) ^ 2).natDegree = 2 * M := by
              rw [natDegree_pow, hsum_deg]
            exact hdeg ▸ (le_max_left _ _)
        · have hs_lt : s₀.natDegree < M := lt_of_le_of_ne hsM hs_eq
          have hu_eq : u₀.natDegree = M := by
            have : M = max s₀.natDegree (max t₀.natDegree u₀.natDegree) := rfl
            omega
          have hcu_deg : (C c * u₀).natDegree = M := by
            rw [natDegree_C_mul hc, hu_eq]
          have hsum_deg : (s₀ + C c * u₀).natDegree = M := by
            rw [natDegree_add_eq_right_of_natDegree_lt (by omega), hcu_deg]
          have hsum_ne : s₀ + C c * u₀ ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hsum_deg; omega
          have hdeg : ((s₀ + C c * u₀) ^ 2).natDegree = 2 * M := by
            rw [natDegree_pow, hsum_deg]
          exact hdeg ▸ (le_max_left _ _)

end PolyHeight

/-! ## Section 3: Curve `E_c`, function field `F`, involution `σ`, and exact parallelogram law -/

section CurveFunctionField

variable {K : Type} [Field K] [CharP K 2]

/-- The ordinary characteristic-2 elliptic curve `E_c : Y^2 + X Y = X^3 + c X`. -/
def Ec (c : K) : WeierstrassCurve.Affine K := ⟨1, 0, 0, c, 0⟩

omit [CharP K 2] in
lemma Ec_b₂ (c : K) : (Ec c).b₂ = 1 := by
  simp [Ec, WeierstrassCurve.b₂]

lemma Ec_b₄ (c : K) : (Ec c).b₄ = 0 := by
  rw [WeierstrassCurve.b₄_of_char_two]
  simp [Ec]

omit [CharP K 2] in
lemma Ec_b₆ (c : K) : (Ec c).b₆ = 0 := by
  simp [Ec, WeierstrassCurve.b₆]

lemma Ec_b₈ (c : K) : (Ec c).b₈ = c ^ 2 := by
  simp [Ec, WeierstrassCurve.b₈, CharTwo.neg_eq]

lemma Ec_Δ (c : K) : (Ec c).Δ = c ^ 2 := by
  simp [WeierstrassCurve.Δ, Ec_b₂, Ec_b₄, Ec_b₆, Ec_b₈, CharTwo.neg_eq]

lemma Ec_isElliptic {c : K} (hc : c ≠ 0) : (Ec c).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, Ec_Δ]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hc)

omit [CharP K 2] in
lemma Ec_equation_iff {F : Type*} [Field F] [Algebra K F] (c : K) (x y : F) :
    ((Ec c) ⁄ F).Equation x y ↔ y ^ 2 + x * y = x ^ 3 + algebraMap K F c * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [Ec, WeierstrassCurve.baseChange, WeierstrassCurve.map]

omit [CharP K 2] in
lemma Ec_negY {F : Type*} [Field F] [CharP F 2] [Algebra K F] (c : K) (x y : F) :
    ((Ec c) ⁄ F).negY x y = y + x := by
  simp [Ec, WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    CharTwo.neg_eq, CharTwo.sub_eq_add]

omit [CharP K 2] in
lemma Ec_baseChange_b₂ {F : Type*} [Field F] [CharP F 2] [Algebra K F] (c : K) :
    ((Ec c) ⁄ F).b₂ = 1 := by
  rw [WeierstrassCurve.b₂_of_char_two]
  simp [Ec, WeierstrassCurve.baseChange, WeierstrassCurve.map]

omit [CharP K 2] in
lemma Ec_baseChange_b₄ {F : Type*} [Field F] [CharP F 2] [Algebra K F] (c : K) :
    ((Ec c) ⁄ F).b₄ = 0 := by
  rw [WeierstrassCurve.b₄_of_char_two]
  simp [Ec, WeierstrassCurve.baseChange, WeierstrassCurve.map]

omit [CharP K 2] in
lemma Ec_baseChange_b₆ {F : Type*} [Field F] [Algebra K F] (c : K) :
    ((Ec c) ⁄ F).b₆ = 0 := by
  simp [Ec, WeierstrassCurve.b₆, WeierstrassCurve.baseChange, WeierstrassCurve.map]

omit [CharP K 2] in
lemma Ec_baseChange_b₈ {F : Type*} [Field F] [CharP F 2] [Algebra K F] (c : K) :
    ((Ec c) ⁄ F).b₈ = (algebraMap K F c) ^ 2 := by
  simp [Ec, WeierstrassCurve.b₈, WeierstrassCurve.baseChange, WeierstrassCurve.map, CharTwo.neg_eq]

omit [CharP K 2] in
lemma Ec_baseChange_isElliptic {F : Type*} [Field F] [CharP F 2] [Algebra K F]
    {c : K} (hc : c ≠ 0) :
    ((Ec c) ⁄ F).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.Δ, Ec_baseChange_b₂, Ec_baseChange_b₄,
    Ec_baseChange_b₆, Ec_baseChange_b₈]
  simp only [one_pow, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero, add_zero, one_mul, CharTwo.neg_eq]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 (map_ne_zero_of_mem_nonZeroDivisors _
    (FaithfulSMul.algebraMap_injective K F) (mem_nonZeroDivisors_of_ne_zero hc)))

omit [CharP K 2] in
lemma addSubMap_Ec_eval {F : Type*} [Field F] [CharP F 2] [Algebra K F] (c : K)
    (v : Fin 3 → F) :
    (fun i => (WeierstrassCurve.addSubMap ((Ec c) ⁄ F) i).eval v) =
      ![(v 0 + algebraMap K F c * v 2) ^ 2, v 0 * v 2, (v 1) ^ 2] := by
  ext i
  fin_cases i
  · simp [WeierstrassCurve.addSubMap, Ec_baseChange_b₄, Ec_baseChange_b₆, Ec_baseChange_b₈,
      CharTwo.sub_eq_add, CharTwo.add_sq, mul_pow]
  · simp [WeierstrassCurve.addSubMap, Ec_baseChange_b₂, Ec_baseChange_b₄, Ec_baseChange_b₆,
      CharTwo.two_eq_zero]
  · have h4 : (4 : F) = 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num, CharTwo.two_eq_zero, zero_mul]
    simp [WeierstrassCurve.addSubMap, h4]

/-- The affine coordinate ring `K[E_c]`. -/
abbrev EcCoord (c : K) := (Ec c).CoordinateRing

/-- The function field `K(E_c) = Frac(K[E_c])`. -/
abbrev EcFunc (c : K) := (Ec c).FunctionField

/-- The base-changed curve `E_c` over its function field `K(E_c)`. -/
abbrev EcF (c : K) : WeierstrassCurve.Affine (EcFunc c) := (Ec c) ⁄ (EcFunc c)

instance instCharPEcCoord (c : K) : CharP (EcCoord c) 2 :=
  charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K (EcCoord c)) 2

instance instCharPEcFunc (c : K) : CharP (EcFunc c) 2 := by
  have hinj : Function.Injective (algebraMap K (EcFunc c)) := by
    rw [IsScalarTower.algebraMap_eq K (EcCoord c) (EcFunc c)]
    exact (IsFractionRing.injective (EcCoord c) (EcFunc c)).comp
      (FaithfulSMul.algebraMap_injective K (EcCoord c))
  exact charP_of_injective_algebraMap hinj 2

/-- The canonical polynomial ring embedding `φ : K[X] →+* K(E_c)`. -/
def polyToFunc (c : K) : K[X] →+* EcFunc c :=
  algebraMap K[X] (EcFunc c)

omit [CharP K 2] in
lemma polyToFunc_injective (c : K) : Function.Injective (polyToFunc c) := by
  unfold polyToFunc
  rw [IsScalarTower.algebraMap_eq K[X] (EcCoord c) (EcFunc c)]
  exact (IsFractionRing.injective (EcCoord c) (EcFunc c)).comp
    (FaithfulSMul.algebraMap_injective K[X] (EcCoord c))

/-- The coordinate `X̄ ∈ K(E_c)`. -/
def xBar (c : K) : EcFunc c := polyToFunc c X

/-- The coordinate `Ȳ ∈ K(E_c)`. -/
def yBar (c : K) : EcFunc c :=
  algebraMap (EcCoord c) (EcFunc c) (CoordinateRing.mk (Ec c) Polynomial.X)

omit [CharP K 2] in
lemma xBar_ne_zero (c : K) : xBar c ≠ 0 := by
  intro h
  have : (X : K[X]) = 0 := polyToFunc_injective c (by simpa [xBar] using h)
  exact Polynomial.X_ne_zero this

omit [CharP K 2] in
lemma Ec_polynomial (c : K) :
    (Ec c).polynomial =
      (Polynomial.X : K[X][X]) ^ 2 + C (X : K[X]) * Polynomial.X - C (X ^ 3 + C c * X) := by
  simp [WeierstrassCurve.Affine.polynomial, Ec]

omit [CharP K 2] in
lemma yBar_coord_eq (c : K) :
    (CoordinateRing.mk (Ec c) Polynomial.X : EcCoord c) ^ 2 +
      algebraMap K[X] (EcCoord c) X * CoordinateRing.mk (Ec c) Polynomial.X =
      algebraMap K[X] (EcCoord c) (X ^ 3 + C c * X) := by
  have h0 : CoordinateRing.mk (Ec c)
      ((Polynomial.X : K[X][X]) ^ 2 + C (X : K[X]) * Polynomial.X - C (X ^ 3 + C c * X)) = 0 := by
    rw [← Ec_polynomial c]
    exact AdjoinRoot.mk_self
  rw [map_sub, map_add, map_mul, map_pow] at h0
  exact sub_eq_zero.mp h0

omit [CharP K 2] in
lemma yBar_equation (c : K) : (EcF c).Equation (xBar c) (yBar c) := by
  rw [Ec_equation_iff]
  have hmap := congr_arg (algebraMap (EcCoord c) (EcFunc c)) (yBar_coord_eq c)
  simp only [map_add, map_mul, map_pow] at hmap
  have h1 : algebraMap (EcCoord c) (EcFunc c) (algebraMap K[X] (EcCoord c) X) = xBar c :=
    (IsScalarTower.algebraMap_apply K[X] (EcCoord c) (EcFunc c) X).symm
  have h2 : algebraMap (EcCoord c) (EcFunc c) (algebraMap K[X] (EcCoord c) (C c)) =
      algebraMap K (EcFunc c) c := by
    rw [← IsScalarTower.algebraMap_apply K[X] (EcCoord c) (EcFunc c) (C c)]
    rfl
  rw [h1, h2] at hmap
  exact hmap

/-- The hyperelliptic involution `σ_R : K[E_c] →ₐ[K[X]] K[E_c]` sending `Y ↦ Y + X`. -/
def sigmaCoordHom (c : K) : EcCoord c →ₐ[K[X]] EcCoord c :=
  AdjoinRoot.liftAlgHom (Ec c).polynomial (Algebra.ofId K[X] (EcCoord c))
    (CoordinateRing.mk (Ec c) Polynomial.X + algebraMap K[X] (EcCoord c) X) <| by
    have hev : eval₂ (Algebra.ofId K[X] (EcCoord c) : K[X] →+* EcCoord c)
        (CoordinateRing.mk (Ec c) Polynomial.X + algebraMap K[X] (EcCoord c) X)
        (Ec c).polynomial =
        eval₂ (Algebra.ofId K[X] (EcCoord c) : K[X] →+* EcCoord c)
        (CoordinateRing.mk (Ec c) Polynomial.X + algebraMap K[X] (EcCoord c) X)
        ((Polynomial.X : K[X][X]) ^ 2 + C (X : K[X]) * Polynomial.X - C (X ^ 3 + C c * X)) :=
      congr_arg _ (Ec_polynomial c)
    rw [hev]
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    have hY := yBar_coord_eq c
    set y : EcCoord c := CoordinateRing.mk (Ec c) Polynomial.X
    set x : EcCoord c := algebraMap K[X] (EcCoord c) X
    change (y + x) ^ 2 + x * (y + x) - algebraMap K[X] (EcCoord c) (X ^ 3 + C c * X) = 0
    rw [CharTwo.add_sq]
    have hcancel : x ^ 2 + x * x = 0 := by
      rw [sq]
      exact CharTwo.add_self_eq_zero _
    linear_combination hY + hcancel

lemma sigmaCoordHom_Y (c : K) :
    sigmaCoordHom c (CoordinateRing.mk (Ec c) Polynomial.X) =
      CoordinateRing.mk (Ec c) Polynomial.X + algebraMap K[X] (EcCoord c) X := by
  change AdjoinRoot.liftAlgHom (Ec c).polynomial (Algebra.ofId K[X] (EcCoord c))
    (CoordinateRing.mk (Ec c) Polynomial.X + algebraMap K[X] (EcCoord c) X) _
    (AdjoinRoot.root (Ec c).polynomial) = _
  simp [AdjoinRoot.liftAlgHom]

lemma sigmaCoordHom_invol (c : K) (z : EcCoord c) :
    sigmaCoordHom c (sigmaCoordHom c z) = z := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  simp only [map_add, map_smul, map_one, sigmaCoordHom_Y, AlgHom.commutes]
  have h2 : algebraMap K[X] (EcCoord c) X + algebraMap K[X] (EcCoord c) X = 0 :=
    CharTwo.add_self_eq_zero _
  rw [add_assoc, h2, add_zero]

def sigmaCoordEquiv (c : K) : EcCoord c ≃ₐ[K[X]] EcCoord c :=
  AlgEquiv.ofAlgHom (sigmaCoordHom c) (sigmaCoordHom c)
    (AlgHom.ext (sigmaCoordHom_invol c))
    (AlgHom.ext (sigmaCoordHom_invol c))

/-- The hyperelliptic involution `σ : K(E_c) ≃ₐ[K[X]] K(E_c)`. -/
def sigmaFuncEquiv (c : K) : EcFunc c ≃ₐ[K[X]] EcFunc c :=
  IsFractionRing.algEquivOfAlgEquiv (sigmaCoordEquiv c)

/-- `σ` viewed as a `K`-algebra endomorphism of `K(E_c)`. -/
def sigmaFunc (c : K) : EcFunc c →ₐ[K] EcFunc c :=
  (sigmaFuncEquiv c).toAlgHom.restrictScalars K

lemma sigmaFunc_poly (c : K) (p : K[X]) : sigmaFunc c (polyToFunc c p) = polyToFunc c p :=
  (sigmaFuncEquiv c).commutes p

lemma sigmaFunc_xBar (c : K) : sigmaFunc c (xBar c) = xBar c :=
  sigmaFunc_poly c X

lemma sigmaFunc_yBar (c : K) : sigmaFunc c (yBar c) = yBar c + xBar c := by
  change IsFractionRing.algEquivOfAlgEquiv (sigmaCoordEquiv c)
      (algebraMap (EcCoord c) (EcFunc c) (CoordinateRing.mk (Ec c) Polynomial.X)) = _
  rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  change algebraMap (EcCoord c) (EcFunc c) (sigmaCoordHom c (CoordinateRing.mk (Ec c) Polynomial.X)) = _
  rw [sigmaCoordHom_Y, map_add]
  congr 1

/-- Norm of `v ∈ K[E_c]`: `v * σ_R(v)` lies in `K[X]`. -/
lemma coord_mul_sigma_in_poly (c : K) (v : EcCoord c) :
    ∃ b : K[X], v * sigmaCoordHom c v = algebraMap K[X] (EcCoord c) b := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq v
  refine ⟨p ^ 2 + p * q * X + q ^ 2 * (X ^ 3 + C c * X), ?_⟩
  have hY := yBar_coord_eq c
  simp only [map_add, sigmaCoordHom_Y, Algebra.smul_def, mul_one,
    map_mul, map_pow, AlgHom.commutes]
  set P := algebraMap K[X] (EcCoord c) p
  set Q := algebraMap K[X] (EcCoord c) q
  set Xr := algebraMap K[X] (EcCoord c) X
  set Yr := CoordinateRing.mk (Ec c) Polynomial.X
  have h2pq : P * (Q * Yr) + Q * Yr * P = 0 := by
    rw [show P * (Q * Yr) + Q * Yr * P = (P * Q * Yr) + (P * Q * Yr) by ring]
    exact CharTwo.add_self_eq_zero _
  have hY' : Yr ^ 2 + Xr * Yr = Xr ^ 3 + algebraMap K[X] (EcCoord c) (C c) * Xr := by
    simpa only [map_add, map_mul, map_pow] using hY
  linear_combination Q ^ 2 * hY' + h2pq

/-- Fixed-field characterization: any `z ∈ K(E_c)` fixed by `σ` is a ratio of polynomials in `K[X]`. -/
lemma exists_poly_ratio_of_sigma_eq (c : K) {z : EcFunc c} (hz : sigmaFunc c z = z) :
    ∃ a b : K[X], b ≠ 0 ∧ z * polyToFunc c b = polyToFunc c a := by
  obtain ⟨⟨u, ⟨v, hv_mem⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (EcCoord c)) z
  have hv0 : v ≠ 0 := nonZeroDivisors.ne_zero hv_mem
  obtain ⟨b, hb⟩ := coord_mul_sigma_in_poly c v
  have hsv0 : sigmaCoordHom c v ≠ 0 := by
    intro h0
    have := congr_arg (sigmaCoordHom c) h0
    rw [sigmaCoordHom_invol, map_zero] at this
    exact hv0 this
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hb
    exact (mul_ne_zero hv0 hsv0) hb
  obtain ⟨a, d, had⟩ := CoordinateRing.exists_smul_basis_eq (u * sigmaCoordHom c v)
  have hmul : IsLocalization.mk' (EcFunc c) u ⟨v, hv_mem⟩ * polyToFunc c b =
      polyToFunc c a + polyToFunc c d * yBar c := by
    have hbF : polyToFunc c b =
        algebraMap (EcCoord c) (EcFunc c) v * algebraMap (EcCoord c) (EcFunc c) (sigmaCoordHom c v) := by
      rw [← map_mul, hb]
      exact IsScalarTower.algebraMap_apply K[X] (EcCoord c) (EcFunc c) b
    rw [hbF, ← mul_assoc, IsLocalization.mk'_spec (EcFunc c) u ⟨v, hv_mem⟩, ← map_mul, ← had]
    simp only [map_add, Algebra.smul_def, map_mul, mul_one]
    have haF : algebraMap (EcCoord c) (EcFunc c) (algebraMap K[X] (EcCoord c) a) = polyToFunc c a :=
      (IsScalarTower.algebraMap_apply K[X] (EcCoord c) (EcFunc c) a).symm
    have hdF : algebraMap (EcCoord c) (EcFunc c) (algebraMap K[X] (EcCoord c) d) = polyToFunc c d :=
      (IsScalarTower.algebraMap_apply K[X] (EcCoord c) (EcFunc c) d).symm
    rw [haF, hdF]
    rfl
  have hsig := congr_arg (sigmaFunc c) hmul
  rw [map_mul, hz, sigmaFunc_poly, map_add, map_mul, sigmaFunc_poly, sigmaFunc_poly,
    sigmaFunc_yBar, hmul] at hsig
  have hdx : polyToFunc c d * xBar c = 0 := by
    have : polyToFunc c a + polyToFunc c d * yBar c =
        polyToFunc c a + polyToFunc c d * yBar c + polyToFunc c d * xBar c := by
      linear_combination hsig
    exact (add_eq_left.mp this.symm)
  have hd0 : polyToFunc c d = 0 := (mul_eq_zero.mp hdx).resolve_right (xBar_ne_zero c)
  rw [hd0, zero_mul, add_zero] at hmul
  exact ⟨a, b, hb0, hmul⟩

/-- A point on `(Ec c ⁄ K(E_c))` has rational `x`-coordinate if its projective `xRep` is proportional
to `![φ a, φ b]` for some nonzero pair `(a, b) ∈ K[X]^2`. -/
def IsRationalX (c : K) (P : (EcF c).Point) : Prop :=
  ∃ (a b : K[X]), (a ≠ 0 ∨ b ≠ 0) ∧ ∃ t : EcFunc c, t ≠ 0 ∧
    t • P.xRep = ![polyToFunc c a, polyToFunc c b]

omit [CharP K 2] in
lemma isRationalX_zero (c : K) : IsRationalX c (0 : (EcF c).Point) := by
  refine ⟨1, 0, Or.inl one_ne_zero, 1, one_ne_zero, ?_⟩
  ext i; fin_cases i <;> simp [Point.xRep]

lemma isRationalX_of_sigma_neg (c : K) {P : (EcF c).Point}
    (hP : Point.map (W' := Ec c) (sigmaFunc c) P = -P) :
    IsRationalX c P := by
  match P with
  | 0 => exact isRationalX_zero c
  | .some x y h =>
    rw [Point.map_some, Point.neg_some, Point.some.injEq] at hP
    obtain ⟨a, b, hb0, hmul⟩ := exists_poly_ratio_of_sigma_eq c hP.1
    refine ⟨a, b, Or.inr hb0, polyToFunc c b, ?_, ?_⟩
    · intro h0
      exact hb0 (polyToFunc_injective c (by simpa using h0))
    · ext i; fin_cases i
      · simp [Point.xRep, mul_comm, hmul]
      · simp [Point.xRep]

/-- Height of a rational-`x` point `P ∈ (EcF c).Point`, defined via any polynomial
representative of `P.xRep`. -/
def ptHeight (c : K) (P : (EcF c).Point) : ℕ :=
  if h : IsRationalX c P then
    pairHeight h.choose h.choose_spec.choose
  else 0

omit [CharP K 2] in
lemma ptHeight_eq_pairHeight (c : K) {P : (EcF c).Point}
    {a b : K[X]} (hab : a ≠ 0 ∨ b ≠ 0) {t : EcFunc c} (ht : t ≠ 0)
    (hrep : t • P.xRep = ![polyToFunc c a, polyToFunc c b]) :
    ptHeight c P = pairHeight a b := by
  have hrat : IsRationalX c P := ⟨a, b, hab, t, ht, hrep⟩
  unfold ptHeight
  rw [dite_eq_left hrat]
  set a₁ := hrat.choose
  set b₁ := hrat.choose_spec.choose
  have h1 : a₁ ≠ 0 ∨ b₁ ≠ 0 := hrat.choose_spec.choose_spec.1
  obtain ⟨t₁, ht₁, hrep₁⟩ := hrat.choose_spec.choose_spec.2
  have h0_1 := congr_fun hrep₁ 0
  have h1_1 := congr_fun hrep₁ 1
  have h0_2 := congr_fun hrep 0
  have h1_2 := congr_fun hrep 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0_1 h1_1 h0_2 h1_2
  have hcrossF : polyToFunc c (a₁ * b) = polyToFunc c (b₁ * a) := by
    rw [map_mul, map_mul, ← h0_1, ← h1_1, ← h0_2, ← h1_2]
    ring
  exact pairHeight_eq_of_cross_mul h1 hab (polyToFunc_injective c hcrossF)

omit [CharP K 2] in
lemma ptHeight_zero (c : K) : ptHeight c (0 : (EcF c).Point) = 0 := by
  rw [ptHeight_eq_pairHeight c (a := 1) (b := 0) (Or.inl one_ne_zero) (t := 1) one_ne_zero
    (by ext i; fin_cases i <;> simp [Point.xRep])]
  exact pairHeight_zero_right 1

omit [CharP K 2] in
lemma ptHeight_neg (c : K) (P : (EcF c).Point) : ptHeight c (-P) = ptHeight c P := by
  by_cases h : IsRationalX c P
  · obtain ⟨a, b, hab, t, ht, hrep⟩ := h
    have hrep' : t • (-P).xRep = ![polyToFunc c a, polyToFunc c b] := by
      rw [Point.xRep_neg]; exact hrep
    rw [ptHeight_eq_pairHeight c hab ht hrep', ptHeight_eq_pairHeight c hab ht hrep]
  · have h' : ¬ IsRationalX c (-P) := by
      rintro ⟨a, b, hab, t, ht, hrep⟩
      rw [Point.xRep_neg] at hrep
      exact h ⟨a, b, hab, t, ht, hrep⟩
    simp [ptHeight, h, h']

/-- The **EXACT** parallelogram law for `ptHeight` on `E_c(K(E_c))` with ZERO error constant! -/
lemma ptHeight_parallelogram {c : K} (hc : c ≠ 0)
    {P Q : (EcF c).Point}
    (hP : IsRationalX c P) (hQ : IsRationalX c Q)
    (hadd : IsRationalX c (P + Q)) (hsub : IsRationalX c (P - Q)) :
    ptHeight c (P + Q) + ptHeight c (P - Q) = 2 * ptHeight c P + 2 * ptHeight c Q := by
  obtain ⟨a₁, b₁, hab₁, t₁, ht₁, hrep₁⟩ := hP
  obtain ⟨a₂, b₂, hab₂, t₂, ht₂, hrep₂⟩ := hQ
  obtain ⟨a₃, b₃, hab₃, t₃, ht₃, hrep₃⟩ := hadd
  obtain ⟨a₄, b₄, hab₄, t₄, ht₄, hrep₄⟩ := hsub
  rw [ptHeight_eq_pairHeight c hab₁ ht₁ hrep₁,
      ptHeight_eq_pairHeight c hab₂ ht₂ hrep₂,
      ptHeight_eq_pairHeight c hab₃ ht₃ hrep₃,
      ptHeight_eq_pairHeight c hab₄ ht₄ hrep₄]
  -- Build polynomial reps for `sym2x P Q` and `sym2x (P + Q) (P - Q)`
  set s := a₁ * a₂
  set t := a₁ * b₂ + b₁ * a₂
  set u := b₁ * b₂
  set s' := a₃ * a₄
  set t' := a₃ * b₄ + b₃ * a₄
  set u' := b₃ * b₄
  have hsymPQ : (t₁ * t₂) • P.sym2x Q = ![polyToFunc c s, polyToFunc c t, polyToFunc c u] := by
    have hp0 := congr_fun hrep₁ 0; have hp1 := congr_fun hrep₁ 1
    have hq0 := congr_fun hrep₂ 0; have hq1 := congr_fun hrep₂ 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hp0 hp1 hq0 hq1
    ext i; fin_cases i
    · change (t₁ * t₂) * (P.xRep 0 * Q.xRep 0) = polyToFunc c (a₁ * a₂)
      rw [map_mul, ← hp0, ← hq0]; ring
    · change (t₁ * t₂) * (P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0) =
        polyToFunc c (a₁ * b₂ + b₁ * a₂)
      rw [map_add, map_mul, map_mul, ← hp0, ← hp1, ← hq0, ← hq1]; ring
    · change (t₁ * t₂) * (P.xRep 1 * Q.xRep 1) = polyToFunc c (b₁ * b₂)
      rw [map_mul, ← hp1, ← hq1]; ring
  have hsymAddSub : (t₃ * t₄) • (P + Q).sym2x (P - Q) =
      ![polyToFunc c s', polyToFunc c t', polyToFunc c u'] := by
    have hp0 := congr_fun hrep₃ 0; have hp1 := congr_fun hrep₃ 1
    have hq0 := congr_fun hrep₄ 0; have hq1 := congr_fun hrep₄ 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hp0 hp1 hq0 hq1
    ext i; fin_cases i
    · change (t₃ * t₄) * ((P + Q).xRep 0 * (P - Q).xRep 0) = polyToFunc c (a₃ * a₄)
      rw [map_mul, ← hp0, ← hq0]; ring
    · change (t₃ * t₄) * ((P + Q).xRep 0 * (P - Q).xRep 1 + (P + Q).xRep 1 * (P - Q).xRep 0) =
        polyToFunc c (a₃ * b₄ + b₃ * a₄)
      rw [map_add, map_mul, map_mul, ← hp0, ← hp1, ← hq0, ← hq1]; ring
    · change (t₃ * t₄) * ((P + Q).xRep 1 * (P - Q).xRep 1) = polyToFunc c (b₃ * b₄)
      rw [map_mul, ← hp1, ← hq1]; ring
  -- Use Mathlib's `sym2x_add_sub_eq_addSubMap_sym2x`!
  obtain ⟨r, hr0, hr⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  -- Scale `hr` by `(t₁ * t₂)^2`
  have hmap_eval : ((t₁ * t₂) ^ 2 * r) • (P + Q).sym2x (P - Q) =
      ![polyToFunc c ((s + C c * u) ^ 2), polyToFunc c (s * u), polyToFunc c (t ^ 2)] := by
    rw [mul_smul, hr]
    have hev := addSubMap_Ec_eval c (P.sym2x Q)
    rw [hev]
    have hs0 : t₁ * t₂ * P.sym2x Q 0 = polyToFunc c s := by simpa using congr_fun hsymPQ 0
    have hs1 : t₁ * t₂ * P.sym2x Q 1 = polyToFunc c t := by simpa using congr_fun hsymPQ 1
    have hs2 : t₁ * t₂ * P.sym2x Q 2 = polyToFunc c u := by simpa using congr_fun hsymPQ 2
    have hcF : polyToFunc c (C c) = algebraMap K (EcFunc c) c := rfl
    ext i; fin_cases i
    · change (t₁ * t₂) ^ 2 * (P.sym2x Q 0 + algebraMap K (EcFunc c) c * P.sym2x Q 2) ^ 2 =
        polyToFunc c ((s + C c * u) ^ 2)
      rw [map_pow (polyToFunc c) (s + C c * u) 2, map_add (polyToFunc c) s (C c * u),
        map_mul (polyToFunc c) (C c) u, hcF, ← hs0, ← hs2]; ring
    · change (t₁ * t₂) ^ 2 * (P.sym2x Q 0 * P.sym2x Q 2) = polyToFunc c (s * u)
      rw [map_mul (polyToFunc c) s u, ← hs0, ← hs2]; ring
    · change (t₁ * t₂) ^ 2 * (P.sym2x Q 1) ^ 2 = polyToFunc c (t ^ 2)
      rw [map_pow (polyToFunc c) t 2, ← hs1]; ring
  -- Nonzero triple witnesses
  have hstu_nz : s ≠ 0 ∨ t ≠ 0 ∨ u ≠ 0 := by
    have hnzF : (t₁ * t₂) • P.sym2x Q ≠ 0 :=
      smul_ne_zero (mul_ne_zero ht₁ ht₂) (Point.sym2x_ne_zero P Q)
    rw [hsymPQ] at hnzF
    by_contra h
    push Not at h
    rcases h with ⟨hs0, ht0, hu0⟩
    apply hnzF
    ext i; fin_cases i <;> simp [hs0, ht0, hu0]
  have hstu'_nz : s' ≠ 0 ∨ t' ≠ 0 ∨ u' ≠ 0 := by
    have hnzF : (t₃ * t₄) • (P + Q).sym2x (P - Q) ≠ 0 :=
      smul_ne_zero (mul_ne_zero ht₃ ht₄) (Point.sym2x_ne_zero (P + Q) (P - Q))
    rw [hsymAddSub] at hnzF
    by_contra h
    push Not at h
    rcases h with ⟨hs0, ht0, hu0⟩
    apply hnzF
    ext i; fin_cases i <;> simp [hs0, ht0, hu0]
  have hmap_nz : (s + C c * u) ^ 2 ≠ 0 ∨ s * u ≠ 0 ∨ t ^ 2 ≠ 0 := by
    have hnzF : ((t₁ * t₂) ^ 2 * r) • (P + Q).sym2x (P - Q) ≠ 0 :=
      smul_ne_zero (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero ht₁ ht₂)) hr0)
        (Point.sym2x_ne_zero (P + Q) (P - Q))
    rw [hmap_eval] at hnzF
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2, h3⟩
    apply hnzF
    ext i; fin_cases i <;> simp [h1, h2, h3]
  -- Cross-multiplications show `(s', t', u')` is proportional to `((s + C c * u)^2, s * u, t^2)`
  have hA0 := congr_fun hsymAddSub 0
  have hA1 := congr_fun hsymAddSub 1
  have hA2 := congr_fun hsymAddSub 2
  have hB0 := congr_fun hmap_eval 0
  have hB1 := congr_fun hmap_eval 1
  have hB2 := congr_fun hmap_eval 2
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hA0 hA1 hA2 hB0 hB1 hB2
  have hst_eq : s' * (s * u) = t' * (s + C c * u) ^ 2 := polyToFunc_injective c (by
    rw [map_mul (polyToFunc c) s' (s * u), map_mul (polyToFunc c) t' ((s + C c * u) ^ 2),
      ← hA0, ← hA1, ← hB0, ← hB1]; ring)
  have hsu_eq : s' * t ^ 2 = u' * (s + C c * u) ^ 2 := polyToFunc_injective c (by
    rw [map_mul (polyToFunc c) s' (t ^ 2), map_mul (polyToFunc c) u' ((s + C c * u) ^ 2),
      ← hA0, ← hA2, ← hB0, ← hB2]; ring)
  have htu_eq : t' * t ^ 2 = u' * (s * u) := polyToFunc_injective c (by
    rw [map_mul (polyToFunc c) t' (t ^ 2), map_mul (polyToFunc c) u' (s * u),
      ← hA1, ← hA2, ← hB1, ← hB2]; ring)
  have htri_eq : tripleHeight s' t' u' = tripleHeight ((s + C c * u) ^ 2) (s * u) (t ^ 2) :=
    tripleHeight_eq_of_proportional hstu'_nz hmap_nz hst_eq hsu_eq htu_eq
  calc pairHeight a₃ b₃ + pairHeight a₄ b₄
      = tripleHeight s' t' u' := (tripleHeight_sym2x hab₃ hab₄).symm
    _ = tripleHeight ((s + C c * u) ^ 2) (s * u) (t ^ 2) := htri_eq
    _ = 2 * tripleHeight s t u := tripleHeight_addSubMap_Ec hc hstu_nz
    _ = 2 * (pairHeight a₁ b₁ + pairHeight a₂ b₂) := by rw [tripleHeight_sym2x hab₁ hab₂]
    _ = 2 * pairHeight a₁ b₁ + 2 * pairHeight a₂ b₂ := by ring

end CurveFunctionField

/-! ## Section 4: Generic point, Frobenius point, and explicit height of `P_q - P₀` -/

section FrobeniusHeight

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- The generic point `P₀ = (X̄, Ȳ)` on `E_c(K(E_c))`. -/
def genericPt {c : K} (hc : c ≠ 0) : (EcF c).Point :=
  letI : (EcF c).IsElliptic := Ec_baseChange_isElliptic hc
  Point.mk (yBar_equation c)

lemma yBar_pow_equation (c : K) :
    (EcF c).Equation (xBar c ^ Fintype.card K) (yBar c ^ Fintype.card K) := by
  rw [Ec_equation_iff]
  have heq := (Ec_equation_iff c (xBar c) (yBar c)).mp (yBar_equation c)
  have hq : Fintype.card K = 2 ^ finrankTwo K := card_eq_two_pow_finrank K
  have hpow := congr_arg (fun z : EcFunc c => z ^ (2 ^ finrankTwo K)) heq
  rw [add_pow_two_pow, add_pow_two_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
    mul_comm 2 (2 ^ finrankTwo K), mul_comm 3 (2 ^ finrankTwo K), pow_mul, pow_mul, ← hq,
    ← map_pow, FiniteField.pow_card c] at hpow
  exact hpow

/-- The Frobenius point `P_q = (X̄^q, Ȳ^q)` on `E_c(K(E_c))`. -/
def frobPt {c : K} (hc : c ≠ 0) : (EcF c).Point :=
  letI : (EcF c).IsElliptic := Ec_baseChange_isElliptic hc
  Point.mk (yBar_pow_equation c)

omit [Fintype K] in
lemma sigma_genericPt {c : K} (hc : c ≠ 0) :
    Point.map (W' := Ec c) (sigmaFunc c) (genericPt hc) = -(genericPt hc) := by
  unfold genericPt Point.mk
  rw [Point.map_some, Point.neg_some, Point.some.injEq]
  exact ⟨sigmaFunc_xBar c, by rw [sigmaFunc_yBar, Ec_negY]⟩

lemma sigma_frobPt {c : K} (hc : c ≠ 0) :
    Point.map (W' := Ec c) (sigmaFunc c) (frobPt hc) = -(frobPt hc) := by
  unfold frobPt Point.mk
  rw [Point.map_some, Point.neg_some, Point.some.injEq]
  refine ⟨by rw [map_pow, sigmaFunc_xBar], ?_⟩
  rw [map_pow, sigmaFunc_yBar, card_eq_two_pow_finrank K, add_pow_two_pow,
    ← card_eq_two_pow_finrank K, Ec_negY]

lemma sigma_zsmul_combo {c : K} (hc : c ≠ 0) (m n : ℤ) :
    Point.map (W' := Ec c) (sigmaFunc c) (m • genericPt hc + n • frobPt hc) =
      -(m • genericPt hc + n • frobPt hc) := by
  rw [map_add, map_zsmul, map_zsmul, sigma_genericPt, sigma_frobPt, smul_neg, smul_neg, neg_add]

lemma isRationalX_combo {c : K} (hc : c ≠ 0) (m n : ℤ) :
    IsRationalX c (m • genericPt hc + n • frobPt hc) :=
  isRationalX_of_sigma_neg c (sigma_zsmul_combo hc m n)

omit [Fintype K] in
lemma ptHeight_genericPt {c : K} (hc : c ≠ 0) : ptHeight c (genericPt hc) = 1 := by
  have hrep : (1 : EcFunc c) • (genericPt hc).xRep = ![polyToFunc c X, polyToFunc c 1] := by
    ext i; fin_cases i
    · simp [genericPt, Point.mk, Point.xRep, xBar]
    · simp [genericPt, Point.mk, Point.xRep]
  rw [ptHeight_eq_pairHeight c (a := X) (b := 1) (Or.inr one_ne_zero) one_ne_zero hrep]
  unfold pairHeight
  have hg : IsUnit (gcd (X : K[X]) 1) := by
    rw [gcd_one_right]; exact isUnit_one
  rw [natDegree_eq_zero_of_isUnit hg, natDegree_X, natDegree_one]
  simp

lemma ptHeight_frobPt {c : K} (hc : c ≠ 0) : ptHeight c (frobPt hc) = Fintype.card K := by
  have hrep : (1 : EcFunc c) • (frobPt hc).xRep =
      ![polyToFunc c (X ^ Fintype.card K), polyToFunc c 1] := by
    ext i; fin_cases i
    · simp [frobPt, Point.mk, Point.xRep, xBar]
    · simp [frobPt, Point.mk, Point.xRep]
  rw [ptHeight_eq_pairHeight c (a := X ^ Fintype.card K) (b := 1) (Or.inr one_ne_zero)
    one_ne_zero hrep]
  unfold pairHeight
  have hg : IsUnit (gcd (X ^ Fintype.card K : K[X]) 1) := by
    rw [gcd_one_right]; exact isUnit_one
  rw [natDegree_eq_zero_of_isUnit hg, natDegree_X_pow, natDegree_one]
  simp

/-- Helper: `2 ≤ Fintype.card K` for any finite field `K`. -/
lemma two_le_card (K : Type) [Field K] [Fintype K] : 2 ≤ Fintype.card K :=
  Fintype.one_lt_card

/-- Helper: for `i < finrankTwo K`, `2 ^ i ≤ Fintype.card K - 1`. -/
lemma two_pow_le_card_sub_one {i : ℕ} (hi : i < finrankTwo K) :
    2 ^ i ≤ Fintype.card K - 1 := by
  rw [card_eq_two_pow_finrank K]
  have hlt : 2 ^ i < 2 ^ finrankTwo K := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
  omega

/-- The Artin–Schreier polynomial `U(X) = X^{q-1} ∑_{i=0}^{f-1} (X^{2^i} + c^{2^i} X^{-2^i})`. -/
def Upoly (c : K) : K[X] :=
  ∑ i ∈ Finset.range (finrankTwo K),
    (X ^ (Fintype.card K - 1 + 2 ^ i) + C (c ^ (2 ^ i)) * X ^ (Fintype.card K - 1 - 2 ^ i))

/-- `A₁(X) = U(X) + 1`. -/
def A1poly (c : K) : K[X] := Upoly c + 1

/-- `B₁(X) = X^{q-1} + 1`. -/
def B1poly (K : Type) [Field K] [Fintype K] : K[X] :=
  X ^ (Fintype.card K - 1) + 1

/-- Numerator `N₁(X) = X (A₁^2 + A₁ B₁ + X^q B₁^2) + c B₁^2` of `x(P_q - P₀)`. -/
def N1poly (c : K) : K[X] :=
  X * (A1poly c ^ 2 + A1poly c * B1poly K + X ^ Fintype.card K * B1poly K ^ 2) +
    C c * B1poly K ^ 2

/-- Denominator `D₁(X) = X B₁(X)^2` of `x(P_q - P₀)`. -/
def D1poly (K : Type) [Field K] [Fintype K] : K[X] :=
  X * B1poly K ^ 2

omit [CharP K 2] in
lemma B1poly_natDegree : (B1poly K).natDegree = Fintype.card K - 1 := by
  unfold B1poly
  have h2 := two_le_card K
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_one]; omega),
    natDegree_X_pow]

omit [CharP K 2] in
lemma B1poly_ne_zero : B1poly K ≠ 0 := by
  intro h0
  have hd := B1poly_natDegree (K := K)
  rw [h0, natDegree_zero] at hd
  have h2 := two_le_card K
  omega

omit [CharP K 2] in
lemma D1poly_natDegree : (D1poly K).natDegree = 2 * Fintype.card K - 1 := by
  unfold D1poly
  have hB : B1poly K ≠ 0 := B1poly_ne_zero
  rw [natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hB), natDegree_X, natDegree_pow,
    B1poly_natDegree]
  have h2 := two_le_card K
  omega

omit [CharP K 2] in
lemma D1poly_ne_zero : D1poly K ≠ 0 :=
  mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 B1poly_ne_zero)

omit [CharP K 2] in
lemma xBar_pow_card_ne_xBar (c : K) : xBar c ^ Fintype.card K ≠ xBar c := by
  intro h
  have hpoly : polyToFunc c (X ^ Fintype.card K) = polyToFunc c X := by
    simpa [xBar, map_pow] using h
  have hX : (X ^ Fintype.card K : K[X]) = X := polyToFunc_injective c hpoly
  have hdeg := congr_arg Polynomial.natDegree hX
  rw [natDegree_X_pow, natDegree_X] at hdeg
  have h2 := two_le_card K
  omega

/-- Characteristic-2 Frobenius square of a finite sum. -/
lemma sum_sq_charTwo {R : Type*} [CommRing R] [CharP R 2] {ι : Type*} (s : Finset ι) (g : ι → R) :
    (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, g i ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, CharTwo.add_sq, ih]

/-- Artin–Schreier relation in `K(E_c)`: `X̄^{q-1} * (s^q + s) = φ(U)` where `s = Ȳ / X̄`. -/
lemma xBar_pow_mul_as_eq_Upoly (c : K) :
    xBar c ^ (Fintype.card K - 1) * ((yBar c / xBar c) ^ Fintype.card K + (yBar c / xBar c)) =
      polyToFunc c (Upoly c) := by
  set x := xBar c
  set y := yBar c
  set s := y / x
  have hx : x ≠ 0 := xBar_ne_zero c
  have heq : y ^ 2 + x * y = x ^ 3 + algebraMap K (EcFunc c) c * x :=
    (Ec_equation_iff c x y).mp (yBar_equation c)
  have hs : s ^ 2 + s = x + algebraMap K (EcFunc c) c * x⁻¹ := by
    dsimp [s]
    field_simp [hx]
    linear_combination heq
  rw [card_eq_two_pow_finrank K, artin_schreier_iter_sum s (finrankTwo K),
    ← card_eq_two_pow_finrank K, Finset.mul_sum]
  unfold Upoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < finrankTwo K := Finset.mem_range.mp hi
  have hle : 2 ^ i ≤ Fintype.card K - 1 := two_pow_le_card_sub_one hi'
  rw [hs, add_pow_two_pow, mul_pow, mul_add]
  simp only [map_add, map_mul, map_pow]
  have hcF : polyToFunc c (C c) = algebraMap K (EcFunc c) c := rfl
  have hxF : polyToFunc c X = x := rfl
  rw [hcF, hxF, ← pow_add]
  congr 1
  rw [inv_pow, ← mul_assoc, mul_comm (x ^ (Fintype.card K - 1)), mul_assoc]
  congr 1
  have hsplit : Fintype.card K - 1 = (Fintype.card K - 1 - 2 ^ i) + 2 ^ i := (Nat.sub_add_cancel hle).symm
  conv_lhs => rw [hsplit]
  rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx), mul_one]

/-- Exact height formula `ptHeight c (P_q - P₀) = pairHeight (N₁) (D₁)`. -/
lemma ptHeight_frob_sub_generic {c : K} (hc : c ≠ 0) :
    ptHeight c (frobPt hc - genericPt hc) = pairHeight (N1poly c) (D1poly K) := by
  have hxne : xBar c ^ Fintype.card K ≠ xBar c := xBar_pow_card_ne_xBar c
  have hsub_eq : frobPt hc - genericPt hc =
      frobPt hc + (-genericPt hc) := sub_eq_add_neg _ _
  -- Compute `(frobPt hc - genericPt hc).xRep` explicitly
  have hDne : polyToFunc c (D1poly K) ≠ 0 := fun h0 =>
    D1poly_ne_zero (polyToFunc_injective c (by simpa using h0))
  have hBne : polyToFunc c (B1poly K) ≠ 0 := fun h0 =>
    B1poly_ne_zero (polyToFunc_injective c (by simpa using h0))
  have hx0 : xBar c ≠ 0 := xBar_ne_zero c
  have h2 := two_le_card K
  have hxq_split : xBar c ^ Fintype.card K = xBar c * xBar c ^ (Fintype.card K - 1) := by
    conv_lhs => rw [show Fintype.card K = 1 + (Fintype.card K - 1) by omega]
    rw [pow_add, pow_one]
  have hB_eval : polyToFunc c (B1poly K) = xBar c ^ (Fintype.card K - 1) + 1 := by
    simp [B1poly, xBar]
  have hdenom : xBar c ^ Fintype.card K - xBar c = xBar c * polyToFunc c (B1poly K) := by
    rw [CharTwo.sub_eq_add, hB_eval, hxq_split]
    ring
  -- Express slope `ℓ` as `s + φ(A₁)/φ(B₁)`
  set x := xBar c
  set y := yBar c
  set s := y / x
  set φA := polyToFunc c (A1poly c)
  set φB := polyToFunc c (B1poly K)
  have hslope_eq : (y ^ Fintype.card K - (y + x)) / (x ^ Fintype.card K - x) = s + φA / φB := by
    have hnum_eq : y ^ Fintype.card K + y + x = x * (s * φB + φA) := by
      have hU := xBar_pow_mul_as_eq_Upoly c
      have hA_eval : φA = polyToFunc c (Upoly c) + 1 := by simp [φA, A1poly]
      have hy_eq : y = x * s := by dsimp [s]; field_simp [hx0]
      have hyq_eq : y ^ Fintype.card K = x * (x ^ (Fintype.card K - 1) * s ^ Fintype.card K) := by
        rw [hy_eq, mul_pow, hxq_split]; ring
      rw [hyq_eq, hy_eq, hA_eval, ← hU, hB_eval]
      have h2x : x * (x ^ (Fintype.card K - 1) * s) + x * (x ^ (Fintype.card K - 1) * s) = 0 :=
        CharTwo.add_self_eq_zero _
      linear_combination -h2x
    rw [CharTwo.sub_eq_add, ← add_assoc, hnum_eq, hdenom]
    field_simp [hx0, hBne]
  -- Now evaluate `x(P_q - P₀)`
  have haddX_eq :
      (EcF c).addX (x ^ Fintype.card K) x
          ((EcF c).slope (x ^ Fintype.card K) x (y ^ Fintype.card K) ((EcF c).negY x y)) =
        polyToFunc c (N1poly c) / polyToFunc c (D1poly K) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hxne, Ec_negY, hslope_eq]
    simp only [WeierstrassCurve.Affine.addX, Ec, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      map_one, map_zero, one_mul, CharTwo.sub_eq_add, add_zero]
    rw [CharTwo.add_sq]
    have heq : y ^ 2 + x * y = x ^ 3 + algebraMap K (EcFunc c) c * x :=
      (Ec_equation_iff c x y).mp (yBar_equation c)
    have hs : s ^ 2 + s = x + algebraMap K (EcFunc c) c * x⁻¹ := by
      dsimp [s]
      field_simp [hx0]
      linear_combination heq
    have hN_eval : polyToFunc c (N1poly c) =
        x * (φA ^ 2 + φA * φB + x ^ Fintype.card K * φB ^ 2) +
          algebraMap K (EcFunc c) c * φB ^ 2 := by
      unfold N1poly
      simp only [map_add, map_mul, map_pow]
      rfl
    have hD_eval : polyToFunc c (D1poly K) = x * φB ^ 2 := by
      unfold D1poly
      simp only [map_mul, map_pow]
      rfl
    rw [hN_eval, hD_eval]
    have hxx : x + x = 0 := CharTwo.add_self_eq_zero x
    have hcomb : s ^ 2 + (φA / φB) ^ 2 + (s + φA / φB) + x ^ Fintype.card K + x =
        (s ^ 2 + s) + (φA / φB) ^ 2 + φA / φB + x ^ Fintype.card K + x := by ring
    rw [hcomb, hs]
    field_simp [hx0, hBne]
    linear_combination x * φB ^ 2 * hxx
  -- Apply `ptHeight_eq_pairHeight`!
  have hrep : polyToFunc c (D1poly K) • (frobPt hc - genericPt hc).xRep =
      ![polyToFunc c (N1poly c), polyToFunc c (D1poly K)] := by
    rw [hsub_eq]
    unfold frobPt genericPt Point.mk
    rw [Point.neg_some, Point.add_of_X_ne hxne]
    ext i; fin_cases i
    · change polyToFunc c (D1poly K) *
        (EcF c).addX (x ^ Fintype.card K) x
          ((EcF c).slope (x ^ Fintype.card K) x (y ^ Fintype.card K) ((EcF c).negY x y)) =
        polyToFunc c (N1poly c)
      rw [haddX_eq, mul_div_cancel₀ _ hDne]
    · simp [Point.xRep]
  exact ptHeight_eq_pairHeight c (Or.inr D1poly_ne_zero) hDne hrep

/-- Polynomial telescoping identity in `K[X]` for `U(X)`:
`X * U^2 + X^q * U = X^{3q-1} + X^{2q} + C c * X^{2q-2} + C c * X^{q-1}`. -/
lemma Upoly_telescoping (c : K) :
    X * Upoly c ^ 2 + X ^ Fintype.card K * Upoly c =
      X ^ (3 * Fintype.card K - 1) + X ^ (2 * Fintype.card K) +
        C c * X ^ (2 * Fintype.card K - 2) + C c * X ^ (Fintype.card K - 1) := by
  set f := finrankTwo K
  set q := Fintype.card K
  have hq : q = 2 ^ f := card_eq_two_pow_finrank K
  have hf : 0 < f := finrankTwo_pos K
  have h2 : 2 ≤ q := two_le_card K
  set Upos : K[X] := ∑ i ∈ Finset.range f, X ^ (q - 1 + 2 ^ i)
  set Uneg : K[X] := ∑ i ∈ Finset.range f, C (c ^ 2 ^ i) * X ^ (q - 1 - 2 ^ i)
  have hU : Upoly c = Upos + Uneg := by
    unfold Upoly; exact Finset.sum_add_distrib
  have hpos : X * Upos ^ 2 + X ^ q * Upos = X ^ (3 * q - 1) + X ^ (2 * q) := by
    have h1 : X * Upos ^ 2 = ∑ i ∈ Finset.range f, X ^ (2 * q - 1 + 2 ^ (i + 1)) := by
      rw [show Upos ^ 2 = ∑ i ∈ Finset.range f, (X ^ (q - 1 + 2 ^ i)) ^ 2 from sum_sq_charTwo _ _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_succ']
      congr 1
      rw [pow_succ']
      omega
    have h2' : X ^ q * Upos = ∑ i ∈ Finset.range f, X ^ (2 * q - 1 + 2 ^ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← pow_add]
      congr 1
      omega
    rw [h1, h2']
    have hs1 := Finset.sum_range_succ (fun i => (X : K[X]) ^ (2 * q - 1 + 2 ^ i)) f
    have hs2 := Finset.sum_range_succ' (fun i => (X : K[X]) ^ (2 * q - 1 + 2 ^ i)) f
    have heq := hs2.symm.trans hs1
    rw [pow_zero, ← hq] at heq
    have hexp1 : 2 * q - 1 + q = 3 * q - 1 := by omega
    have hexp2 : 2 * q - 1 + 1 = 2 * q := by omega
    rw [hexp1, hexp2] at heq
    -- In char 2, `A + X^{2q} = B + X^{3q-1}` implies `A + B = X^{3q-1} + X^{2q}`
    have hA : (∑ k ∈ Finset.range f, (X : K[X]) ^ (2 * q - 1 + 2 ^ (k + 1))) +
        (∑ k ∈ Finset.range f, (X : K[X]) ^ (2 * q - 1 + 2 ^ k)) =
        (∑ k ∈ Finset.range f, (X : K[X]) ^ (2 * q - 1 + 2 ^ (k + 1)) + X ^ (2 * q)) +
        (∑ k ∈ Finset.range f, (X : K[X]) ^ (2 * q - 1 + 2 ^ k) + X ^ (3 * q - 1)) +
        (X ^ (3 * q - 1) + X ^ (2 * q)) := by
      have hc1 : (X : K[X]) ^ (2 * q) + X ^ (2 * q) = 0 := CharTwo.add_self_eq_zero _
      have hc2 : (X : K[X]) ^ (3 * q - 1) + X ^ (3 * q - 1) = 0 := CharTwo.add_self_eq_zero _
      linear_combination -hc1 - hc2
    rw [hA, heq, CharTwo.add_self_eq_zero, zero_add]
  have hneg : X * Uneg ^ 2 + X ^ q * Uneg = C c * X ^ (2 * q - 2) + C c * X ^ (q - 1) := by
    have h1 : X * Uneg ^ 2 = ∑ i ∈ Finset.range f, C (c ^ 2 ^ (i + 1)) * X ^ (2 * q - 1 - 2 ^ (i + 1)) := by
      rw [show Uneg ^ 2 = ∑ i ∈ Finset.range f, (C (c ^ 2 ^ i) * X ^ (q - 1 - 2 ^ i)) ^ 2 from
        sum_sq_charTwo _ _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < f := Finset.mem_range.mp hi
      have hle : 2 ^ i ≤ q - 1 := two_pow_le_card_sub_one hi'
      rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (2 ^ i) 2, ← pow_succ', ← pow_mul]
      rw [mul_left_comm, ← pow_succ']
      congr 2
      rw [pow_succ']
      omega
    have h2' : X ^ q * Uneg = ∑ i ∈ Finset.range f, C (c ^ 2 ^ i) * X ^ (2 * q - 1 - 2 ^ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < f := Finset.mem_range.mp hi
      have hle : 2 ^ i ≤ q - 1 := two_pow_le_card_sub_one hi'
      rw [mul_left_comm, ← pow_add]
      congr 2
      omega
    rw [h1, h2']
    have hs1 := Finset.sum_range_succ (fun i => C (c ^ 2 ^ i) * (X : K[X]) ^ (2 * q - 1 - 2 ^ i)) f
    have hs2 := Finset.sum_range_succ' (fun i => C (c ^ 2 ^ i) * (X : K[X]) ^ (2 * q - 1 - 2 ^ i)) f
    have heq := hs2.symm.trans hs1
    rw [pow_zero, pow_one, ← hq, FiniteField.pow_card c] at heq
    have hexp1 : 2 * q - 1 - q = q - 1 := by omega
    have hexp2 : 2 * q - 1 - 1 = 2 * q - 2 := by omega
    rw [hexp1, hexp2] at heq
    have hA : (∑ k ∈ Finset.range f, C (c ^ 2 ^ (k + 1)) * (X : K[X]) ^ (2 * q - 1 - 2 ^ (k + 1))) +
        (∑ k ∈ Finset.range f, C (c ^ 2 ^ k) * (X : K[X]) ^ (2 * q - 1 - 2 ^ k)) =
        ((∑ k ∈ Finset.range f, C (c ^ 2 ^ (k + 1)) * (X : K[X]) ^ (2 * q - 1 - 2 ^ (k + 1))) +
          C c * X ^ (2 * q - 2)) +
        ((∑ k ∈ Finset.range f, C (c ^ 2 ^ k) * (X : K[X]) ^ (2 * q - 1 - 2 ^ k)) +
          C c * X ^ (q - 1)) +
        (C c * X ^ (2 * q - 2) + C c * X ^ (q - 1)) := by
      have hc1 : C c * (X : K[X]) ^ (2 * q - 2) + C c * X ^ (2 * q - 2) = 0 :=
        CharTwo.add_self_eq_zero _
      have hc2 : C c * (X : K[X]) ^ (q - 1) + C c * X ^ (q - 1) = 0 :=
        CharTwo.add_self_eq_zero _
      linear_combination -hc1 - hc2
    rw [hA, heq, CharTwo.add_self_eq_zero, zero_add]
  rw [hU, CharTwo.add_sq]
  linear_combination hpos + hneg

/-- Exact closed form of `N₁(X)`:
`N₁(X) = X^{2q} + (X * U(X) + X^{q+1} + X^q + C c * X^{q-1} + C c)`. -/
lemma N1poly_closed_form (c : K) :
    N1poly c = X ^ (2 * Fintype.card K) +
      (X * Upoly c + X ^ (Fintype.card K + 1) + X ^ Fintype.card K +
        C c * X ^ (Fintype.card K - 1) + C c) := by
  set q := Fintype.card K
  have h2 : 2 ≤ q := two_le_card K
  unfold N1poly A1poly B1poly
  rw [CharTwo.add_sq, CharTwo.add_sq, one_pow]
  have htel := Upoly_telescoping c
  have hpow1 : (X : K[X]) * (X ^ (q - 1)) = X ^ q := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpow2 : ((X : K[X]) ^ (q - 1)) ^ 2 = X ^ (2 * q - 2) := by
    rw [← pow_mul]; congr 1; omega
  have hpow3 : (X : K[X]) * (X ^ q * X ^ (2 * q - 2)) = X ^ (3 * q - 1) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  have hpow4 : (X : K[X]) * X ^ q = X ^ (q + 1) := by
    rw [← pow_succ']
  change X * ((Upoly c ^ 2 + 1) + (Upoly c + 1) * (X ^ (q - 1) + 1) +
      X ^ q * (((X : K[X]) ^ (q - 1)) ^ 2 + 1)) + C c * (((X : K[X]) ^ (q - 1)) ^ 2 + 1) = _
  rw [hpow2]
  have hz1 : (X : K[X]) + X = 0 := CharTwo.add_self_eq_zero _
  have hz2 : (X : K[X]) ^ (3 * q - 1) + X ^ (3 * q - 1) = 0 := CharTwo.add_self_eq_zero _
  have hz3 : C c * (X : K[X]) ^ (2 * q - 2) + C c * X ^ (2 * q - 2) = 0 :=
    CharTwo.add_self_eq_zero _
  linear_combination htel + hz1 + hz2 + hz3 + Upoly c * hpow1 + hpow1 + hpow3 + hpow4

omit [Fintype K] [CharP K 2] in
lemma natDegree_sum_le_of_forall {ι : Type*} (s : Finset ι) (g : ι → K[X]) (d : ℕ)
    (h : ∀ i ∈ s, (g i).natDegree ≤ d) : (∑ i ∈ s, g i).natDegree ≤ d := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (natDegree_add_le _ _).trans
      (max_le (h a (Finset.mem_cons_self a s)) (ih fun i hi => h i (Finset.mem_cons_of_mem hi)))

lemma N1poly_natDegree (c : K) : (N1poly c).natDegree = 2 * Fintype.card K := by
  rw [N1poly_closed_form c]
  set q := Fintype.card K
  have hq : q = 2 ^ finrankTwo K := card_eq_two_pow_finrank K
  have h2 : 2 ≤ q := two_le_card K
  have hU_lt : (X * Upoly c).natDegree < 2 * q := by
    unfold Upoly
    rw [Finset.mul_sum]
    have hsum_le : (∑ i ∈ Finset.range (finrankTwo K),
        X * (X ^ (Fintype.card K - 1 + 2 ^ i) + C (c ^ 2 ^ i) * X ^ (Fintype.card K - 1 - 2 ^ i))).natDegree ≤
        2 * q - 1 := by
      refine natDegree_sum_le_of_forall _ _ (2 * q - 1) fun i hi => ?_
      have hi' : i < finrankTwo K := Finset.mem_range.mp hi
      have hpow_lt : 2 ^ i < q := by
        rw [hq]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hi'
      rw [mul_add]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · calc (X * (X : K[X]) ^ (Fintype.card K - 1 + 2 ^ i)).natDegree
            ≤ X.natDegree + ((X : K[X]) ^ (Fintype.card K - 1 + 2 ^ i)).natDegree := natDegree_mul_le
          _ = 1 + (q - 1 + 2 ^ i) := by rw [natDegree_X, natDegree_X_pow]
          _ ≤ 2 * q - 1 := by omega
      · calc (X * (C (c ^ 2 ^ i) * (X : K[X]) ^ (Fintype.card K - 1 - 2 ^ i))).natDegree
            ≤ X.natDegree + (C (c ^ 2 ^ i) * (X : K[X]) ^ (Fintype.card K - 1 - 2 ^ i)).natDegree := natDegree_mul_le
          _ ≤ 1 + ((C (c ^ 2 ^ i)).natDegree + ((X : K[X]) ^ (Fintype.card K - 1 - 2 ^ i)).natDegree) := by
              rw [natDegree_X]; exact Nat.add_le_add_left natDegree_mul_le 1
          _ = 1 + (0 + (q - 1 - 2 ^ i)) := by rw [natDegree_C, natDegree_X_pow]
          _ ≤ 1 + (0 + (q - 1)) := Nat.add_le_add_left (Nat.add_le_add_left (Nat.sub_le _ _) 0) 1
          _ ≤ 2 * q - 1 := by omega
    omega
  have htail_lt : (X * Upoly c + X ^ (q + 1) + X ^ q + C c * X ^ (q - 1) + C c).natDegree <
      ((X : K[X]) ^ (2 * q)).natDegree := by
    rw [natDegree_X_pow]
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by rw [natDegree_C]; omega))
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by rw [natDegree_X_pow]; omega))
      refine (natDegree_add_le _ _).trans_lt (max_lt hU_lt (by rw [natDegree_X_pow]; omega))
    · calc (C c * (X : K[X]) ^ (q - 1)).natDegree
          ≤ (C c).natDegree + ((X : K[X]) ^ (q - 1)).natDegree := natDegree_mul_le
        _ = 0 + (q - 1) := by rw [natDegree_C, natDegree_X_pow]
        _ < 2 * q := by omega
  rw [natDegree_add_eq_left_of_natDegree_lt htail_lt, natDegree_X_pow]

/-! ### Exact factorization of `B₁(X)` and computation of `deg gcd(N₁, D₁)` -/

omit [CharP K 2] in
lemma pow_card_sub_one_eq_one {t : K} (ht : t ≠ 0) : t ^ (Fintype.card K - 1) = 1 := by
  have h2 := two_le_card K
  have hmul : t * t ^ (Fintype.card K - 1) = t * 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega), FiniteField.pow_card t, mul_one]
  exact mul_left_cancel₀ ht hmul

omit [Fintype K] [CharP K 2] in
lemma isCoprime_X_sub_C_of_ne {a b : K} (hab : a ≠ b) :
    IsCoprime (X - C a : K[X]) (X - C b) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have h1 : C (b - a)⁻¹ * (X - C a) + (-C (b - a)⁻¹) * (X - C b) =
      C ((b - a)⁻¹ * (b - a)) := by
    rw [map_mul, map_sub]
    ring
  rw [h1, inv_mul_cancel₀ hne, map_one]

omit [Fintype K] [CharP K 2] in
lemma isCoprime_of_eval_ne_zero {p : K[X]} {a : K} (ha : p.eval a ≠ 0) :
    IsCoprime p (X - C a) := by
  have hirr : Irreducible (X - C a : K[X]) := irreducible_X_sub_C a
  have hndvd : ¬ (X - C a) ∣ p := by
    intro hd
    exact ha (dvd_iff_isRoot.mp hd)
  exact (hirr.coprime_iff_not_dvd.mpr hndvd).symm

lemma B1poly_eq_prod : B1poly K = ∏ t ∈ nonzeroFinset K, (X - C t) := by
  set P : K[X] := ∏ t ∈ nonzeroFinset K, (X - C t)
  have h2 := two_le_card K
  have hP_dvd : P ∣ B1poly K := by
    refine Finset.prod_dvd_of_coprime (fun t₁ _ t₂ _ hne => isCoprime_X_sub_C_of_ne hne) ?_
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_filter.mp ht).2
    rw [dvd_iff_isRoot, IsRoot.def]
    simp [B1poly, pow_card_sub_one_eq_one ht0, CharTwo.add_self_eq_zero]
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun t _ => monic_X_sub_C t
  have hB_monic : (B1poly K).Monic := by
    unfold B1poly
    exact (monic_X_pow (Fintype.card K - 1)).add_of_left
      (by rw [degree_one, degree_X_pow]; exact_mod_cast (by omega : 0 < Fintype.card K - 1))
  have hP_deg : P.natDegree = Fintype.card K - 1 := by
    rw [natDegree_prod_of_monic _ _ (fun t _ => monic_X_sub_C t)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      nonzeroFinset_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  obtain ⟨Q, hQ⟩ := hP_dvd
  have hQ_ne : Q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hQ; exact B1poly_ne_zero hQ
  have hQ_deg : Q.natDegree = 0 := by
    have hdeg := congr_arg Polynomial.natDegree hQ
    rw [B1poly_natDegree, natDegree_mul hP_monic.ne_zero hQ_ne, hP_deg] at hdeg
    omega
  have hQ_lc : Q.leadingCoeff = 1 := by
    have hlc := congr_arg Polynomial.leadingCoeff hQ
    rw [hB_monic.leadingCoeff, leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ1 : Q = 1 := by
    have hcoeff0 : Q.coeff 0 = 1 := by
      rw [← hQ_deg]
      exact hQ_lc
    rw [eq_C_of_natDegree_eq_zero hQ_deg, hcoeff0, map_one]
  rw [hQ, hQ1, mul_one]

/-- Evaluation of `Upoly c` at `t ≠ 0` gives the absolute trace `Tr(t + c t⁻¹)`. -/
lemma eval_Upoly_eq_absTrace (c : K) {t : K} (ht : t ≠ 0) :
    (Upoly c).eval t = ((absTrace (t + c * t⁻¹)).val : K) := by
  rw [absTrace_cast_eq_sum_pow]
  unfold Upoly
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < finrankTwo K := Finset.mem_range.mp hi
  have hle : 2 ^ i ≤ Fintype.card K - 1 := two_pow_le_card_sub_one hi'
  have ht1 : t ^ (Fintype.card K - 1) = 1 := pow_card_sub_one_eq_one ht
  rw [eval_add, eval_mul, eval_C, eval_pow, eval_pow, eval_X, add_pow_two_pow, mul_pow]
  have h1 : t ^ (Fintype.card K - 1 + 2 ^ i) = t ^ (2 ^ i) := by
    rw [pow_add, ht1, one_mul]
  have h2 : t ^ (Fintype.card K - 1 - 2 ^ i) = (t⁻¹) ^ (2 ^ i) := by
    have hmul : t ^ (Fintype.card K - 1 - 2 ^ i) * t ^ (2 ^ i) = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hle, ht1]
    have hmul2 : (t⁻¹) ^ (2 ^ i) * t ^ (2 ^ i) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ ht, one_pow]
    exact mul_right_cancel₀ (pow_ne_zero _ ht) (hmul.trans hmul2.symm)
  rw [h1, h2]

/-- Partition of `Kˣ` according to `Tr(t + c t⁻¹) = 0` or `1`. -/
def S0set (c : K) : Finset K :=
  (nonzeroFinset K).filter fun t => absTrace (t + c * t⁻¹) = 0

def S1set (c : K) : Finset K :=
  (nonzeroFinset K).filter fun t => absTrace (t + c * t⁻¹) = 1

lemma disjoint_S0_S1 (c : K) : Disjoint (S0set c) (S1set c) := by
  rw [Finset.disjoint_left]
  intro t ht0 ht1
  have h0 := (Finset.mem_filter.mp ht0).2
  have h1 := (Finset.mem_filter.mp ht1).2
  rw [h0] at h1
  exact zero_ne_one h1

lemma S0_union_S1 (c : K) : S0set c ∪ S1set c = nonzeroFinset K := by
  ext t
  simp only [S0set, S1set, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases CP20.Parity.bit (absTrace (t + c * t⁻¹)) with h0 | h1
    · exact Or.inl ⟨h, h0⟩
    · exact Or.inr ⟨h, h1⟩

/-- Exact degree of `gcd (N₁) (D₁)` equals `2 * |S₁|`. -/
lemma gcd_N1_D1_natDegree {c : K} (hc : c ≠ 0) :
    (gcd (N1poly c) (D1poly K)).natDegree = 2 * (S1set c).card := by
  set G : K[X] := ∏ t ∈ S1set c, (X - C t) ^ 2
  set D₀ : K[X] := X * ∏ t ∈ S0set c, (X - C t) ^ 2
  have hD1_fac : D1poly K = G * D₀ := by
    unfold D1poly
    rw [B1poly_eq_prod, ← S0_union_S1 c, Finset.prod_union (disjoint_S0_S1 c), mul_pow,
      ← Finset.prod_pow, ← Finset.prod_pow]
    dsimp [G, D₀]
    ring
  have hG_monic : G.Monic :=
    monic_prod_of_monic _ _ fun t _ => (monic_X_sub_C t).pow 2
  have hG_deg : G.natDegree = 2 * (S1set c).card := by
    rw [natDegree_prod_of_monic _ _ (fun t _ => (monic_X_sub_C t).pow 2)]
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one, Finset.sum_const, smul_eq_mul]
    ring
  have hD0_ne : D₀ ≠ 0 := by
    have hpm : (∏ t ∈ S0set c, (X - C t) ^ 2).Monic :=
      monic_prod_of_monic _ _ fun t _ => (monic_X_sub_C t).pow 2
    exact mul_ne_zero Polynomial.X_ne_zero hpm.ne_zero
  -- Step 1: `G ∣ N1poly c`
  have hG_dvd : G ∣ N1poly c := by
    refine Finset.prod_dvd_of_coprime
      (fun t₁ _ t₂ _ hne => (isCoprime_X_sub_C_of_ne hne).pow) ?_
    intro t ht
    have ht_nz : t ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    have htr : absTrace (t + c * t⁻¹) = 1 := (Finset.mem_filter.mp ht).2
    have hA_root : (X - C t) ∣ A1poly c := by
      rw [dvd_iff_isRoot, IsRoot.def]
      unfold A1poly
      rw [eval_add, eval_Upoly_eq_absTrace c ht_nz, htr, eval_one, ZMod.val_one, Nat.cast_one]
      exact CharTwo.add_self_eq_zero 1
    have hB_root : (X - C t) ∣ B1poly K := by
      rw [dvd_iff_isRoot, IsRoot.def]
      unfold B1poly
      rw [eval_add, eval_pow, eval_X, eval_one, pow_card_sub_one_eq_one ht_nz]
      exact CharTwo.add_self_eq_zero 1
    unfold N1poly
    refine dvd_add ?_ (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hB_root 2) _)
    refine dvd_mul_of_dvd_right ?_ X
    refine dvd_add (dvd_add (pow_dvd_pow_of_dvd hA_root 2) ?_)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hB_root 2) _)
    rw [sq]
    exact mul_dvd_mul hA_root hB_root
  -- Step 2: `IsCoprime (N1poly c) D₀`
  have hcop : IsCoprime (N1poly c) D₀ := by
    dsimp [D₀]
    refine IsCoprime.mul_right ?_ ?_
    · -- `IsCoprime (N1poly c) X`
      have hX : (X : K[X]) = X - C 0 := by simp
      rw [hX]
      refine isCoprime_of_eval_ne_zero ?_
      have h2 := two_le_card K
      have hB0 : (B1poly K).eval 0 = 1 := by
        unfold B1poly
        rw [eval_add, eval_pow, eval_X, eval_one, zero_pow (by omega), zero_add]
      unfold N1poly
      rw [eval_add, eval_mul, eval_X, zero_mul, zero_add, eval_mul, eval_C, eval_pow, hB0,
        one_pow, mul_one]
      exact hc
    · -- `IsCoprime (N1poly c) (∏ t ∈ S0set c, (X - C t) ^ 2)`
      refine IsCoprime.prod_right fun t ht => (isCoprime_of_eval_ne_zero ?_).pow_right
      have ht_nz : t ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      have htr : absTrace (t + c * t⁻¹) = 0 := (Finset.mem_filter.mp ht).2
      have hA_ev : (A1poly c).eval t = 1 := by
        unfold A1poly
        rw [eval_add, eval_Upoly_eq_absTrace c ht_nz, htr, eval_one, ZMod.val_zero, Nat.cast_zero,
          zero_add]
      have hB_ev : (B1poly K).eval t = 0 := by
        unfold B1poly
        rw [eval_add, eval_pow, eval_X, eval_one, pow_card_sub_one_eq_one ht_nz]
        exact CharTwo.add_self_eq_zero 1
      unfold N1poly
      simp [hA_ev, hB_ev, ht_nz]
  -- Step 3: `N1poly c = G * N₀` with `IsCoprime N₀ D₀`
  obtain ⟨N₀, hN₀⟩ := hG_dvd
  have hcop0 : IsCoprime N₀ D₀ := by
    rw [hN₀] at hcop
    exact hcop.of_mul_left_right
  have hgcd_unit : IsUnit (gcd N₀ D₀) := by
    rcases hcop0 with ⟨r, s, hrs⟩
    refine isUnit_of_dvd_one ?_
    rw [← hrs]
    exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left N₀ D₀) r)
      (dvd_mul_of_dvd_right (gcd_dvd_right N₀ D₀) s)
  rw [hN₀, hD1_fac, gcd_mul_left_natDegree G N₀ D₀ hG_monic.ne_zero (Or.inr hD0_ne),
    natDegree_eq_zero_of_isUnit hgcd_unit, add_zero, hG_deg]

/-- Exact Kloosterman identity: `kloosterman u v = q - 1 - 2 * |S₁(u * v)|`. -/
lemma kloosterman_eq_card_sub_two_S1 {u v : K} (hu : u ≠ 0) :
    kloosterman u v = (Fintype.card K : ℤ) - 1 - 2 * ((S1set (u * v)).card : ℤ) := by
  set c := u * v
  have hkl_change : kloosterman u v = ∑ t ∈ nonzeroFinset K, psi (t + c * t⁻¹) := by
    unfold kloosterman
    refine Finset.sum_bij (fun x _ => u * x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [nonzeroFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact mul_ne_zero hu hx
    · intro x₁ _ x₂ _ h
      exact mul_left_cancel₀ hu h
    · intro y hy
      simp only [nonzeroFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨u⁻¹ * y, by simp [nonzeroFinset, mul_ne_zero (inv_ne_zero hu) hy],
        mul_inv_cancel_left₀ hu y⟩
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_filter.mp hx).2
      congr 1
      dsimp [c]
      field_simp [hu, hx0]
  rw [hkl_change, ← S0_union_S1 c, Finset.sum_union (disjoint_S0_S1 c)]
  have hsum0 : ∑ t ∈ S0set c, psi (t + c * t⁻¹) = ((S0set c).card : ℤ) := by
    have hconst : ∑ t ∈ S0set c, psi (t + c * t⁻¹) = ∑ _t ∈ S0set c, (1 : ℤ) :=
      Finset.sum_congr rfl fun t ht => (psi_eq_one_iff _).mpr (Finset.mem_filter.mp ht).2
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum1 : ∑ t ∈ S1set c, psi (t + c * t⁻¹) = -((S1set c).card : ℤ) := by
    have hconst : ∑ t ∈ S1set c, psi (t + c * t⁻¹) = ∑ _t ∈ S1set c, (-1 : ℤ) :=
      Finset.sum_congr rfl fun t ht => (psi_eq_neg_one_iff _).mpr (Finset.mem_filter.mp ht).2
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard_sum : (S0set c).card + (S1set c).card = Fintype.card K - 1 := by
    rw [← Finset.card_union_of_disjoint (disjoint_S0_S1 c), S0_union_S1 c,
      nonzeroFinset_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have h2 := two_le_card K
  rw [hsum0, hsum1]
  omega

/-- Exact identity `(ptHeight c (P₀ - P_q) : ℤ) = q + 1 + kloosterman u v`. -/
lemma ptHeight_generic_sub_frob_eq {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    (ptHeight (u * v) (genericPt (mul_ne_zero hu hv) - frobPt (mul_ne_zero hu hv)) : ℤ) =
      (Fintype.card K : ℤ) + 1 + kloosterman u v := by
  set c := u * v
  have hc : c ≠ 0 := mul_ne_zero hu hv
  have hneg : genericPt hc - frobPt hc = -(frobPt hc - genericPt hc) := by abel
  rw [hneg, ptHeight_neg, ptHeight_frob_sub_generic hc]
  unfold pairHeight
  rw [N1poly_natDegree c, D1poly_natDegree, gcd_N1_D1_natDegree hc]
  have h2 := two_le_card K
  have hmax : max (2 * Fintype.card K) (2 * Fintype.card K - 1) = 2 * Fintype.card K := by omega
  have hS1_le : (S1set c).card ≤ Fintype.card K := by
    exact (Finset.card_le_univ _).trans (by simp)
  rw [hmax, Nat.cast_sub (by omega : 2 * (S1set c).card ≤ 2 * Fintype.card K)]
  have hkl := kloosterman_eq_card_sub_two_S1 hu (v := v)
  push_cast
  linarith

/-! ## Section 5: Main Theorem — Unconditional Characteristic-2 Weil–Kloosterman Bound -/

/-- Non-degenerate characteristic-2 Weil–Kloosterman bound `|Kl(u, v)| ≤ 2 √|K|` for `u ≠ 0, v ≠ 0`. -/
theorem weilKloosterman_nonzero {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    |(kloosterman u v : ℝ)| ≤ 2 * Real.sqrt (Fintype.card K) := by
  set c := u * v
  have hc : c ≠ 0 := mul_ne_zero hu hv
  set g : ℤ × ℤ → ℤ := fun mn => (ptHeight c (mn.1 • genericPt hc + mn.2 • frobPt hc) : ℤ)
  have hg0 : g (0, 0) = 0 := by
    dsimp [g]; simp [ptHeight_zero]
  have hg10 : g (1, 0) = 1 := by
    dsimp [g]; simp [ptHeight_genericPt hc]
  have hg01 : g (0, 1) = (Fintype.card K : ℤ) := by
    dsimp [g]; simp [ptHeight_frobPt hc]
  have hg1neg1 : g (1, -1) = (Fintype.card K : ℤ) + 1 + kloosterman u v := by
    dsimp [g]
    have hpt : (1 : ℤ) • genericPt hc + (-1 : ℤ) • frobPt hc = genericPt hc - frobPt hc := by
      simp [sub_eq_add_neg]
    rw [hpt]
    exact ptHeight_generic_sub_frob_eq hu hv
  have hpar : ∀ a₁ b₁ a₂ b₂ : ℤ,
      g (a₁ + a₂, b₁ + b₂) + g (a₁ - a₂, b₁ - b₂) = 2 * g (a₁, b₁) + 2 * g (a₂, b₂) := by
    intro a₁ b₁ a₂ b₂
    dsimp [g]
    have hP := isRationalX_combo hc a₁ b₁
    have hQ := isRationalX_combo hc a₂ b₂
    have hadd_eq : (a₁ • genericPt hc + b₁ • frobPt hc) + (a₂ • genericPt hc + b₂ • frobPt hc) =
        (a₁ + a₂) • genericPt hc + (b₁ + b₂) • frobPt hc := by
      rw [add_zsmul, add_zsmul]; abel
    have hsub_eq : (a₁ • genericPt hc + b₁ • frobPt hc) - (a₂ • genericPt hc + b₂ • frobPt hc) =
        (a₁ - a₂) • genericPt hc + (b₁ - b₂) • frobPt hc := by
      rw [sub_zsmul, sub_zsmul]; abel
    have hadd_rat : IsRationalX c ((a₁ • genericPt hc + b₁ • frobPt hc) + (a₂ • genericPt hc + b₂ • frobPt hc)) :=
      hadd_eq ▸ isRationalX_combo hc (a₁ + a₂) (b₁ + b₂)
    have hsub_rat : IsRationalX c ((a₁ • genericPt hc + b₁ • frobPt hc) - (a₂ • genericPt hc + b₂ • frobPt hc)) :=
      hsub_eq ▸ isRationalX_combo hc (a₁ - a₂) (b₁ - b₂)
    have hnat := ptHeight_parallelogram hc hP hQ hadd_rat hsub_rat
    rw [hadd_eq, hsub_eq] at hnat
    exact_mod_cast hnat
  have hquad_nonneg : ∀ m n : ℤ,
      0 ≤ m ^ 2 + (-kloosterman u v) * m * n + (Fintype.card K : ℤ) * n ^ 2 := by
    intro m n
    have hq := quadratic_of_parallelogram g hg0 hpar m n
    rw [hg10, hg01, hg1neg1] at hq
    have hnn : 0 ≤ g (m, n) := Nat.cast_nonneg _
    linarith
  have hsq_int : (kloosterman u v) ^ 2 ≤ 4 * (Fintype.card K : ℤ) := by
    have h := sq_le_four_mul_of_quad_nonneg (-kloosterman u v) (Fintype.card K : ℤ) hquad_nonneg
    simpa [neg_sq] using h
  have hsq_real : ((kloosterman u v : ℝ)) ^ 2 ≤ (2 * Real.sqrt (Fintype.card K)) ^ 2 := by
    have hq_nn : (0 : ℝ) ≤ (Fintype.card K : ℝ) := Nat.cast_nonneg _
    rw [mul_pow, Real.sq_sqrt hq_nn]
    norm_num
    exact_mod_cast hsq_int
  have hrhs_nn : 0 ≤ 2 * Real.sqrt (Fintype.card K) := by positivity
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq_real

end FrobeniusHeight

end WeilKloostermanProof

/-- Unconditional Weil / Carlitz–Uchiyama bound for every finite field `K` of characteristic two. -/
theorem weilKloostermanHyp_holds (K : Type) [Field K] [Fintype K] [CharP K 2] :
    WeilKloostermanHyp K :=
  WeilKloostermanHyp.of_nonzero fun _ _ hu hv =>
    WeilKloostermanProof.weilKloosterman_nonzero hu hv

/-- Unconditional proof of `BHQ4.WeilKloostermanAll` . -/
theorem weilKloostermanAll_holds : WeilKloostermanAll :=
  fun L _ _ _ => weilKloostermanHyp_holds L

end BHQ4
