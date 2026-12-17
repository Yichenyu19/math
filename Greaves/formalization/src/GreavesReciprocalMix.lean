import GreavesWithhold

/-! The two normalized reciprocal free-packet laws of R37, retaining their
actual weights rather than assuming an abstract bias function. -/

noncomputable section
namespace GreavesBulk

open Finset
open scoped BigOperators
open GreavesReserves

def reciprocalPacket (s : Finset ℕ) : ℝ := (1 : ℝ)/((∏ p ∈ s, p : ℕ) : ℝ)

def normalizer (F : Finset (Finset ℕ)) : ℝ := ∑ s ∈ F, reciprocalPacket s

def reciprocalMix (F₀ F₁ : Finset (Finset ℕ)) (s : Finset ℕ) : ℝ :=
  if s ∈ F₀ then reciprocalPacket s/(2*normalizer F₀)
  else if s ∈ F₁ then reciprocalPacket s/(2*normalizer F₁) else 0

private theorem packet_pos {s : Finset ℕ} (hs : ∀ p ∈ s, 0 < p) : 0 < reciprocalPacket s := by
  unfold reciprocalPacket
  apply one_div_pos.mpr
  exact_mod_cast (Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun p hp => (hs p hp).ne')))

private theorem sum_incidence_weights (F : Finset (Finset ℕ)) (free : Finset ℕ)
    (w : Finset ℕ → ℝ) (hF : ∀ s ∈ F, s ⊆ free) :
    (∑ p ∈ free, incidenceMass F w p) = ∑ s ∈ F, (s.card : ℝ)*w s := by
  classical
  unfold incidenceMass
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [← sum_filter]
  have he : free.filter (fun p => p ∈ s) = s := by
    ext p
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨hF s hs h,h⟩⟩
  rw [he]
  simp

private theorem mix_normalizes_aux (F : Finset (Finset ℕ)) (hZ : 0 < normalizer F) :
    (∑ s ∈ F, reciprocalPacket s/(2*normalizer F)) = 1/2 := by
  rw [← sum_div]
  change normalizer F / (2*normalizer F) = 1/2
  field_simp [hZ.ne']

/-- The exact R37 normalization. K and K+1 families are disjoint by
cardinality, not by an external representation assumption. -/
theorem reciprocal_mix_normalization (free : Finset ℕ) (F₀ F₁ : Finset (Finset ℕ))
    (K : ℕ) (h₀ : ∀ s ∈ F₀, s.card = K) (h₁ : ∀ s ∈ F₁, s.card = K+1)
    (hf₀ : ∀ s ∈ F₀, s ⊆ free) (hf₁ : ∀ s ∈ F₁, s ⊆ free)
    (hZ₀ : 0 < normalizer F₀) (hZ₁ : 0 < normalizer F₁) :
    (∑ s ∈ F₀ ∪ F₁, reciprocalMix F₀ F₁ s) = 1 ∧
      (∑ p ∈ free, incidenceMass (F₀ ∪ F₁) (reciprocalMix F₀ F₁) p) = (K : ℝ)+1/2 := by
  classical
  have hDis : Disjoint F₀ F₁ := disjoint_left.mpr fun s hs hs' => by
    have := h₀ s hs
    have := h₁ s hs'
    omega
  have ha₀ (s : Finset ℕ) (hs : s ∈ F₀) :
      reciprocalMix F₀ F₁ s = reciprocalPacket s/(2*normalizer F₀) := by
    simp [reciprocalMix, hs]
  have ha₁ (s : Finset ℕ) (hs : s ∈ F₁) :
      reciprocalMix F₀ F₁ s = reciprocalPacket s/(2*normalizer F₁) := by
    simp [reciprocalMix, hs, show s ∉ F₀ from fun h => disjoint_left.mp hDis h hs]
  have hSum₀ : (∑ s ∈ F₀, reciprocalMix F₀ F₁ s) = 1/2 :=
    (sum_congr rfl ha₀).trans (mix_normalizes_aux F₀ hZ₀)
  have hSum₁ : (∑ s ∈ F₁, reciprocalMix F₀ F₁ s) = 1/2 :=
    (sum_congr rfl ha₁).trans (mix_normalizes_aux F₁ hZ₁)
  constructor
  · rw [sum_union hDis, hSum₀, hSum₁]
    norm_num
  · rw [sum_incidence_weights (F₀ ∪ F₁) free _ (fun s hs => (mem_union.mp hs).elim (hf₀ s) (hf₁ s)),
      sum_union hDis]
    have hE₀ :
        (∑ s ∈ F₀, (s.card : ℝ)*reciprocalMix F₀ F₁ s) = (K : ℝ)*(1/2) := by
      rw [← hSum₀, mul_sum]
      exact sum_congr rfl (fun s hs => by simp [h₀ s hs])
    have hE₁ :
        (∑ s ∈ F₁, (s.card : ℝ)*reciprocalMix F₀ F₁ s) = ((K : ℝ)+1)*(1/2) := by
      rw [← hSum₁, mul_sum]
      exact sum_congr rfl (fun s hs => by simp [h₁ s hs])
    rw [hE₀, hE₁]
    ring

/-- The original pointwise π reserve c/(l v) suffices for the actual
withdrawal rho/(2*l*Z_j*v), uniformly over the two packet families. -/
theorem reciprocal_mix_supported_and_dominated (C S free : Finset ℕ)
    (F₀ F₁ : Finset (Finset ℕ)) (ρ c z : ℝ) (π : ℕ → ℝ)
    (_hρ : 0 ≤ ρ) (hc : 0 < c) (hz : 0 < z)
    (hρfold : ρ ≤ 2*c*z)
    (hZ₀ : z ≤ normalizer F₀) (hZ₁ : z ≤ normalizer F₁)
    (hS : ∀ l ∈ S, 0 < l) (hfree : ∀ p ∈ free, 0 < p)
    (hF : ∀ s ∈ F₀ ∪ F₁, s ⊆ free)
    (hπzero : ∀ n ∉ C, π n = 0)
    (hπlb : ∀ l ∈ S, ∀ s ∈ F₀ ∪ F₁,
      c/(packetColumn l s : ℝ) ≤ π (packetColumn l s)) :
    (∀ s ∈ F₀ ∪ F₁, 0 ≤ reciprocalMix F₀ F₁ s) ∧
    (∀ l ∈ S, ∀ s ∈ F₀ ∪ F₁, packetColumn l s ∈ C) ∧
    (∀ l ∈ S, ∀ s ∈ F₀ ∪ F₁,
      (ρ/(l : ℝ))*reciprocalMix F₀ F₁ s ≤ π (packetColumn l s)) := by
  classical
  have hvp (s : Finset ℕ) (hs : s ∈ F₀ ∪ F₁) : 0 < ∏ p ∈ s, p :=
    Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun p hp => (hfree p (hF s hs hp)).ne'))
  have hm (s : Finset ℕ) (hs : s ∈ F₀ ∪ F₁) :
      ∃ Z : ℝ, z ≤ Z ∧ reciprocalMix F₀ F₁ s = reciprocalPacket s/(2*Z) := by
    by_cases h : s ∈ F₀
    · exact ⟨normalizer F₀,hZ₀,by simp [reciprocalMix,h]⟩
    · have h' := (mem_union.mp hs).resolve_left h
      exact ⟨normalizer F₁,hZ₁,by simp [reciprocalMix,h,h']⟩
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨Z,hZ,h⟩ := hm s hs
    rw [h]
    have hZ' : 0 < Z := hz.trans_le hZ
    exact div_nonneg (packet_pos (fun p hp => hfree p (hF s hs hp))).le (by positivity)
  · intro l hl s hs
    by_contra hn
    have hp : 0 < packetColumn l s := Nat.mul_pos (hS l hl) (hvp s hs)
    have h := hπlb l hl s hs
    rw [hπzero _ hn] at h
    exact (not_le_of_gt (div_pos hc (by exact_mod_cast hp))) h
  · intro l hl s hs
    obtain ⟨Z,hZ,h⟩ := hm s hs
    have hZ' : 0 < Z := hz.trans_le hZ
    have hlR : 0 < (l : ℝ) := by exact_mod_cast hS l hl
    have hsR : 0 < ((∏ p ∈ s, p : ℕ) : ℝ) := by exact_mod_cast hvp s hs
    have hρZ : ρ/(2*Z) ≤ c := (div_le_iff₀ (by positivity)).mpr
      (hρfold.trans (by nlinarith [mul_le_mul_of_nonneg_left hZ hc.le]))
    calc
      _ = (ρ/(2*Z)) * (1/(packetColumn l s : ℝ)) := by
        rw [h]
        unfold reciprocalPacket packetColumn
        push_cast
        field_simp [hlR.ne', hsR.ne', hZ'.ne']
      _ ≤ c * (1/(packetColumn l s : ℝ)) := mul_le_mul_of_nonneg_right hρZ (by positivity)
      _ = c/(packetColumn l s : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ _ := hπlb l hl s hs

#print axioms reciprocal_mix_normalization
#print axioms reciprocal_mix_supported_and_dominated
end GreavesBulk

#print axioms GreavesBulk.packet_pos

#print axioms GreavesBulk.sum_incidence_weights

#print axioms GreavesBulk.mix_normalizes_aux
