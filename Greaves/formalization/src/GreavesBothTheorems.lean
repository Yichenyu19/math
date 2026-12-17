import GreavesR36Exact
import GreavesGeneralBridge

/-! The two independent integer conclusions, the larger-cutoff quantifier
for the finite law, and an all-real-parameter strengthening of the
special Greaves counterfamily. -/

open Filter Finset GreavesPacketLaw GreavesBridge
open scoped BigOperators
namespace GreavesMertens

theorem packet_law_uniform_in_larger_cutoff :
    ∃ h B δ α : ℝ, 0 < h ∧ 0 < δ ∧ δ < 1/20 ∧ 0 < α ∧ α < 1 ∧
      ∀ᶠ D : ℕ in atTop, ∀ B' : ℝ, B ≤ B' → ∀ S E : Finset ℕ,
        S ⊆ Nat.primesLE ⌊(D : ℝ)^h⌋₊ → E ⊆ Nat.primesLE D →
        (∏ p ∈ E,(p : ℝ)) ≤ (D : ℝ)^(4:ℝ) →
        ∀ θ : ℕ → ℝ,
          (∀ p ∈ Nat.primesLE D \ (S ∪ E), 1/((p : ℝ)+1) ≤ θ p ∧ θ p ≤ 1/(p : ℝ)) →
          ∃ q, PacketLaw (logSize (D : ℝ) : ↥(Nat.primesLE D \ (S ∪ E)) → ℝ)
            (fun p : ↥(Nat.primesLE D \ (S ∪ E)) => θ p.val) B' δ α q := by
  obtain ⟨τ,B,δ,α,hτ,hδ,hδ1,hα,hα1,h⟩ := r36_general_margin
  refine ⟨τ,B,δ,α,hτ,hδ,hδ1,hα,hα1,?_⟩
  filter_upwards [h] with D hD B' hB S E hS hE hProd θ hProb
  let Q := Nat.primesLE D \ (S ∪ E)
  have hP (p : ↥Q) : p.val.Prime := Nat.prime_of_mem_primesLE (mem_sdiff.mp p.property).1
  have hθ0 (p : ↥Q) : 0 ≤ θ p.val := (by positivity : 0 ≤ 1/((p.val : ℝ)+1)).trans (hProb p.val p.property).1
  have hθ1 (p : ↥Q) : θ p.val ≤ 1 := (hProb p.val p.property).2.trans (reciprocalNat_lt_one (hP p)).le
  exact packetLaw_of_signed_margin (logSize (D : ℝ)) (fun p : ↥Q => θ p.val) B' δ α hθ0 hθ1 hα.le hα1
    ((hD S E hS hE hProd θ hProb).mono_size hB)

/-- The fixed positive gap can be retained at every sufficiently large
real X, not merely along the cofinal set of natural numbers. -/
theorem all_real_counterfamily :
    ∃ (R : ℕ) (g η C : ℝ), 2 ≤ R ∧ 0 < g ∧ 0 < η ∧ g < (R:ℝ)-η ∧ 0 ≤ C ∧
      ∀ᶠ X : ℝ in atTop, ∃ A : Finset ℕ, A.card = ⌊X⌋₊ ∧
        (∀ d : ℕ, 0 < d →
          |((A.filter (fun a => d ∣ a)).card : ℝ) - X / (d : ℝ)| ≤ C) ∧
        ∀ a ∈ A, 0 < a ∧ (a : ℝ) < (X / (Real.log X)^2)^g ∧ R < a.primeFactors.card := by
  obtain ⟨δ,C,R₀,hδ,hC,hFam⟩ := r37_all_moduli.basic
  obtain ⟨M,hM⟩ := exists_nat_gt δ
  let R : ℕ := max 2 (max R₀ M)
  have hR₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR₂ : 2 ≤ R := le_max_left _ _
  have hδR : δ < (R:ℝ) :=
    hM.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
  have hg : 0 < (R:ℝ)-δ/2 := by linarith
  refine ⟨R,(R:ℝ)-δ/2,δ/4,C+1,hR₂,hg,by positivity,by linarith,by positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hFam R hR₀)
  filter_upwards [eventually_size_bridge hδ hg,eventually_ge_atTop (N:ℝ)] with X hX hlarge
  obtain ⟨A,hcard,hdis,hrows⟩ := hN ⌊X⌋₊ (Nat.le_floor hlarge)
  have hx0 : 0 ≤ X := (Nat.cast_nonneg N).trans hlarge
  have hx := Nat.floor_le hx0
  refine ⟨A,hcard,?_,?_⟩
  · intro d hd
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0:ℝ) < d := zero_lt_one.trans_le hd'
    have h1 := hdis d hd
    have h2 : |(⌊X⌋₊:ℝ)/(d:ℝ)-X/(d:ℝ)| ≤ 1 := by
      rw [← sub_div,abs_div,abs_of_pos hd0,abs_of_nonpos (sub_nonpos.mpr hx)]
      exact (div_le_one hd0).mpr (by linarith [Nat.lt_floor_add_one X])
    exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)
  · intro a ha
    obtain ⟨ha0,_,ha1,ha2⟩ := hrows a ha
    have hh := Real.rpow_le_rpow (Nat.cast_nonneg ⌊X⌋₊) hx (sub_nonneg.mpr hδR.le)
    exact ⟨ha0,(ha1.trans hh).trans_lt hX,ha2⟩

#check packet_law_uniform_in_larger_cutoff
#check r36_exact_floor_counterfamily
#check r37_all_moduli
#check fixed_counterfamily
#check all_real_counterfamily
#check GreavesGeneral.fixed_general_counterfamily
#print axioms packet_law_uniform_in_larger_cutoff
#print axioms r36_exact_floor_counterfamily
#print axioms r37_all_moduli
#print axioms fixed_counterfamily
#print axioms all_real_counterfamily
#print axioms GreavesGeneral.fixed_general_counterfamily

end GreavesMertens
