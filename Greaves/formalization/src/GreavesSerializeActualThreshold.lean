import GreavesActualBulkLabels
import GreavesCanonicalLabelHeight
import GreavesSerializeReplacements

/-! Packages actual bulk and actual labels, including all geometric
support certificates, in the proven serializer's exact format. -/
noncomputable section
namespace GreavesFinite
open Finset Filter GreavesBulk GreavesLabels GreavesReserves
open scoped BigOperators
set_option maxHeartbeats 1200000

def CertifiedPacketInput (X : ℕ) (t ε c Cp δ : ℝ) (Cπ L K Abulk : ℕ)
    (C : Finset ℕ) (π : ℕ → ℝ) : Prop :=
  ActualPacketInput X t ε c Cp Cπ L K C π ∧
    ∀ n ∈ C, n ≤ X^Abulk ∧ GreavesBridge.rowHeight X n + 1+2*δ ≤ (GreavesBridge.omega n : ℝ)

def ActualThresholdReplacementInput (beta tau U X Y A C : ℕ) (δ t : ℝ) (tag : Bool) : Prop :=
  ∃ (G : Finset ℕ)
    (Row : ↥((r05Classes beta U tag).toFinset) → Type)
    (fRow : ∀ g, Fintype (Row g))
    (u : ↥((r05Classes beta U tag).toFinset) → ↥G → ℕ)
    (value : (Σ g, Row g) → ℕ) (Kbulk Klabel : ℕ),
    letI := fRow
    (∀ n ∈ G, IntervalRoughPacket (r05Cut beta tau tag) X n ∧
      0 < n ∧ n ≤ X^A ∧ GreavesBridge.rowHeight X n + 1 + 2*δ ≤ (GreavesBridge.omega n : ℝ)) ∧
    (∀ i, IntervalRoughPacket (r05Cut beta tau tag) X (value i) ∧
      0 < value i ∧ value i ≤ X^A ∧ GreavesBridge.rowHeight X (value i) + 1 + 2*δ ≤
        (GreavesBridge.omega (value i) : ℝ)) ∧
    (∀ g d, d ≤ X → Rough (actualRoughPrimes X t) d →
      countIn u g d + divisorCountOn (classRows Sigma.fst g) value d = actualClassM beta tau U X Y tag g.val d) ∧
    (∀ d, X < d → (∑ g, countIn u g d) ≤ Kbulk) ∧
    (∀ d, X < d → divisorCountOn univ value d ≤ Klabel) ∧ Kbulk+Klabel ≤ C

theorem R37_eventual_threshold_replacement_from_packet
    (t c Cp Cw δ : ℝ) (Cπ L Abulk : ℕ) (ht : 0 < t) (htmax : t ≤ 2/3)
    (hc : 0 < c) (hCw : 0 ≤ Cw) (hδ : δ ≤ 2/3) :
    let K : ℕ := ⌈10/t⌉₊
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ a : ℝ, a < ε →
      ∀ᶠ X : ℕ in atTop, ∀ (beta tau U Y : ℕ) (tag : Bool) (C : Finset ℕ) (π : ℕ → ℝ),
        let classes := (r05Classes beta U tag).toFinset
        let M : ↥classes → ℕ → ℕ := fun g => actualClassM beta tau U X Y tag g.val
        let T : ↥classes → ℝ := fun g => classScale X g.val
          (GreavesMertens.smallPrimeProduct ((X : ℝ)^t))
        r05Cut beta tau tag = ⌊(X : ℝ)^t⌋₊ →
        CertifiedPacketInput X t ε c Cp δ Cπ L K Abulk C π →
        (∀ g : ↥classes, 0 < g.val ∧ (g.val : ℝ) ≤ (X : ℝ)^a) →
        (∑ g, T g) ≤ 2*(X : ℝ) →
        (∀ g d, d ∈ actualRoughShort X t ε →
          |(M g d : ℝ)-T g/(d : ℝ)| ≤ 4*(ε*T g)/(d : ℝ)) →
        (∀ g d, d ∈ actualRoughShort X t ε →
          ((GreavesRounding.multiples (actualRoughTop X t ε) (M g) d : ℕ) : ℝ) ≤ Cw*(ε*T g)/(d : ℝ)) →
        ActualThresholdReplacementInput beta tau U X Y (max Abulk (K+2)) (2*Cπ+L+1) δ t tag := by
  classical
  let K : ℕ := ⌈10/t⌉₊
  have hK : 1 ≤ K := by
    have hh : 0 < (10 : ℝ)/t := by positivity
    exact Nat.ceil_pos.mpr hh
  dsimp only
  obtain ⟨ε₁,hε₁,hBulk⟩ := R37_bulk_labels_from_actual_packet_law t c Cp Cw Cπ L K ht htmax hc hK hCw
  refine ⟨min ε₁ (t/6),lt_min hε₁ (by positivity),?_⟩
  intro ε hε hεb a ha
  have hεt : ε < t/3 := (hεb.trans (min_le_right _ _)).trans_lt (by linarith)
  filter_upwards [eventually_gt_atTop (1:ℕ),hBulk ε hε (hεb.trans (min_le_left _ _)) a ha,
    eventual_actual_rough_geometry t ε ht htmax hε hεt] with X hX hFlow hGeo
  intro beta tau U Y tag C π hCut hπ hClass hTsum hM hWall
  let classes := (r05Classes beta U tag).toFinset
  let M : ↥classes → ℕ → ℕ := fun g => actualClassM beta tau U X Y tag g.val
  let P := actualRoughPrimes X t
  let F := wideFreeBand X t
  let Dst := actualDst X ε
  let S := lowerRough P F Dst
  let H := actualRoughTop X t ε
  obtain ⟨u,ξ,A,hA,hCounts,hLongBulk,hLongLab,hLong⟩ := hFlow beta tau U Y tag classes C π hπ.1 hClass hTsum hM hWall
  let G := keep C H
  let Row := ActualReserveRows P F Dst X ξ M
  let value : (Σ g, Row g) → ℕ := fun i => rowProduct (primeAlphabet P) (A i)
  refine ⟨G,Row,(fun g => inferInstance),u,value,2*Cπ+L,1,?_,?_,hCounts,hLongBulk,hLongLab,le_rfl⟩
  · intro n hn
    have hnC : n ∈ C := (mem_filter.mp hn).1
    have hn0 := hπ.1.support_pos n hnC
    obtain ⟨hSize,hHeight⟩ := hπ.2 n hnC
    exact ⟨hCut.symm ▸ (actualRough_packet_iff hn0).mp (hπ.1.support_rough n hnC),hn0,
      hSize.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)),hHeight⟩
  · intro i
    obtain ⟨_,hDst,hGap,hFgeo⟩ := hGeo
    have hFB (p : ℕ) (hp : p ∈ F) : ActualFreeBand X t p := mem_wideFreeBand.mp hp
    have hFD (p : ℕ) (hp : p ∈ F) : p.Prime ∧ p ≤ Dst :=
      ⟨(hFB p hp).1,(hFgeo p (hFB p hp)).2.1⟩
    have hSep (p : ℕ) (hp : p ∈ F) (q : ℕ) (hq : q ∈ P) (hne : p ≠ q) : X < p*q :=
      (hFgeo p (hFB p hp)).2.2 q hq hne
    have hs := canonical_base_shape P F Dst X hFD hSep hGap hDst ξ M i
    have hh : rowProduct (primeAlphabet P) (A i \ alphabetLift P F) ≤ X := by
      rw [(hA i).1]
      exact (canonicalBase_product P ⟨hs.1,hs.2.1.trans Finset.sdiff_subset⟩).le.trans hs.2.2.2
    have hCnt : (A i ∩ alphabetLift P F).card = K ∨
        (A i ∩ alphabetLift P F).card = K+1 := (hA i).2
    have hKmin : K ≤ (A i ∩ alphabetLift P F).card := by omega
    have hKmax : (A i ∩ alphabetLift P F).card ≤ K+1 := by omega
    obtain ⟨hPacket,hn,hSize,hHeight⟩ := new_row_height_from_free_band X t δ K hX ht hδ
      (originalK_height_margin t ht) F hFB (A i) hh hKmin hKmax
    exact ⟨hCut.symm ▸ hPacket,hn,hSize.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)),hHeight⟩

end GreavesFinite
#print axioms GreavesFinite.R37_eventual_threshold_replacement_from_packet
