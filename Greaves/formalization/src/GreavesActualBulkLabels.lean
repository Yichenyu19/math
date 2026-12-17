import GreavesActualLabelAssignment
import GreavesBottomReciprocal
import GreavesWideFreeBand
import GreavesBulkToReserves

/-! R37 after the packet law: fixed parameter order, actual bulk, exact
positive reserve rows, and an actual joint prime labeling. -/
noncomputable section
namespace GreavesFinite
open Finset Filter GreavesBulk GreavesReserves GreavesRounding GreavesLabels
open scoped BigOperators
set_option maxHeartbeats 1800000

/-- This is the finite packet-law input and nothing about the sought
new integer multiplicities or the original interval. -/
structure ActualPacketInput (X : ℕ) (t ε c Cp : ℝ) (Cπ L K : ℕ)
    (C : Finset ℕ) (π : ℕ → ℝ) where
  support_pos : ∀ n ∈ C, 0 < n
  support_rough : ∀ n ∈ C, Rough (actualRoughPrimes X t) n
  max_divisors : ∀ n ∈ C, n.divisors.card ≤ L
  weight_nonnegative : ∀ n ∈ C, 0 ≤ π n
  zero_outside : ∀ n ∉ C, π n = 0
  high_bound : ∀ d, 0 < d → moment C π d ≤ (Cπ : ℝ)/(d : ℝ)
  short_relative : ∀ d ∈ actualRoughShort X t ε, |moment C π d-1/(d : ℝ)| ≤ Cp*ε/(d : ℝ)
  point_lower :
    let F := wideFreeBand X t
    ∀ l ∈ lowerRough (actualRoughPrimes X t) F (actualDst X ε),
      ∀ s ∈ F.powersetCard K ∪ F.powersetCard (K+1), c/(packetColumn l s : ℝ) ≤ π (packetColumn l s)

theorem R37_bulk_labels_from_actual_packet_law
    (t c Cp Cw : ℝ) (Cπ L K : ℕ) (ht : 0 < t) (htmax : t ≤ 2/3)
    (hc : 0 < c) (hK : 1 ≤ K) (hCw : 0 ≤ Cw) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ a : ℝ, a < ε →
    ∀ᶠ X : ℕ in atTop, ∀ (beta tau U Y : ℕ) (tag : Bool) (classes C : Finset ℕ) (π : ℕ → ℝ),
      let P := actualRoughPrimes X t
      let F := wideFreeBand X t
      let Dst := actualDst X ε
      let S := lowerRough P F Dst
      let H := actualRoughTop X t ε
      let V := GreavesMertens.smallPrimeProduct ((X : ℝ)^t)
      let M : ↥classes → ℕ → ℕ := fun g => actualClassM beta tau U X Y tag g.val
      let T : ↥classes → ℝ := fun g => classScale X g.val V
      ActualPacketInput X t ε c Cp Cπ L K C π →
      (∀ g : ↥classes, 0 < g.val ∧ (g.val : ℝ) ≤ (X : ℝ)^a) →
      (∑ g, T g) ≤ 2*(X : ℝ) →
      (∀ g d, d ∈ actualRoughShort X t ε →
        |(M g d : ℝ)-T g/(d : ℝ)| ≤ 4*(ε*T g)/(d : ℝ)) →
      (∀ g d, d ∈ actualRoughShort X t ε →
        ((multiples H (M g) d : ℕ) : ℝ) ≤ Cw*(ε*T g)/(d : ℝ)) →
      ∃ u : ↥classes → ↥(keep C H) → ℕ, ∃ ξ : ↥classes → ℕ → ℕ,
        ∃ A : (Σ g : ↥classes, ActualReserveRows P F Dst X ξ M g) → Finset ↥P,
        (∀ i, A i \ alphabetLift P F = canonicalReserveBase P S H ξ M i ∧
          ((A i ∩ alphabetLift P F).card = K ∨ (A i ∩ alphabetLift P F).card = K+1)) ∧
        (∀ g d, d ≤ X → Rough P d →
          countIn u g d + divisorCountOn (classRows Sigma.fst g)
            (fun i => rowProduct (primeAlphabet P) (A i)) d = M g d) ∧
        (∀ d, X < d → (∑ g, countIn u g d) ≤ 2*Cπ+L) ∧
        (∀ d, X < d → divisorCountOn univ (fun i => rowProduct (primeAlphabet P) (A i)) d ≤ 1) ∧
        (∀ d, X < d →
          (∑ g, countIn u g d)+divisorCountOn univ
            (fun i => rowProduct (primeAlphabet P) (A i)) d ≤ 2*Cπ+L+1) := by
  classical
  have ht1 : t < 1 := by linarith
  obtain ⟨Ct,hCt,hBand⟩ := uniform_actual_lcm_charge t ht ht1
  obtain ⟨Cr,hCr,hRec⟩ := eventually_bottom_reciprocal t ht ht1
  obtain ⟨ρ,bmin,Cf,hρ,hbmin,hCf,hFreeMass⟩ := wide_free_constant_withdrawal t K c ht ht1 (by omega) hc
  let C₁ := bottomErrConst L Cπ 4 Cp Ct Cw
  let C₂ := freeErrConst L Cπ 4 Cp Ct
  have hC₁ : 0 ≤ C₁ := (show (0:ℝ) ≤ (L:ℝ) by positivity).trans (le_max_left _ _)
  have hC₂ : 0 ≤ C₂ := (show (0:ℝ) ≤ (L:ℝ) by positivity).trans (le_max_left _ _)
  obtain ⟨η,hη,hRoom⟩ := fixed_smallness_gives_all_room K ρ bmin Cr Cf C₁ C₂ Cw
    hρ hbmin hCr.le hCf.le hC₁ hC₂ hCw
  refine ⟨min η (t/6),lt_min hη (by positivity),?_⟩
  intro ε hε hε₀ a hae
  have ha : a < t/2 := by linarith [hε₀.trans (min_le_right η (t/6))]
  have hεη := hε₀.trans (min_le_left _ _)
  have hεt : ε < t/3 := (hε₀.trans (min_le_right _ _)).trans_lt (by linarith)
  have hSmall := tendsto_natCast_atTop_atTop.eventually (actualDst_over_T_uniform t a ε η ht hae hη)
  have hV : ∀ᶠ X : ℕ in atTop, 2 ≤ (X : ℝ)^t :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 2))
  filter_upwards [eventually_gt_atTop (1:ℕ),hBand ε hε,hRec,hFreeMass,hSmall,hV,
    eventual_actual_rough_geometry t ε ht htmax hε hεt,
    R37_assign_actual_reserves t a ε ρ K ht htmax ha hε hεt hρ]
      with X hX hB hR hRes hE hV0 hGeo hAssign
  dsimp only
  intro beta tau U Y tag classes C π hPacket hClass hTsum hM hWall
  let P := actualRoughPrimes X t
  let F := wideFreeBand X t
  let Dst := actualDst X ε
  let S := lowerRough P F Dst
  let H := actualRoughTop X t ε
  let V := GreavesMertens.smallPrimeProduct ((X : ℝ)^t)
  let M : ↥classes → ℕ → ℕ := fun g => actualClassM beta tau U X Y tag g.val
  let T : ↥classes → ℝ := fun g => classScale X g.val V
  let pack := F.powersetCard K ∪ F.powersetCard (K+1)
  let w := reciprocalMix (F.powersetCard K) (F.powersetCard (K+1))
  have hFB (p : ℕ) (hp : p ∈ F) : ActualFreeBand X t p := mem_wideFreeBand.mp hp
  obtain ⟨hDst1,hDstX,hGap,hFgeo⟩ := hGeo
  have hFD (p : ℕ) (hp : p ∈ F) : p.Prime ∧ p ∈ P ∧ p ≤ Dst :=
    ⟨(hFB p hp).1,(hFgeo p (hFB p hp)).1,(hFgeo p (hFB p hp)).2.1⟩
  have hSep (p : ℕ) (hp : p ∈ F) (q : ℕ) (hq : q ∈ P) (hne : p ≠ q) : X < p*q :=
    (hFgeo p (hFB p hp)).2.2 q hq hne
  obtain ⟨hNo,_,_⟩ := rough_partition_geometry P F Dst X
    (fun p hp => ⟨(hFD p hp).1,(hFD p hp).2.2⟩) hSep hGap
  obtain ⟨hClosed,hSOne,hSPos,_⟩ := lower_geometry P F Dst hDst1
  have hHX (r : ℕ) (hr : r ∈ H) : Dst < r ∧ r ≤ X ∧ r ∉ F := by
    have h := mem_topRough.mp hr
    exact ⟨h.1,h.2.1,fun hf => hNo r hf r hr (dvd_refl _)⟩
  obtain ⟨hRecF,hwSum,hwAvg,hwInc,hwDom⟩ := hRes
  obtain ⟨hwPos,hCReserve,hPoint⟩ := hwDom C S π (fun l hl => (hSPos l hl).1)
    hPacket.zero_outside hPacket.point_lower
  have hInc (p : ↥F) : bmin/(p.val : ℝ) ≤ incidenceMass pack w p.val := hwInc p.val p.property
  have hVH : 0 < V :=
    (div_pos (Real.exp_pos _) (mul_pos ht (Real.log_pos (by exact_mod_cast hX)))).trans_le
      (GreavesMertens.smallPrimeProduct_power (by exact_mod_cast hX) hV0).1
  have hT (g : ↥classes) : 0 < T g := by
    have hg : 0 < (g.val : ℝ) := by exact_mod_cast (hClass g).1
    have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    exact div_pos (mul_pos hx hVH) hg
  have hLow (d : ℕ) (hd : d ∈ S ∪ F) : d ∈ actualRoughShort X t ε := by
    rcases mem_union.mp hd with hs|hf
    · exact selected_lower_mem_actual hs
    · exact selected_free_mem_actual (hFD d hf).2.1 (hFD d hf).2.2
  have hBand' (d : ℕ) (hd : d ∈ S ∪ F) :
      (∑ r ∈ H, (1 : ℝ)/(Nat.lcm d r : ℝ)) ≤ Ct*ε/(d : ℝ) := by
    obtain ⟨_,hdD,hs,hS⟩ := mem_lowerRough.mp (hLow d hd)
    exact hB d hdD ⟨hs,by simpa using hS⟩
  obtain ⟨u,hTop0,hLongB,_,hFreeErr,hBuild⟩ := bulk_and_reserve_plans
    C H S P F pack Dst X L Cπ K ρ ε 4 Cp Ct Cw π w T M hρ.le hε.le
    (fun g => (hT g).le) hTsum hDstX hPacket.support_pos hPacket.max_divisors
    hPacket.weight_nonnegative hwPos hwSum
    (fun l hl => let h := mem_lowerRough.mp hl; ⟨h.2.2.1,h.2.1,h.2.2.2⟩)
    (fun s hs => (mem_union.mp hs).elim (fun h => (mem_powersetCard.mp h).1)
      (fun h => (mem_powersetCard.mp h).1)) hFD hSep hHX hCReserve hPoint
    hPacket.high_bound (fun d hd => hPacket.short_relative d (hLow d hd))
    hBand' (fun g d hd => hM g d (hLow d hd)) (fun g d hd => hWall g d (selected_lower_mem_actual hd))
  have hRoomG (g : ↥classes) :=
    hRoom (T g) (ε*T g) (Dst : ℝ) (reserveMass S (ρ*T g)) (Cw*(ε*T g)) (hT g)
      (mul_le_mul_of_nonneg_right hεη (hT g).le)
      (hE X (g.val) rfl (hClass g).1 (hClass g).2)
      ((show (1 : ℝ) ≤ Dst by exact_mod_cast hDst1).trans (hE X (g.val) rfl (hClass g).1 (hClass g).2))
      (reserve_mass_ge_base S (ρ*T g) hSOne (mul_nonneg hρ.le (hT g).le)) le_rfl
  have hPlans (g : ↥classes) := hBuild g Cr Cf bmin hClosed hSOne
    (fun l hl => hR F Dst l (hSPos l hl).1) hwInc hRecF hwAvg
    (by simpa [C₁,C₂,mul_assoc] using hRoomG g)
  choose ξ m k hξ hm hBottom hSlotS hSlotH hSlotEq using hPlans
  let val : ↥F ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  have hSumF : (∑ p : ↥F, (1 : ℝ)/(val p : ℝ)) ≤ Cf := by
    exact (Finset.sum_coe_sort F (fun p : ℕ => (1 : ℝ)/(p : ℝ))).trans_le hRecF
  have hMeanF : (∑ p : ↥F, incidenceMass pack w (val p)) = (K : ℝ)+1/2 := by
    exact (Finset.sum_coe_sort F (fun p : ℕ => incidenceMass pack w p)).trans hwAvg
  have hDemand (g : ↥classes) : ρ*T g/2 ≤ ((∑ p, m g p : ℕ) : ℝ) :=
    reserve_demand_total_lower S (M g) (countIn u g) val (m g)
      (fun p => incidenceMass pack w (val p)) Dst K (ρ*T g) C₂ (ε*T g) Cf bmin
      (((K : ℝ)+1)*C₁*(ε*T g+1)) hSOne (mul_nonneg hρ.le (hT g).le) hK
      (fun p => ⟨(hFD p.val p.property).1.pos,(hFD p.val p.property).2.2⟩)
      hC₂ (mul_nonneg hε.le (hT g).le)
      (mul_nonneg (mul_nonneg (by positivity) hC₁)
        (add_nonneg (mul_nonneg hε.le (hT g).le) (by norm_num))) hInc hSumF hMeanF
      (fun p => (hm g p).2) (fun p => hFreeErr g p.val p.property)
      (hRoomG g).2.1 (hRoomG g).2.2.2
  have hK' (g : ↥classes) (i : ActualReserveRows P F Dst X ξ M g) :
      k g i = K ∨ k g i = K+1 := by
    cases i with
    | inl a => exact hSlotS g a
    | inr a => exact Or.inl (hSlotH g a)
  obtain ⟨A,hA,hCounts,hLong⟩ := hAssign beta tau U Y tag classes F hFB ξ (countIn u) m k
    (fun g => ⟨(hClass g).1,(hClass g).2,hDemand g⟩)
    (fun g i => by rcases hK' g i with h|h <;> omega)
    hSlotEq (fun g d hd => hTop0 d hd g) hBottom (fun g p => (hm g p).2)
  refine ⟨u,ξ,A,?_,hCounts,hLongB,hLong,?_⟩
  · intro i
    refine ⟨(hA i).1,?_⟩
    change (A i ∩ alphabetLift P F).card = K ∨ (A i ∩ alphabetLift P F).card = K+1
    rw [(hA i).2]
    exact hK' i.1 i.2
  · intro d hd
    exact Nat.add_le_add (hLongB d hd) (hLong d hd)

end GreavesFinite
#print axioms GreavesFinite.R37_bulk_labels_from_actual_packet_law
