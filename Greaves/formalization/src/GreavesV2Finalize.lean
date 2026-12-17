import GreavesV2Law
import GreavesGuardRepairList
import Mathlib.Data.List.OfFn

open Filter GreavesFinite
open scoped BigOperators

namespace GreavesV2

structure RepairWindows (D N : ℕ) (c : ℝ) : Prop where
  witness : ∃ R : ℕ,
    (∀ m, 0 < m → m ≤ D * (⌈2*(guardScale D)⌉₊)^2 → m.primeFactors.card ≤ R) ∧
    ((R:ℝ)*Real.sqrt (2*(guardScale D))/(N:ℝ) +
      (R:ℝ)^2*(2*(guardScale D))/(N:ℝ)^2 ≤ 1/4) ∧
    ((R:ℝ)+(R:ℝ)^2 ≤ GreavesGuard.amplitude (2*Real.log (D:ℝ)) (roundingX D) D / 4) ∧
    (8*(R:ℝ)^2*(2*Real.log (D:ℝ))*Real.sqrt ((roundingX D:ℝ)*(D:ℝ)) ≤
      c*(roundingX D:ℝ)/(8*(guardScale D)^2*(Real.log (D:ℝ))^2))

theorem GuardSchedule.balanced {D N : ℕ} {Y : ℝ} (G : GuardSchedule D N Y) :
    GreavesGuard.Balanced D Y N G.assign :=
  ⟨G.valid, G.vertex, fun d h₁ h₂ M a b _ _ _ => G.product d h₁ h₂ M (a*b)⟩

theorem goodGuard_of_allowed {D l : ℕ} {Y : ℝ} (p : ℕ × ℕ)
    (h₁ : 0 < l) (h₂ : l ≤ D) (h : GreavesGuard.Allowed Y l p) :
    GreavesSampling.GoodGuard D Y l p.1 p.2 := by
  obtain ⟨hu,hv,hn,hu₁,hu₂,hv₁,hv₂,hcp⟩ := h
  exact ⟨h₁,h₂,hu,hv,hn,hu₁,hu₂,hv₁,hv₂,
    hcp.of_dvd_right (Nat.dvd_mul_right _ _),hcp.of_dvd_right (Nat.dvd_mul_left _ _)⟩

theorem distinctPrimeCount_eq_primeFactors_card {n : ℕ} (hn : 0 < n) :
    distinctPrimeCount n = n.primeFactors.card := by
  classical
  have h := distinctPrimeCount_eq_of_list hn n.primeFactors.nodup_toList
    (ps := n.primeFactors.toList) (fun p => by
      rw [Finset.mem_toList, Nat.mem_primeFactors_of_ne_zero hn.ne', Nat.prime_def]
      rfl)
  simpa only [Finset.length_toList] using h.symm

theorem countP_eq_divisorCount (xs : List ℕ) (d : ℕ) :
    xs.countP (fun n => decide (d ∣ n)) = divisorCount xs id d := by
  change xs.countP (fun n => decide (d ∣ n)) = tally (fun n => decide (d ∣ n)) xs
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.countP_cons,tally,ih]
    split <;> omega

theorem filter_toFinset_card_eq (xs : List ℕ) (hx : xs.Nodup) (d : ℕ) :
    (xs.toFinset.filter (fun n => d ∣ n)).card = divisorCount xs id d := by
  rw [← countP_eq_divisorCount, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup (hx.filter (fun n => decide (d ∣ n)))]
  rw [List.toFinset_filter]
  congr 1
  ext n
  simp

theorem list_to_padding_indices (xs : List ℕ) :
    (List.finRange xs.length).Nodup ∧
    (List.finRange xs.length).length = xs.length ∧
    ∀ d, divisorCount (List.finRange xs.length) xs.get d = divisorCount xs id d := by
  refine ⟨List.nodup_finRange _, by simp, fun d => ?_⟩
  have h := divisorCount_map (List.finRange xs.length) xs.get d
  rw [← List.ofFn_eq_map, List.ofFn_get] at h
  exact h.symm

/-- Glue the verified three stages. The separate numerical theorem is
    responsible for supplying RepairWindows from the concrete D and N. -/
theorem eventually_r36_of_law_and_repairWindows
    (hLaw : EventuallyFiniteR36Law)
    (hNumeric : ∀ c : ℝ, 0 < c →
      ∀ᶠ D : ℕ in atTop, ∀ N : ℕ, 0 < N →
        guardScale D / (100 * Real.log (guardScale D)) ≤ (N:ℝ) → RepairWindows D N c) :
    ∃ saving : ℝ, 0 < saving ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      ∀ᶠ D : ℕ in atTop, ∃ A : Finset ℕ, A.card = roundingX D ∧
        (∀ d : ℕ, 0 < d → d ≤ D → (A.filter (fun n => d ∣ n)).card = roundingX D / d) ∧
        ∀ n ∈ A, 0 < n ∧ R < n.primeFactors.card ∧
          (n : ℝ) < (D : ℝ)^((R : ℝ) - saving) := by
  classical
  obtain ⟨B,δ,c,hδ,hδsmall,hc,hLaw⟩ := hLaw
  let R₀ : ℕ := max 2 ⌈B+4⌉₊
  refine ⟨δ/8, by positivity, R₀, ?_⟩
  intro R hR
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
  have hRB : B+4 ≤ (R:ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right 2 ⌈B+4⌉₊).trans hR)
  have hδ1 : δ ≤ 1 := by linarith
  have hAll : ∀ᶠ D : ℕ in atTop, 1 < Real.log (D : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  -- Padding is universe-polymorphic; use one universal natural index type for all D.
  filter_upwards [hLaw, hNumeric c hc, eventually_guardSchedule,
    GreavesSampling.R36_presample_finite_law c hc,
    eventually_padding_exact_floor ℕ R hR2 δ hδ hδ1 B hRB, hAll] with D hP hNum hGuard hSample hPad hLog
  obtain ⟨Ω, hΩ, q, a, hLaw'⟩ := hP
  have hL : 0 < Real.log (D : ℝ) := by linarith
  have hD : 0 < D := by
    by_contra! hn
    have : D = 0 := by omega
    simp [this] at hLog
    linarith
  have hX : 0 < roundingX D := by
    have hj : 0 < (D:ℝ) * Real.log (D:ℝ)^50 := by positivity
    have hn : (D:ℝ) * Real.log (D:ℝ)^50 ≤ roundingX D := Nat.le_ceil _
    exact_mod_cast hj.trans_le hn
  have hY : 0 < guardScale D := by unfold guardScale; positivity
  obtain ⟨hN,hLB,⟨G⟩⟩ := hGuard
  let N := guardBankSize (guardScale D)
  obtain ⟨J,hJ,hScale,hAdd,hReserve⟩ := (hNum N hN hLB).witness
  obtain ⟨xs,hXs,hSupp,hErr,hHave⟩ :=
    hSample q a hLaw'.nonneg hLaw'.mass hLaw'.short hLaw'.guard
  have hPos : ∀ n ∈ xs, 0 < n := by
    intro n hn
    obtain ⟨w,hw,rfl⟩ := hSupp n hn
    exact (hLaw'.support w hw).1
  obtain ⟨ys,hYs,hSup',hFloor⟩ := GreavesGuard.repair_sample_exact G.balanced hD hX hY hL hc xs
    hPos hJ hErr (fun l p hl hlD hp => by
      simpa only [Nat.mul_assoc, roundingX, guardScale, GreavesSampling.R36SampleSize,
        GreavesSampling.R36GuardScale] using hHave l p.1 p.2 (goodGuard_of_allowed p hl hlD hp))
    hScale hAdd hReserve
  let is := List.range ys.length
  let m : ℕ → ℕ := fun i => ys[i]?.getD 0
  have hmap : is.map m = ys := by
    apply List.ext_getElem (by simp [is])
    intro j hj hj'
    simp [is, m, hj']
  have hMem : ∀ i ∈ is, m i ∈ ys := by
    intro i hi
    rw [← hmap]
    exact List.mem_map.mpr ⟨i,hi,rfl⟩
  have hOld : D ≤ roundingX D := by
    have hD0 : (0:ℝ) ≤ D := by positivity
    have hLL : 1 ≤ Real.log (D:ℝ)^50 := one_le_pow₀ hLog.le
    have hC : (D:ℝ) ≤ (D:ℝ)*Real.log (D:ℝ)^50 := by
      simpa using mul_le_mul_of_nonneg_left hLL hD0
    exact_mod_cast hC.trans (Nat.le_ceil _)
  obtain ⟨zs,hND,hZs,hZrows,hZshort⟩ := hPad is m (List.nodup_range) (by simpa [is] using hYs)
    (fun i hi => by
      obtain ⟨w,hw,he⟩ := hSupp _ (hSup' _ (hMem i hi)).2
      rw [← he]
      exact ⟨(hLaw'.support w hw).1,(hLaw'.support w hw).2.1,(hLaw'.support w hw).2.2.1⟩)
    (fun i hi p hp hd => by
      obtain ⟨w,hw,he⟩ := hSupp _ (hSup' _ (hMem i hi)).2
      rw [← he] at hd
      exact ((hLaw'.support w hw).2.2.2 p (Nat.prime_def.2 hp) hd).trans hOld)
    (fun d hd hdD => by rw [← divisorCount_map, hmap]; exact hFloor d hd hdD)
  refine ⟨zs.toFinset, (List.toFinset_card_of_nodup hND).trans hZs, ?_, ?_⟩
  · intro d hd hdD
    rw [filter_toFinset_card_eq _ hND]
    exact hZshort d hd hdD
  · intro n hn
    obtain ⟨hnPos, hnMany, hnSize⟩ := hZrows n (List.mem_toFinset.mp hn)
    exact ⟨hnPos, distinctPrimeCount_eq_primeFactors_card hnPos ▸
      (manyPrimeFactors_iff_distinctPrimeCount hnPos).1 hnMany, hnSize⟩

#print axioms distinctPrimeCount_eq_primeFactors_card
#print axioms filter_toFinset_card_eq
#print axioms eventually_r36_of_law_and_repairWindows

end GreavesV2
