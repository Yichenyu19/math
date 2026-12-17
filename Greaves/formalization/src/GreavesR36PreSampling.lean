import GreavesFiniteChernoff
import GreavesInterval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Order.Floor.Semifield

/-! Quantified R36 pre-sampling: exact short marginal plus fixed guard
reserves imply a simultaneous actual multiset. No PNT is used here. -/
noncomputable section
open Finset Filter GreavesFinite
open scoped BigOperators Topology
namespace GreavesSampling

def R36SampleSize (D : ℕ) : ℕ := ⌈(D : ℝ)*(Real.log D)^50⌉₊
def R36GuardScale (D : ℕ) : ℝ := (Real.log D)^8

def GoodGuard (D : ℕ) (Y : ℝ) (l u v : ℕ) : Prop :=
  0 < l ∧ l ≤ D ∧ u.Prime ∧ v.Prime ∧ u ≠ v ∧
    Y < (u : ℝ) ∧ (u : ℝ) ≤ 2*Y ∧ Y < (v : ℝ) ∧ (v : ℝ) ≤ 2*Y ∧
    Nat.Coprime l u ∧ Nat.Coprime l v

private theorem tally_countP {α : Type*} (f : α → Bool) (xs : List α) :
    tally f xs = xs.countP f := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    simp only [tally,List.countP_cons,ih]
    split <;> omega

private theorem indexed_hits_toList {Ω : Type*} (P : Ω → Bool) {N : ℕ} (s : Fin N → Ω) :
    (List.ofFn s).countP P = hits P s := by
  rw [List.ofFn_eq_map,List.countP_map,List.countP_eq_length_filter]
  let V := (List.finRange N).filter (P ∘ s)
  have hn : V.Nodup := List.filter_sublist.nodup (List.nodup_finRange N)
  have he : V.toFinset = (univ : Finset (Fin N)).filter (fun i => P (s i) = true) := by
    ext i
    simp [V,Function.comp_def]
  change V.length = hits P s
  rw [← List.toFinset_card_of_nodup hn,he,hits]

private theorem sample_label_counts {Ω : Type*} (a : Ω → ℕ) {N : ℕ}
    (s : Fin N → Ω) (d n : ℕ) :
    divisorCount (List.ofFn (fun i => a (s i))) id d =
      hits (fun w => decide (d ∣ a w)) s ∧
    (List.ofFn (fun i => a (s i))).count n =
      hits (fun w => decide (a w = n)) s := by
  constructor
  · rw [divisorCount,tally_countP,indexed_hits_toList]
    rfl
  · rw [List.count_eq_countP,indexed_hits_toList]
    congr

private theorem atomMass_eq_filter {Ω : Type*} [Fintype Ω] (q : Ω → ℝ)
    (P : Ω → Prop) [DecidablePred P] :
    atomMass q (fun w => decide (P w)) = ∑ w ∈ (univ : Finset Ω).filter P, q w := by
  rw [atomMass,Finset.sum_filter]
  simp

theorem short_sample_mean_room {D X d : ℕ} {L : ℝ} (hL : 1 ≤ L)
    (hd : 0 < d) (hdD : d ≤ D) (hX : (D : ℝ)*L^50 ≤ X) :
    L^2 ≤ (X : ℝ)/d := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp : L^2 ≤ L^50 := pow_le_pow_right₀ hL (by norm_num)
  apply (le_div_iff₀ hd0).mpr
  calc
    _ ≤ L^50*(d : ℝ) := mul_le_mul_of_nonneg_right hp hd0.le
    _ ≤ L^50*(D : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hdD) (by positivity)
    _ ≤ _ := by simpa only [mul_comm] using hX

theorem reserve_sample_mean_room {D X l u v : ℕ} {L c : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hX : (D : ℝ)*L^50 ≤ X)
    (hGuard : GoodGuard D (L^8) l u v) :
    c*(X : ℝ)/(4*(l : ℝ)*(L^8)^2*L^2) ≤
      (X : ℝ)*(c/((l*u*v : ℕ):ℝ)/(L^2)) ∧
    (c/4)*L^32 ≤ c*(X : ℝ)/(4*(l : ℝ)*(L^8)^2*L^2) := by
  obtain ⟨hl,hlD,hu,hv,_,_,huY,_,hvY,_,_⟩ := hGuard
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu.pos
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv.pos
  have hdiv : ((l*u*v : ℕ):ℝ)*L^2 ≤ 4*(l : ℝ)*(L^8)^2*L^2 := by
    push_cast
    have huv := mul_le_mul huY hvY hv0.le (by positivity : 0 ≤ 2*L^8)
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huv hl0.le)
      (sq_nonneg L)
    convert h using 1 <;> ring
  have hpos : 0 < ((l*u*v : ℕ):ℝ)*L^2 := by push_cast; positivity
  refine ⟨?_,?_⟩
  · calc
      _ ≤ c*(X : ℝ)/(((l*u*v : ℕ):ℝ)*L^2) :=
        div_le_div_of_nonneg_left (by positivity) hpos hdiv
      _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
  · apply (le_div_iff₀ (by positivity : 0 < 4*(l : ℝ)*(L^8)^2*L^2)).mpr
    calc
      _ = c*((l : ℝ)*L^50) := by ring
      _ ≤ c*((D : ℝ)*L^50) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hlD)
          (by positivity)) hc.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hX hc.le

theorem short_floor_window {X d K : ℕ} {L : ℝ}
    (hL : 2 ≤ L) (hd : 0 < d) (hroom : L^2 ≤ (X : ℝ)/d)
    (h : |(K : ℝ)-(X : ℝ)/d| ≤ L/2*Real.sqrt ((X : ℝ)/d)) :
    |(K : ℝ)-((X/d : ℕ) : ℝ)| ≤ L*Real.sqrt ((X : ℝ)/d) := by
  let μ := (X : ℝ)/d
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have hfloor : ⌊μ⌋₊ = X/d := by dsimp [μ]; rw [Nat.floor_div_natCast,Nat.floor_natCast]
  have helo := Nat.floor_le hμ
  have hehi := Nat.lt_floor_add_one μ
  rw [hfloor] at helo hehi
  have hS : L ≤ Real.sqrt μ := by
    apply (sq_le_sq₀ (by linarith : 0 ≤ L) (Real.sqrt_nonneg _)).mp
    simpa only [Real.sq_sqrt hμ] using hroom
  have h2 : 1 ≤ L/2*Real.sqrt μ := by
    have hh := mul_le_mul (show (1:ℝ) ≤ L/2 by linarith)
      (show (1:ℝ) ≤ Real.sqrt μ by linarith) zero_le_one (by linarith : 0 ≤ L/2)
    simpa using hh
  have hfabs : |μ-((X/d : ℕ) : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr helo)]
    linarith
  calc
    _ = |((K : ℝ)-μ) + (μ-((X/d : ℕ) : ℝ))| := by congr 1; ring
    _ ≤ |(K : ℝ)-μ|+|μ-((X/d : ℕ) : ℝ)| := abs_add_le ..
    _ ≤ L/2*Real.sqrt μ + 1 := add_le_add h hfabs
    _ ≤ L*Real.sqrt μ := by linarith

theorem eventual_R36_union_budget (c : ℝ) (hc : 0 < c) :
    ∀ᶠ D : ℕ in atTop,
      let L := Real.log (D : ℝ)
      let Y := L^8
      let V := ⌊2*Y⌋₊+1
      0 < D ∧ 64 ≤ L ∧ L^2 ≤ (c/4)*L^32 ∧ V ≤ D ∧
        ((2*D + D*V^2 : ℕ) : ℝ)*Real.exp (-(L^2)/16) < 1 := by
  have hLog : Tendsto (fun D : ℕ => Real.log (D : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp := (Real.tendsto_exp_div_pow_atTop 8).comp hLog
  filter_upwards [eventually_gt_atTop (0:ℕ),hLog.eventually_ge_atTop 64,
    hLog.eventually_ge_atTop (4/c),hexp.eventually_ge_atTop 3] with D hD hL hcL hexp
  let L := Real.log (D : ℝ)
  let Y := L^8
  let V := ⌊2*Y⌋₊+1
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hC : L^2 ≤ (c/4)*L^32 := by
    have h : 1 ≤ (c/4)*L := by
      have hh := (div_le_iff₀ hc).mp hcL
      nlinarith only [hh]
    calc
      _ ≤ ((c/4)*L)*L^2 := by
        simpa using mul_le_mul_of_nonneg_right h (sq_nonneg L)
      _ = (c/4)*L^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num)) (by positivity)
  have hDL : Real.exp L = (D : ℝ) := Real.exp_log (by exact_mod_cast hD)
  have ht : 3*Y ≤ (D : ℝ) := by
    have hh : 3 ≤ Real.exp L / Y := hexp
    exact hDL ▸ (le_div_iff₀ (by dsimp [Y]; positivity)).mp hh
  have hV' : (V : ℝ) ≤ (D : ℝ) := by
    have hb : (⌊2*Y⌋₊ : ℝ) ≤ 2*Y := Nat.floor_le (by dsimp [Y]; positivity)
    have hY : 1 ≤ Y := one_le_pow₀ hL1
    dsimp [V]
    push_cast
    linarith
  have hV : V ≤ D := by exact_mod_cast hV'
  have hB : ((2*D + D*V^2 : ℕ) : ℝ) ≤ 3*Real.exp (3*L) := by
    push_cast
    have he : Real.exp (3*L) = (Real.exp L)^3 := by exact_mod_cast Real.exp_nat_mul L 3
    rw [he,hDL]
    have hm : (D : ℝ) ≤ (D : ℝ)^3 := by
      have hD1 : (1:ℝ) ≤ D := by exact_mod_cast hD
      simpa only [pow_one] using (pow_le_pow_right₀ hD1 (show 1 ≤ 3 by norm_num))
    have hV2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show (0:ℝ) ≤ V by positivity) hV' 2)
      (show (0:ℝ) ≤ D by positivity)
    nlinarith only [hm,hV2]
  have hmono : 3*L-L^2/16 ≤ -L := by
    have hL' : 0 ≤ L-64 := by dsimp [L]; linarith
    nlinarith only [mul_nonneg hL' hL0.le]
  refine ⟨hD,hL,hC,hV,?_⟩
  change ((2*D + D*V^2 : ℕ):ℝ)*Real.exp (-(L^2)/16) < 1
  calc
    _ ≤ (3*Real.exp (3*L))*Real.exp (-(L^2)/16) :=
      mul_le_mul_of_nonneg_right hB (Real.exp_nonneg _)
    _ = 3*Real.exp (3*L-L^2/16) := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
    _ ≤ 3*Real.exp (-L) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hmono) (by norm_num)
    _ < 1 := by
      rw [Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
      linarith only [Real.add_one_le_exp L,hL]

/-- Exact R36 simultaneous pre-sampling. The support is the set of
strictly positive-mass labels, and the list keeps every repeated row. -/
theorem R36_presample_finite_law (c : ℝ) (hc : 0 < c) :
    ∀ᶠ D : ℕ in atTop,
      ∀ {Ω : Type u} [Fintype Ω] (q : Ω → ℝ) (a : Ω → ℕ),
      (∀ w, 0 ≤ q w) → (∑ w, q w) = 1 →
      (∀ d : ℕ, 0 < d → d ≤ D →
        (∑ w ∈ (univ : Finset Ω).filter (fun w => d ∣ a w), q w) = 1/(d : ℝ)) →
      (∀ l u v, GoodGuard D (R36GuardScale D) l u v →
        c/((l*u*v : ℕ):ℝ)/(Real.log (D : ℝ))^2 ≤
          ∑ w ∈ (univ : Finset Ω).filter (fun w => a w = l*u*v), q w) →
      ∃ xs : List ℕ, xs.length = R36SampleSize D ∧
        (∀ n ∈ xs, ∃ w, 0 < q w ∧ a w = n) ∧
        (∀ d : ℕ, 0 < d → d ≤ D →
          |(divisorCount xs id d : ℝ)-((R36SampleSize D/d : ℕ):ℝ)| ≤
            Real.log (D : ℝ) * Real.sqrt ((R36SampleSize D : ℝ)/d)) ∧
        ∀ l u v, GoodGuard D (R36GuardScale D) l u v →
          c*(R36SampleSize D : ℝ)/(8*(l : ℝ)*(R36GuardScale D)^2*(Real.log (D : ℝ))^2) ≤
            (xs.count (l*u*v) : ℝ) := by
  classical
  filter_upwards [eventual_R36_union_budget c hc] with D hD
  intro Ω _ q a hq hNorm hShort hGuard
  let L := Real.log (D : ℝ)
  let Y := R36GuardScale D
  let X := R36SampleSize D
  let V := ⌊2*Y⌋₊+1
  obtain ⟨hDpos,hL,hGrowth,hVD,hTotal⟩ := hD
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hX : (D : ℝ)*L^50 ≤ (X : ℝ) := Nat.le_ceil _
  let ds := (Icc 1 D).product (univ : Finset Bool)
  let rs₀ := (Icc 1 D).product ((range V).product (range V))
  let rs := rs₀.filter (fun z => GoodGuard D Y z.1 z.2.1 z.2.2)
  let fd (d : ℕ) (w : Ω) := decide (d ∣ a w)
  let fr (z : ℕ × ℕ × ℕ) (w : Ω) := decide (a w = z.1*z.2.1*z.2.2)
  let σ (b : Bool) : ℝ := if b then 1 else -1
  let μd (d : ℕ) := (X : ℝ)*atomMass q (fd d)
  let μr (z : ℕ × ℕ × ℕ) := (X : ℝ)*atomMass q (fr z)
  let BadD (z : ℕ × Bool) := (univ : Finset (Fin X → Ω)).filter
    (fun s => L/2*Real.sqrt (μd z.1) < σ z.2 * ((hits (fd z.1) s : ℝ)-μd z.1))
  let BadR (z : ℕ × ℕ × ℕ) := (univ : Finset (Fin X → Ω)).filter
    (fun s => (hits (fr z) s : ℝ)<μr z/2)
  have hμd (d : ℕ) (hd : 0 < d) (hdd : d ≤ D) : μd d = (X : ℝ)/d := by
    dsimp [μd,fd]
    rw [atomMass_eq_filter,hShort d hd hdd]
    simp [div_eq_mul_inv]
  have hRD (z : ℕ × ℕ × ℕ) (hg : GoodGuard D Y z.1 z.2.1 z.2.2) :
      c*(X : ℝ)/(4*(z.1 : ℝ)*Y^2*L^2) ≤ μr z ∧ L^2 ≤ μr z := by
    have hb := hGuard z.1 z.2.1 z.2.2 hg
    have hB : (X : ℝ)*(c/((z.1*z.2.1*z.2.2 : ℕ):ℝ)/L^2) ≤ μr z := by
      dsimp [μr,fr]
      rw [atomMass_eq_filter]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    have hF := reserve_sample_mean_room hL0 hc hX hg
    exact ⟨hF.1.trans hB,hGrowth.trans ((hF.2.trans hF.1).trans hB)⟩
  let e := Real.exp (-(L^2)/16)
  have hBadD (z : ℕ × Bool) (hz : z ∈ ds) : eventMass q (BadD z) ≤ e := by
    have hmem := Finset.mem_Icc.mp (Finset.mem_product.mp hz).1
    have hσ : σ z.2 = 1 ∨ σ z.2 = -1 := by cases z.2 <;> simp [σ]
    have hr := short_sample_mean_room hL1 (by omega : 0 < z.1) hmem.2 hX
    rw [← hμd z.1 (by omega) hmem.2] at hr
    exact finite_signed_gaussian_window hq hNorm (fd z.1) X hL0 hσ hr
  have hBadR (z : ℕ × ℕ × ℕ) (hz : z ∈ rs) : eventMass q (BadR z) ≤ e := by
    have hg := (mem_filter.mp hz).2
    have hTail := finite_halfmean_lower_tail hq hNorm (fr z) X
    apply hTail.trans
    apply Real.exp_le_exp.mpr
    linarith only [(hRD z hg).2]
  have hds : ds.card = 2*D := by simp [ds,Nat.card_Icc,mul_comm]
  have hrs : rs.card ≤ D*V^2 := by
    apply (Finset.card_filter_le _ _).trans
    simp [rs₀,Nat.card_Icc,pow_two]
  let bad := (ds.biUnion BadD) ∪ (rs.biUnion BadR)
  have hBad : eventMass q bad < 1 := by
    have hDsum : (∑ z ∈ ds, eventMass q (BadD z)) ≤ (ds.card : ℝ)*e := by
      calc
        _ ≤ ∑ _z ∈ ds, e := Finset.sum_le_sum hBadD
        _ = _ := by simp
    have hRsum : (∑ z ∈ rs, eventMass q (BadR z)) ≤ (rs.card : ℝ)*e := by
      calc
        _ ≤ ∑ _z ∈ rs, e := Finset.sum_le_sum hBadR
        _ = _ := by simp
    calc
      _ ≤ eventMass q (ds.biUnion BadD) + eventMass q (rs.biUnion BadR) :=
        eventMass_union_le hq _ _
      _ ≤ (ds.card : ℝ)*e + (rs.card : ℝ)*e :=
        add_le_add ((eventMass_biUnion_le hq ds BadD).trans hDsum)
          ((eventMass_biUnion_le hq rs BadR).trans hRsum)
      _ ≤ ((2*D + D*V^2 : ℕ):ℝ)*e := by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        rw [← Nat.cast_add]
        exact_mod_cast add_le_add hds.le hrs
      _ < _ := hTotal
  obtain ⟨s,hs,hpos⟩ := exists_positive_sample_outside hq hNorm bad hBad
  let xs := List.ofFn (fun i => a (s i))
  refine ⟨xs,by simp [xs,X],?_,?_,?_⟩
  · intro n hn
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hn
    exact ⟨s i,hpos i,hi⟩
  · intro d hd hdD
    have hPass (b : Bool) : σ b*((hits (fd d) s : ℝ)-μd d) ≤ L/2*Real.sqrt (μd d) := by
      by_contra! hb
      apply hs
      apply mem_union_left
      exact mem_biUnion.mpr ⟨(d,b),mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,hdD⟩,mem_univ _⟩,
        mem_filter.mpr ⟨mem_univ _,hb⟩⟩
    have hp := hPass true
    have hm := hPass false
    simp [σ] at hp hm
    rw [hμd d hd hdD] at hp hm
    have hA : |(hits (fd d) s : ℝ)-(X : ℝ)/d| ≤ L/2*Real.sqrt ((X : ℝ)/d) := abs_le.mpr
      ⟨by linarith only [hm],by linarith only [hp]⟩
    have hC := short_floor_window (K := hits (fd d) s) (by dsimp [L]; linarith) hd
      (short_sample_mean_room hL1 hd hdD hX) hA
    rw [(sample_label_counts a s d 1).1]
    exact hC
  · intro l u v hg
    let z : ℕ × ℕ × ℕ := (l,u,v)
    have hz : z ∈ rs := by
      have hu : u < V := Nat.lt_succ_of_le (Nat.le_floor hg.2.2.2.2.2.2.1)
      have hv : v < V := Nat.lt_succ_of_le (Nat.le_floor hg.2.2.2.2.2.2.2.2.1)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt hg.1,hg.2.1⟩,
        mem_product.mpr ⟨mem_range.mpr hu,mem_range.mpr hv⟩⟩,hg⟩
    have hpass : μr z/2 ≤ (hits (fr z) s : ℝ) := by
      by_contra! hf
      exact hs (mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,hf⟩⟩))
    change _ ≤ ((List.ofFn (fun i => a (s i))).count (l*u*v) : ℝ)
    rw [(sample_label_counts a s 1 (l*u*v)).2]
    refine le_trans ?_ hpass
    have hh := (hRD z hg).1
    change c*(X : ℝ)/(4*(l : ℝ)*Y^2*L^2) ≤ μr z at hh
    rw [show c*(X : ℝ)/(8*(l : ℝ)*Y^2*L^2) =
      (c*(X : ℝ)/(4*(l : ℝ)*Y^2*L^2))/2 by ring]
    exact div_le_div_of_nonneg_right hh (by norm_num)

#print axioms short_sample_mean_room
#print axioms reserve_sample_mean_room
#print axioms short_floor_window
#print axioms eventual_R36_union_budget
#print axioms R36_presample_finite_law

end GreavesSampling

#print axioms GreavesSampling.tally_countP

#print axioms GreavesSampling.indexed_hits_toList

#print axioms GreavesSampling.sample_label_counts

#print axioms GreavesSampling.atomMass_eq_filter
