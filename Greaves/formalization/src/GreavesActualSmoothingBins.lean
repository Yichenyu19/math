import GreavesSmoothedBounds
import GreavesPrimeBandConvergence
import GreavesR37ClippedLaw

/-! Actual prime-weight bins of fixed positive lengths in log_X
coordinate. They partition precisely the retained primes ≤X. -/
noncomputable section
namespace GreavesResampling
open Finset Filter GreavesMertens GreavesPacketLaw
open scoped BigOperators

abbrev sourceAlphabet := initialRoughAlphabet

abbrev keptAlphabet := keptRoughAlphabet

def binEdge (t : ℝ) (N j : ℕ) : ℝ := t+(1-t)*(j : ℝ)/(N : ℝ)

def actualBin (X : ℕ) (t D : ℝ) (N : ℕ) (i : Fin N) : Finset ↥(sourceAlphabet X t D) :=
  univ.filter (fun p => (X : ℝ)^(binEdge t N i.val) < (p.val : ℝ) ∧
    (p.val : ℝ) ≤ (X : ℝ)^(binEdge t N (i.val+1)))

def primeAtom {X : ℕ} {t D : ℝ} (p : ↥(sourceAlphabet X t D)) : ℝ := 1/(p.val : ℝ)

def primeCoord {X : ℕ} {t D : ℝ} (p : ↥(sourceAlphabet X t D)) : ℝ := Real.log (p.val : ℝ)/Real.log (X : ℝ)

theorem binEdge_zero (t : ℝ) (N : ℕ) : binEdge t N 0 = t := by simp [binEdge]

theorem binEdge_last (t : ℝ) {N : ℕ} (hN : 0 < N) : binEdge t N N = 1 := by
  unfold binEdge
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [h]
  ring

theorem binEdge_mono {t : ℝ} (ht : t ≤ 1) (N : ℕ) : Monotone (binEdge t N) := by
  intro j k hj
  unfold binEdge
  gcongr

theorem binEdge_step (t : ℝ) (N j : ℕ) : binEdge t N (j+1) = binEdge t N j+(1-t)/(N : ℝ) := by
  unfold binEdge
  push_cast
  ring

theorem actualBin_mem {X : ℕ} {t D : ℝ} {N : ℕ} {i : Fin N} {p : ↥(sourceAlphabet X t D)} :
    p ∈ actualBin X t D N i ↔
      (X : ℝ)^(binEdge t N i.val) < (p.val : ℝ) ∧ (p.val : ℝ) ≤ (X : ℝ)^(binEdge t N (i.val+1)) := by
  simp [actualBin]

theorem sourceAlphabet_posprime {X : ℕ} {t D : ℝ} (hX : 0 < (X : ℝ)) (hD : 0 ≤ D) (p : ↥(sourceAlphabet X t D)) :
    (X : ℝ)^t < (p.val : ℝ) ∧ (p.val : ℝ) ≤ D ∧ p.val.Prime :=
  (mem_primeBand (Real.rpow_nonneg hX.le _) hD).mp p.property

theorem actualBin_disjoint {X : ℕ} {t D : ℝ} (hX : 1 ≤ (X : ℝ)) (ht : t ≤ 1) (N : ℕ) :
    Pairwise (fun i j : Fin N => Disjoint (actualBin X t D N i) (actualBin X t D N j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hi hj
  obtain ⟨hi₁,hi₂⟩ := actualBin_mem.mp hi
  obtain ⟨hj₁,hj₂⟩ := actualBin_mem.mp hj
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h|h
  · exact not_lt_of_ge (hi₂.trans (Real.rpow_le_rpow_of_exponent_le hX (binEdge_mono ht N h))) hj₁
  · exact not_lt_of_ge (hj₂.trans (Real.rpow_le_rpow_of_exponent_le hX (binEdge_mono ht N h))) hi₁

theorem actualBins_union {X : ℕ} {t D : ℝ} (hX : 1 ≤ (X : ℝ)) (ht : t ≤ 1) (hD : 0 ≤ D) {N : ℕ} (hN : 0 < N) :
    merge (actualBin X t D N) = keptAlphabet X t D := by
  classical
  ext p
  simp only [merge,mem_biUnion,mem_univ,true_and,keptAlphabet,mem_keptRoughAlphabet,← Nat.cast_le (α := ℝ)]
  constructor
  · rintro ⟨i,hi⟩
    have h := (actualBin_mem.mp hi).2.trans
      (Real.rpow_le_rpow_of_exponent_le hX (binEdge_mono ht N (show i.val+1 ≤ N from i.isLt)))
    simpa [binEdge_last t hN] using h
  · intro hp
    have hlast : (p.val : ℝ) ≤ (X : ℝ)^(binEdge t N N) := by simpa [binEdge_last t hN] using hp
    let ex : ∃ j : ℕ, (p.val : ℝ) ≤ (X : ℝ)^(binEdge t N j) := ⟨N,hlast⟩
    have hFind := Nat.find_min' ex hlast
    have hFind0 : Nat.find ex ≠ 0 := by
      intro he
      have hp0 := (sourceAlphabet_posprime (zero_lt_one.trans_le hX) hD p).1
      have h := Nat.find_spec ex
      rw [he,binEdge_zero] at h
      exact (not_lt_of_ge h) hp0
    let i := Nat.find ex-1
    have hie : i+1 = Nat.find ex := by dsimp [i]; omega
    have hi : i < N := by omega
    refine ⟨⟨i,hi⟩,actualBin_mem.mpr ⟨?_,?_⟩⟩
    · exact lt_of_not_ge (Nat.find_min ex (by omega : i < Nat.find ex))
    · rw [hie]
      exact Nat.find_spec ex

theorem actualBin_x_width {X : ℕ} {t D : ℝ} (hX : 1 < (X : ℝ)) (hD : 0 ≤ D) {N : ℕ} {i : Fin N}
    {p : ↥(sourceAlphabet X t D)} (hp : p ∈ actualBin X t D N i) :
    binEdge t N i.val ≤ primeCoord p ∧
      primeCoord p ≤ binEdge t N i.val+(1-t)/(N : ℝ) := by
  obtain ⟨hl,hu⟩ := actualBin_mem.mp hp
  have hx0 := zero_lt_one.trans hX
  have hlog := Real.log_pos hX
  have hp0 := (sourceAlphabet_posprime hx0 hD p).2.2.pos
  unfold primeCoord
  rw [le_div_iff₀ hlog,div_le_iff₀ hlog,← binEdge_step]
  constructor
  · rw [← Real.log_rpow hx0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hl.le
  · rw [← Real.log_rpow hx0]
    exact Real.log_le_log (by exact_mod_cast hp0) hu

theorem actualBin_measure {X : ℕ} {t D : ℝ} (hX : 1 ≤ (X : ℝ)) (ht : t ≤ 1) (hD : (X : ℝ) ≤ D)
    {N : ℕ} (hN : 0 < N) (i : Fin N) :
    (∑ p ∈ actualBin X t D N i, primeAtom p) =
      bandMass ((X : ℝ)^(binEdge t N i.val)) ((X : ℝ)^(binEdge t N (i.val+1))) := by
  classical
  let Q := sourceAlphabet X t D
  let val : ↥Q ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  let E := primeBand ((X : ℝ)^(binEdge t N i.val)) ((X : ℝ)^(binEdge t N (i.val+1)))
  have hx0 : 0 ≤ (X : ℝ) := zero_le_one.trans hX
  have hlo : t ≤ binEdge t N i.val := by exact (binEdge_zero t N).symm.le.trans (binEdge_mono ht N (Nat.zero_le _))
  have hhi : binEdge t N (i.val+1) ≤ 1 := by
    rw [← binEdge_last t hN]
    exact binEdge_mono ht N i.isLt
  have hEq : (actualBin X t D N i).map val = E := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      obtain ⟨h₁,h₂⟩ := actualBin_mem.mp hq
      exact (mem_primeBand (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hx0 _)).mpr
        ⟨h₁,h₂,(sourceAlphabet_posprime (zero_lt_one.trans_le hX) (hx0.trans hD) q).2.2⟩
    · intro hp
      obtain ⟨h₁,h₂,hpP⟩ := (mem_primeBand (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hx0 _)).mp hp
      have hQ : p ∈ Q := (mem_primeBand (Real.rpow_nonneg hx0 _) (hx0.trans hD)).mpr
        ⟨(Real.rpow_le_rpow_of_exponent_le hX hlo).trans_lt h₁,
          h₂.trans ((Real.rpow_le_rpow_of_exponent_le hX hhi).trans (by simpa using hD)),hpP⟩
      exact mem_map.mpr ⟨⟨p,hQ⟩,actualBin_mem.mpr ⟨h₁,h₂⟩,rfl⟩
  change (∑ p ∈ actualBin X t D N i, primeAtom p) = ∑ p ∈ E,(1 : ℝ)/(p : ℝ)
  rw [← hEq,sum_map]
  rfl

theorem eventually_actualBin_mass_lower (t : ℝ) (N : ℕ) (ht : 0 < t)
    (ht1 : t < 1) (hN : 0 < N) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ᶠ X : ℕ in atTop,
      ∀ D : ℝ, (X : ℝ) ≤ D → ∀ i : Fin N, b ≤ ∑ p ∈ actualBin X t D N i, primeAtom p := by
  let ξ := (1-t)/(N : ℝ)
  have hξ : 0 < ξ := div_pos (by linarith) (by exact_mod_cast hN)
  let b := min (1:ℝ) (Real.log (1+ξ)/2)
  have hb : 0 < b := lt_min (by norm_num) (by have := Real.log_pos (show 1<1+ξ by linarith); positivity)
  refine ⟨b,hb,min_le_left _ _,?_⟩
  have hL := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (2*mertensConstant/(t*b)))
  filter_upwards [eventually_gt_atTop (1:ℕ),
    tendsto_natCast_atTop_atTop.eventually hL,
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop ht).eventually_ge_atTop (2:ℝ))]
    with X hX hLog hXt
  intro D hD i
  have hX1 : (1:ℝ) < X := by exact_mod_cast hX
  let z := binEdge t N i.val
  have hz : t ≤ z := by
    calc
      _ = binEdge t N 0 := (binEdge_zero t N).symm
      _ ≤ _ := binEdge_mono ht1.le N (Nat.zero_le _)
  have hz1 : z ≤ 1 := (binEdge_mono ht1.le N i.isLt.le).trans_eq (binEdge_last t hN)
  have hz0 := ht.trans_le hz
  have hratio : 1+ξ ≤ binEdge t N (i.val+1)/z := by
    apply (le_div_iff₀ hz0).mpr
    rw [binEdge_step]
    nlinarith only [mul_le_mul_of_nonneg_left hz1 hξ.le]
  have hErr := reciprocal_power_band_uniform hX1 ht hz
    (binEdge_mono ht1.le N (Nat.le_succ i.val)) hXt
  have hErrB : 2*mertensConstant/(t*Real.log (X : ℝ)) ≤ b := by
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos ht hb)).mp hLog) ht.le
    apply (div_le_iff₀ (mul_pos ht (Real.log_pos hX1))).mpr
    nlinarith only [((div_le_iff₀ (mul_pos ht hb)).mp hLog)]
  rw [actualBin_measure hX1.le ht1.le hD hN]
  have hh := (abs_le.mp hErr).1
  have hLo := Real.log_le_log (show 0 < 1+ξ by positivity) hratio
  have hB2 := min_le_right (1:ℝ) (Real.log (1+ξ)/2)
  linarith only [hh,hLo,hErrB,hB2]

end GreavesResampling
#print axioms GreavesResampling.actualBins_union
#print axioms GreavesResampling.actualBin_x_width
#print axioms GreavesResampling.actualBin_measure
#print axioms GreavesResampling.eventually_actualBin_mass_lower
