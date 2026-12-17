import GreavesProfileGeometry
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The entire support-independent high-modulus estimate and a uniform
bound for the low-modulus relative error. -/
noncomputable section
namespace GreavesResampling
open Finset GreavesPacketLaw
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

theorem gamma_numerical_lower
    (bins : I → Finset P) (w : P → ℝ) (M : ℕ) (b e : ℝ)
    (hb : 0 < b) (he : 0 ≤ e) (hMass : ∀ i, b ≤ ∑ p ∈ bins i, w p)
    (hSmall : (2*(M : ℝ))*e < b) :
    0 < gamma bins w M (fun _ => e) ∧ gamma bins w M (fun _ => e) ≤ 1 ∧
    1 - ((M*Fintype.card I : ℕ) : ℝ)*((2*(M : ℝ))*e/b) ≤ gamma bins w M (fun _ => e) := by
  let z := (2*(M : ℝ))*e/b
  have hz : 0 ≤ z := by unfold z; positivity
  have hz1 : z < 1 := (div_lt_one hb).mpr hSmall
  have hsmall (i : I) : 0 < (∑ p ∈ bins i, w p) - (2*M : ℕ)*e := by
    push_cast
    have hh := hMass i
    linarith
  have hsh (i : I) : 0 < shrink w (bins i) M e ∧ shrink w (bins i) M e ≤ 1 :=
    shrink_mem _ _ _ he (hsmall i)
  have hge (i : I) : 1-z ≤ shrink w (bins i) M e := by
    have hL : 0 < ∑ p ∈ bins i,w p := hb.trans_le (hMass i)
    unfold shrink z
    push_cast
    have h := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2*(M : ℝ)*e by positivity) hb (hMass i)
    rw [sub_div,div_self hL.ne']
    linarith
  have hprod : (1-z)^(M*Fintype.card I) ≤ gamma bins w M (fun _ => e) := by
    calc
      _ = ∏ _i : I,(1-z)^M := by rw [prod_const,card_univ,pow_mul]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => pow_nonneg (sub_nonneg.mpr hz1.le) _)
        (fun i _ => pow_le_pow_left₀ (sub_nonneg.mpr hz1.le) (hge i) M)
  refine ⟨prod_pos (fun i _ => pow_pos (hsh i).1 _),
    prod_le_one₀ (fun i _ => pow_nonneg (hsh i).1.le _) (fun i _ => pow_le_one₀ (hsh i).1.le (hsh i).2),?_⟩
  have h := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ 1-z by linarith) (M*Fintype.card I)
  exact (show 1-((M*Fintype.card I : ℕ) : ℝ)*z ≤ (1-z)^(M*Fintype.card I) by linarith only [h]).trans hprod

theorem uniform_gamma_good (M N : ℕ) (b q : ℝ)
    (hb : 0 < b) (hq : q < 1) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 ≤ e → e ≤ e₀ →
      2*(M : ℝ)*e < b ∧ q ≤ 1-((M*N : ℕ) : ℝ)*(2*(M : ℝ)*e/b) := by
  let c := 2*((M : ℝ)+1)^2*((N : ℝ)+1)
  have hc : 0 < c := by dsimp [c]; positivity
  let e₀ := b*min 1 (1-q)/(2*c)
  have hm : 0 < min 1 (1-q) := lt_min (by norm_num) (by linarith)
  have he₀ : 0 < e₀ := by unfold e₀; positivity
  refine ⟨e₀,he₀,?_⟩
  intro e he hE
  have hcM : 2*(M : ℝ) ≤ c := by
    dsimp [c]
    nlinarith only [show 0 ≤ (M : ℝ) by positivity,show 0 ≤ (N : ℝ) by positivity,
      show 0 ≤ ((M : ℝ)+1)^2*(N : ℝ) by positivity,
      show 0 ≤ (M : ℝ)^2 by positivity]
  have hcN : (((M*N : ℕ) : ℝ))*(2*(M : ℝ)) ≤ c := by
    push_cast
    dsimp [c]
    nlinarith only [show 0 ≤ (M : ℝ) by positivity,show 0 ≤ (N : ℝ) by positivity,
      show 0 ≤ (M : ℝ)*(N : ℝ) by positivity,show 0 ≤ (M : ℝ)^2 by positivity]
  have hz : c*e ≤ b*min 1 (1-q)/2 := by
    have hh := mul_le_mul_of_nonneg_left hE hc.le
    have heq : c*e₀ = b*min 1 (1-q)/2 := by dsimp [e₀]; field_simp
    rwa [heq] at hh
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left 1 (1-q)) hb.le
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right 1 (1-q)) hb.le
  constructor
  · exact ((mul_le_mul_of_nonneg_right hcM he).trans hz).trans_lt (by nlinarith only [h₁,hb])
  · have heq : (((M*N : ℕ) : ℝ))*(2*(M : ℝ)*e/b) =
        ((((M*N : ℕ) : ℝ))*(2*(M : ℝ))*e)/b := by ring
    rw [heq]
    have hh := div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hcN he).trans hz) hb.le
    have hh' : b*min 1 (1-q) / 2 / b = min 1 (1-q)/2 := by field_simp
    rw [hh'] at hh
    linarith only [hh,min_le_right (1:ℝ) (1-q),hq]

theorem leading_high_bound (w : P → ℝ) (S A : Finset P) (M k : ℕ) (b : ℝ)
    (hk : k ≤ M) (hb : 0 < b) (hb1 : b ≤ 1) (hMass : b ≤ ∑ p ∈ S,w p)
    (hw : ∀ p,0 ≤ w p) :
    leading w S A k ≤ (∏ p ∈ A,w p)*(((M : ℝ)+1)^M/b^M) := by
  classical
  let B := ((M : ℝ)+1)^M/b^M
  have hW := prod_nonneg (s := A) (fun p _ => hw p)
  by_cases hA : A.card ≤ k
  · have haM := hA.trans hk
    have hK :
        ((Nat.choose k A.card : ℝ)*(Nat.factorial A.card : ℝ))/((∑ p ∈ S,w p)^A.card) ≤ B := by
      have hpow : (k : ℝ)^A.card ≤ ((M : ℝ)+1)^M :=
        (pow_le_pow_left₀ (by positivity) (show (k : ℝ) ≤ (M : ℝ)+1 by exact_mod_cast (by omega : k ≤ M+1)) _).trans
          (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) M] : 1 ≤ (M : ℝ)+1) haM)
      have hdesc : (Nat.choose k A.card : ℝ)*(Nat.factorial A.card : ℝ) ≤ (k : ℝ)^A.card := by
        exact_mod_cast (show k.choose A.card*A.card.factorial ≤ k^A.card by
          rw [mul_comm,← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow k A.card)
      have hB : b^M ≤ (∑ p ∈ S,w p)^A.card :=
        (pow_le_pow_of_le_one hb.le hb1 haM).trans (pow_le_pow_left₀ hb.le hMass _)
      calc
        _ ≤ ((M : ℝ)+1)^M / (∑ p ∈ S,w p)^A.card :=
          div_le_div_of_nonneg_right (hdesc.trans hpow) ((pow_pos hb M).le.trans hB)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hb _) hB
    unfold leading
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hK hW
  · rw [leading,Nat.choose_eq_zero_of_lt (lt_of_not_ge hA)]
    simp only [Nat.cast_zero,zero_mul,mul_zero,zero_div]
    exact mul_nonneg hW (by change 0 ≤ ((M : ℝ)+1)^M/b^M; positivity)

theorem resampled_any_moment_upper
    (bins A : I → Finset P) (ν : Finset P → ℝ) (w : P → ℝ) (M : ℕ) (ε : I → ℝ)
    (H : GoodResampling bins ν w M ε)
    (hn : ∑ T : Finset P, ν T = 1)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j))) (hA : ∀ i, A i ⊆ bins i)
    (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) (hMass : ∀ i, b ≤ ∑ p ∈ bins i,w p)
    (hγ : 1/2 ≤ gamma bins w M ε) :
    (∑ U : Finset P, resampledLaw bins ν w U * incidence (merge A) U) ≤
      (2*(((M : ℝ)+1)^M/b^M)^Fintype.card I)*markedWeight A w := by
  have h := (resampled_hit_vs_leading (A := A) H hdis hA).2
  let B := ((M : ℝ)+1)^M/b^M
  let W := markedWeight A w
  have hBW : 0 ≤ B^Fintype.card I*W :=
    mul_nonneg (by positivity) (prod_nonneg fun _ _ => prod_nonneg fun p hp => H.atom_nonneg p)
  have hSum : (∑ T : Finset P, ν T * ∏ i, leading w (bins i) (A i) (occupancy bins T i)) ≤
      B^Fintype.card I*W := calc
    _ ≤ ∑ T : Finset P,ν T*(B^Fintype.card I*W) := by
      apply sum_le_sum
      intro T _
      by_cases hT : ν T = 0
      · simp [hT]
      · apply mul_le_mul_of_nonneg_left _ (H.input_nonneg T)
        change _ ≤ B^Fintype.card I*markedWeight A w
        rw [show B^Fintype.card I = ∏ _ : I,B by rw [prod_const,card_univ],markedWeight,← prod_mul_distrib]
        apply prod_le_prod₀
        · intro i _
          unfold leading
          exact div_nonneg (mul_nonneg (prod_nonneg fun p _ => H.atom_nonneg p) (by positivity))
            (pow_nonneg (sum_nonneg fun p _ => H.atom_nonneg p) _)
        · intro i hi
          simpa [mul_comm B] using leading_high_bound w (bins i) (A i) M _ b
            (H.occupancy_le T hT i) hb hb1 (hMass i) H.atom_nonneg
    _ = _ := by rw [← sum_mul,hn,one_mul]
  refine h.trans ((div_le_div_of_nonneg_right hSum (by linarith)).trans ?_)
  have hh := div_le_div_of_nonneg_left hBW (by norm_num : (0:ℝ)<1/2) hγ
  convert hh using 1
  ring

end GreavesResampling
#print axioms GreavesResampling.gamma_numerical_lower
#print axioms GreavesResampling.uniform_gamma_good
#print axioms GreavesResampling.resampled_any_moment_upper
