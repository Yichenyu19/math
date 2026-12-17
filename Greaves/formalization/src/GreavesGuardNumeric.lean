import GreavesGuardReserve

open Finset
open scoped BigOperators
namespace GreavesGuard
noncomputable section
set_option maxHeartbeats 1600000

def amplitude (S : ℝ) (X d : ℕ) : ℝ := S * Real.sqrt ((X:ℝ)/(d:ℝ))

theorem amplitude_nonneg {S : ℝ} (hS : 0 ≤ S) (X d : ℕ) : 0 ≤ amplitude S X d := by
  unfold amplitude; positivity

theorem two_pow_primeFactors_card_le {n : ℕ} (hn : 0 < n) : 2 ^ n.primeFactors.card ≤ n := by
  calc
    _ = ∏ p ∈ n.primeFactors, (2:ℕ) := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
    _ ≤ _ := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem amplitude_ge_of_index_le {S : ℝ} (hS : 0 ≤ S) (X : ℕ) {d D : ℕ}
    (hd : 0 < d) (hD : d ≤ D) : amplitude S X D ≤ amplitude S X d := by
  unfold amplitude
  apply mul_le_mul_of_nonneg_left _ hS
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hd) (by exact_mod_cast hD)

theorem amplitude_divisor {S : ℝ} {X n p : ℕ} (hn : 0 < n) (hp : p ∣ n) :
    amplitude S X (n/p) = amplitude S X n * Real.sqrt (p:ℝ) := by
  have hp₀ := Nat.pos_of_dvd_of_pos hp hn
  have hnp : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hn hp) hp₀
  have he : ((n/p : ℕ):ℝ) * (p:ℝ) = n := by exact_mod_cast Nat.div_mul_cancel hp
  have hratio : (X:ℝ)/((n/p:ℕ):ℝ) = ((X:ℝ)/(n:ℝ))*(p:ℝ) := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hnp' : 0 < ((n/p : ℕ):ℝ) := by exact_mod_cast hnp
    field_simp
    nlinarith only [he]
  unfold amplitude
  rw [hratio,Real.sqrt_mul (by positivity),mul_assoc]

theorem twoParents_prod_dvd {Y : ℝ} {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ twoParents Y m) :
    p.1*p.2 ∣ m := by
  obtain ⟨h₁,h₂,hne⟩ := twoParents_spec hp
  have hu := oneParents_spec h₁
  have hv := oneParents_spec h₂
  have hcop : p.1.Coprime p.2 := hu.1.coprime_iff_not_dvd.mpr
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hu.1 hv.1).mp h))
  exact hcop.mul_dvd_of_dvd_of_dvd hu.2.1 hv.2.1

theorem card_twoParents_le {Y : ℝ} {m R : ℕ} (hR : m.primeFactors.card ≤ R) :
    (twoParents Y m).card ≤ R^2 := by
  have hP : (oneParents Y m).card ≤ R :=
    (Finset.card_filter_le _ _).trans hR
  unfold twoParents
  apply (Finset.card_filter_le _ _).trans
  change ((oneParents Y m) ×ˢ (oneParents Y m)).card ≤ R^2
  rw [Finset.card_product,sq]
  exact Nat.mul_le_mul hP hP

theorem parentBudget_sqrt_upper {Y S : ℝ} (hY : 0 ≤ Y) (hS : 0 ≤ S)
    (N X m R : ℕ) (hm : 0 < m) (hR : m.primeFactors.card ≤ R) :
    parentBudget Y N (amplitude S X) m ≤
      amplitude S X m * ((R:ℝ)*Real.sqrt (2*Y)/(N:ℝ) + (R:ℝ)^2*(2*Y)/(N:ℝ)^2) +
      ((R:ℝ) + (R:ℝ)^2) := by
  let C := amplitude S X m
  have hC : 0 ≤ C := amplitude_nonneg hS _ _
  have h1 : (∑ p ∈ oneParents Y m, oneAllowance N (amplitude S X) (m/p)) ≤
      (R:ℝ)*(C*Real.sqrt (2*Y)/(N:ℝ)+1) := by
    calc
      _ ≤ ∑ _ ∈ oneParents Y m, (C*Real.sqrt (2*Y)/(N:ℝ)+1) := by
        apply Finset.sum_le_sum
        intro p hp
        have h := oneParents_spec hp
        unfold oneAllowance
        rw [amplitude_divisor hm h.2.1]
        have ha := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h.2.2.2.2) hC
        linarith only [div_le_div_of_nonneg_right ha (by positivity : 0 ≤ (N:ℝ))]
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have hP : (oneParents Y m).card ≤ R := (Finset.card_filter_le _ _).trans hR
        have hP' : ((oneParents Y m).card:ℝ) ≤ (R:ℝ) := by exact_mod_cast hP
        exact mul_le_mul_of_nonneg_right hP' (by positivity)
  have h2 : (∑ p ∈ twoParents Y m, twoAllowance N (amplitude S X) (m/(p.1*p.2))) ≤
      (R:ℝ)^2*(C*(2*Y)/(N:ℝ)^2+1) := by
    calc
      _ ≤ ∑ _ ∈ twoParents Y m, (C*(2*Y)/(N:ℝ)^2+1) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨h₁,h₂,_⟩ := twoParents_spec hp
        have hUb : (p.1:ℝ)*(p.2:ℝ) ≤ (2*Y)^2 :=
          (mul_le_mul (oneParents_spec h₁).2.2.2.2 (oneParents_spec h₂).2.2.2.2
            (by positivity) (by positivity)).trans_eq (by ring)
        have he : Real.sqrt ((p.1*p.2:ℕ):ℝ) ≤ 2*Y := by
          push_cast
          exact (Real.sqrt_le_sqrt hUb).trans_eq (Real.sqrt_sq (by positivity))
        unfold twoAllowance
        rw [amplitude_divisor hm (twoParents_prod_dvd hp)]
        have ha := mul_le_mul_of_nonneg_left he hC
        linarith only [div_le_div_of_nonneg_right ha (sq_nonneg (N:ℝ))]
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have hP : ((twoParents Y m).card:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast card_twoParents_le (Y := Y) hR
        exact mul_le_mul_of_nonneg_right hP (by positivity)
  unfold parentBudget
  refine (add_le_add h1 h2).trans_eq ?_
  change (R:ℝ)*(C*Real.sqrt (2*Y)/(N:ℝ)+1) + (R:ℝ)^2*(C*(2*Y)/(N:ℝ)^2+1) = _
  ring

theorem residual_sqrt_bound {D N K X R : ℕ} {Y L : ℝ} {g : Routing}
    (hg : Balanced D Y N g) (hK : D*(⌈2*Y⌉₊)^2 ≤ K) (hY : 0 ≤ Y) (hL : 0 ≤ L)
    (target seed : ℕ → ℤ)
    (hR : ∀ m, 0 < m → m ≤ D → m.primeFactors.card ≤ R)
    (he : ∀ m, 0 < m → m ≤ D → |((target m-rowSum K m seed : ℤ):ℝ)| ≤ amplitude L X m)
    (hScale : (R:ℝ)*Real.sqrt (2*Y)/(N:ℝ) + (R:ℝ)^2*(2*Y)/(N:ℝ)^2 ≤ 1/4)
    (hAdd : (R:ℝ)+(R:ℝ)^2 ≤ amplitude (2*L) X D/4) :
    ∀ m, 0 < m → m ≤ D → ((residual K g target seed m).natAbs:ℝ) ≤ amplitude (2*L) X m := by
  apply residual_bound_of_parentBudget hg hK target seed (amplitude (2*L) X) (amplitude L X)
    (amplitude_nonneg (by positivity) X) he
  intro m hm hD
  have hh := parentBudget_sqrt_upper hY (show 0 ≤ 2*L by positivity) N X m R hm (hR m hm hD)
  have h := mul_le_mul_of_nonneg_left hScale (amplitude_nonneg (show 0 ≤ 2*L by positivity) X m)
  have ha := div_le_div_of_nonneg_right (amplitude_ge_of_index_le (S := 2*L) (by positivity) X hm hD)
    (by norm_num : (0:ℝ)≤4)
  have he : amplitude (2*L) X m = 2*amplitude L X m := by unfold amplitude; ring
  linarith only [hh,h,ha,hAdd,he]

theorem inverse_sqrt_le_difference (j : ℕ) :
    (1:ℝ) / Real.sqrt ((j:ℝ)+1) ≤
      2*(Real.sqrt ((j:ℝ)+1)-Real.sqrt (j:ℝ)) := by
  let a := Real.sqrt ((j:ℝ)+1)
  let b := Real.sqrt (j:ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hba : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have hs₁ : a^2 = (j:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hs₂ : b^2 = (j:ℝ) := Real.sq_sqrt (by positivity)
  change 1/a ≤ 2*(a-b)
  apply (div_le_iff₀ ha).mpr
  nlinarith only [hs₁,hs₂,mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hba)]

theorem sum_inverse_sqrt_le (M : ℕ) :
    (∑ j ∈ Finset.range M, (1:ℝ)/Real.sqrt ((j:ℝ)+1)) ≤ 2*Real.sqrt (M:ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith only [ih,inverse_sqrt_le_difference M]

theorem multiples_range_image (D l : ℕ) (hl : 0 < l) :
    (Finset.range D).filter (fun i => l ∣ i+1) =
      (Finset.range (D/l)).image (fun j => l*(j+1)-1) := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
  constructor
  · rintro ⟨hi,⟨j,hj⟩⟩
    have hj₀ : j > 0 := by by_contra! h; simp [show j=0 by omega] at hj
    refine ⟨j-1,?_ ,?_⟩
    · have hh : j ≤ D/l := (Nat.le_div_iff_mul_le hl).mpr (by rw [mul_comm,← hj]; omega)
      omega
    · rw [show j-1+1 = j by omega,← hj]
      omega
  · rintro ⟨j,hj,rfl⟩
    have hMul : 0 < l*(j+1) := by positivity
    have hh : (j+1)*l ≤ D := (Nat.le_div_iff_mul_le hl).mp (by omega)
    constructor
    · rw [mul_comm] at hh
      omega
    · rw [show l*(j+1)-1+1 = l*(j+1) by omega]
      exact Nat.dvd_mul_right _ _

theorem sum_amplitude_multiples_le {S : ℝ} (hS : 0 ≤ S) (D X l : ℕ) (hl : 0 < l) :
    (∑ i ∈ Finset.range D, if l ∣ i+1 then amplitude S X (i+1) else 0) ≤
      2*S*Real.sqrt ((X:ℝ)*D)/(l:ℝ) := by
  classical
  rw [← Finset.sum_filter,multiples_range_image D l hl,Finset.sum_image]
  · have hh (j : ℕ) : amplitude S X (l*(j+1)-1+1) =
        (S*Real.sqrt ((X:ℝ)/(l:ℝ)))*((1:ℝ)/Real.sqrt ((j:ℝ)+1)) := by
      have hj : 0 < l*(j+1) := by positivity
      rw [show l*(j+1)-1+1=l*(j+1) by omega]
      unfold amplitude
      push_cast
      rw [← div_div,Real.sqrt_div (by positivity : 0 ≤ (X:ℝ)/(l:ℝ))]
      ring
    simp_rw [hh,← Finset.mul_sum]
    have hJ : Real.sqrt ((D/l:ℕ):ℝ) ≤ Real.sqrt ((D:ℝ)/(l:ℝ)) :=
      Real.sqrt_le_sqrt Nat.cast_div_le
    have hX : 0 ≤ S*Real.sqrt ((X:ℝ)/(l:ℝ)) := by positivity
    refine (mul_le_mul_of_nonneg_left (sum_inverse_sqrt_le (D/l)) hX).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ (by norm_num)) hX).trans_eq ?_
    have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
    have hR : Real.sqrt ((X:ℝ)/(l:ℝ)) * Real.sqrt ((D:ℝ)/(l:ℝ)) =
        Real.sqrt ((X:ℝ)*(D:ℝ))/(l:ℝ) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ (X:ℝ)/(l:ℝ)),
        show (X:ℝ)/(l:ℝ)*((D:ℝ)/(l:ℝ)) = ((X:ℝ)*D)/(l:ℝ)^2 by field_simp <;> ring,
        Real.sqrt_div (by positivity),Real.sqrt_sq hl'.le]
    calc
      _ = 2*S*(Real.sqrt ((X:ℝ)/(l:ℝ))*Real.sqrt ((D:ℝ)/(l:ℝ))) := by ring
      _ = _ := by rw [hR]; ring
  · intro a ha b hb hab
    have hA : 0 < l*(a+1) := by positivity
    have hB : 0 < l*(b+1) := by positivity
    change l*(a+1)-1 = l*(b+1)-1 at hab
    have he : l*(a+1) = l*(b+1) := by omega
    have he' := Nat.eq_of_mul_eq_mul_left hl he
    omega

#print axioms two_pow_primeFactors_card_le
#print axioms residual_sqrt_bound
#print axioms sum_inverse_sqrt_le
#print axioms sum_amplitude_multiples_le

end
end GreavesGuard
