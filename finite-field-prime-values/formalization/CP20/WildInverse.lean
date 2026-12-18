import CP20.DiscArtinTest
import CP20.BreakRadii

/-!
# The wild inverse series and the preferred small Artin–Schreier root
-/
noncomputable section
open Filter Topology IsUltrametricDist
namespace CP20.Wild
variable {K : Type} [NormedField K] {τ x y z : K}

def eTerm (τ x : K) (j : ℕ) := τ^(expQ j)*x^(2^j)
def E (τ x : K) := ∑' j, eTerm τ x j

theorem eTerm_zero (τ x : K) : eTerm τ x 0 = τ*x := by
  rw [eTerm,show expQ 0 = 1 from rfl,pow_zero,pow_one,pow_one]

theorem eTerm_step (τ x : K) (j : ℕ) : eTerm τ x (j+1) = τ*(eTerm τ x j)^2 := by
  have he : expQ (j+1) = 2*expQ j+1 := by
    unfold expQ
    rw [pow_succ' 2 (j+1)]
    have := Nat.two_pow_pos (j+1)
    omega
  rw [eTerm,eTerm,he,pow_succ' τ,mul_pow,pow_succ 2 j,mul_comm 2 (expQ j),pow_mul,pow_mul,mul_assoc]

theorem eTerm_factor (τ x : K) (j : ℕ) :
    eTerm τ x j = (τ*x)*(τ^2*x)^(2^j-1) := by
  rw [eTerm,mul_pow,← pow_mul,mul_mul_mul_comm τ x,← pow_succ',← pow_succ']
  have he : expQ j = 2*(2^j-1)+1 := by
    unfold expQ
    rw [pow_succ']
    have := Nat.two_pow_pos j
    omega
  rw [he,Nat.sub_add_cancel (Nat.two_pow_pos _)]

variable [IsUltrametricDist K] [CompleteSpace K]

theorem E_sum (ht : ‖τ^2*x‖ < 1) : HasSum (eTerm τ x) (E τ x) := by
  apply Summable.hasSum
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht).const_mul ‖τ*x‖
  rw [mul_zero] at hh
  apply squeeze_zero_norm _ hh
  intro j
  rw [eTerm_factor,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) ht.le
    (show j ≤ 2^j-1 by have := Nat.lt_two_pow_self (n:=j);omega)) (norm_nonneg _)

theorem E_bound (ht : ‖τ^2*x‖ < 1) : ‖E τ x‖ ≤ ‖τ*x‖ := by
  apply Disc.norm_hasSum (E_sum ht) (norm_nonneg _)
  intro j
  rw [eTerm_factor,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht.le)

variable [CharP K 2]

theorem E_equation (ht : ‖τ^2*x‖ < 1) : E τ x = τ*(E τ x)^2 + τ*x := by
  have h := E_sum ht
  have hh := (h.map (frobenius K 2)
    (show Continuous (fun z : K => z^2) from continuous_id.pow 2)).mul_left τ
  have h1 : HasSum (fun j => eTerm τ x (j+1)) (τ*(E τ x)^2) := by
    simpa only [eTerm_step,Function.comp_apply,frobenius_def] using hh
  have h2 := (hasSum_nat_add_iff (f:=eTerm τ x) 1).mp h1
  rw [Finset.sum_range_one,eTerm_zero] at h2
  exact h.unique h2

theorem small_artin (hx : ‖x‖ < 1) : ‖E 1 x‖ < 1 ∧ (E 1 x)^2+E 1 x = x := by
  have ht : ‖(1:K)^2*x‖ < 1 := by simpa
  have hb := E_bound ht
  rw [one_mul] at hb
  refine ⟨hb.trans_lt hx,?_⟩
  have he := E_equation ht
  rw [one_mul,one_mul] at he
  conv_lhs => rhs; rw [he]
  rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]

omit [CompleteSpace K] in
theorem quadratic_inj (ht : ‖τ‖ < 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (he : x+τ*x^2 = y+τ*y^2) : x = y := by
  have h : (x+y)*(1+τ*(x+y)) = 0 := by
    rw [show (x+y)*(1+τ*(x+y)) = (x+y)+τ*(x+y)^2 by ring,
      CharTwo.add_sq,mul_add,add_add_add_comm,he,CharTwo.add_self_eq_zero]
  have hu : ‖τ*(x+y)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_add_le_max _ _).trans
      (max_le hx hy))).trans_lt ht
  have hn : 1+τ*(x+y) ≠ 0 := Roots.add_ne_zero_of_ne (fun hh =>
    hu.ne (by rw [← hh,norm_one]))
  exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add];exact (mul_eq_zero.mp h).resolve_right hn)

theorem inverse_chart (ht : ‖τ‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖E τ (z^2)‖ ≤ ‖τ‖ ∧
    ∀ x : K, (‖x‖ ≤ 1 ∧ x+τ*x^2 = z) ↔ x = z+E τ (z^2) := by
  have hz' : ‖z^2‖ ≤ 1 := by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hz
  have hh : ‖τ^2*z^2‖ < 1 := by
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hz').trans_lt ?_
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ht (by decide)
  have hb : ‖E τ (z^2)‖ ≤ ‖τ‖ := (E_bound hh).trans
    (by rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) hz')
  have he : (z+E τ (z^2))+τ*(z+E τ (z^2))^2 = z := by
    rw [CharTwo.add_sq,mul_add,add_comm (τ*z^2),← E_equation hh,add_assoc,
      CharTwo.add_self_eq_zero,add_zero]
  have ha := (norm_add_le_max z (E τ (z^2))).trans (max_le hz (hb.trans ht.le))
  refine ⟨hb,fun x => ⟨fun h => quadratic_inj ht h.1 ha (h.2.trans he.symm),?_⟩⟩
  rintro rfl
  exact ⟨ha,he⟩

end CP20.Wild
