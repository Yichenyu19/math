import CP20.WildColumnError

/-!
# Identifying the characteristic-two main terms as derivative traces
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Roots
variable {K : Type} [NormedField K] {s : ℕ} {x : K} {A : PowerSeries K} {t : List K}

def derivTraceTerm (A : PowerSeries K) (s : ℕ) (x : K) :=
  x^s * (value (derivative A) x)^(s+1)

def traceList (A : PowerSeries K) (s : ℕ) (t : List K) := (t.map (derivTraceTerm A s)).sum

variable [CharP K 2] [IsUltrametricDist K] [CompleteSpace K]

theorem Fades.trace_point (ha : Fades A) (hs : s ≤ 1) (hx : ‖x‖ ≤ 1) :
    HasSum (fun k => (coeff k A)^(s+1)*(if 2 ∣ k then 0 else x^(pivot s k)))
      (derivTraceTerm A s x) := by
  have h := ha.deriv.sum hx
  have hp : HasSum (fun n => (coeff n (derivative A)*x^n)^(s+1)) ((value (derivative A) x)^(s+1)) := by
    interval_cases s
    · simpa
    exact h.map (frobenius K 2) (show Continuous (fun z : K => z^2) from continuous_id.pow 2)
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,ite_eq_left (dvd_zero 2),mul_zero,sub_zero]
  apply (hp.mul_left (x^s)).congr_fun
  intro n
  rw [coeff_derivative,← Nat.cast_succ]
  split
  next h0 =>
    rw [(CharP.cast_eq_zero_iff K 2 _).mpr h0,mul_zero,mul_zero,zero_mul,zero_pow (by omega),mul_zero]
  next h0 =>
    have he : (↑(n+1):K) = 1 := by
      obtain ⟨r,hr⟩ : ∃ r, n+1 = 2*r+1 := ⟨n/2,by omega⟩
      rw [hr,Nat.cast_add,(CharP.cast_eq_zero_iff K 2 _).mpr (dvd_mul_right _ _),Nat.cast_one,zero_add]
    have hj : s+n*(s+1) = pivot s (n+1) := by unfold pivot;interval_cases s <;> omega
    rw [he,mul_one,mul_pow,mul_left_comm,← pow_mul,← pow_add,hj]

theorem Fades.trace_list (ha : Fades A) (hs : s ≤ 1) (ht : ∀ x ∈ t, ‖x‖ ≤ 1) :
    HasSum (fun k => (coeff k A)^(s+1)*mainColumn t s k) (traceList A s t) := by
  induction t with
  | nil => simp [mainColumn,ps,traceList]
  | cons x t ih =>
    simp only [List.forall_mem_cons] at ht
    rw [traceList,List.map_cons,List.sum_cons]
    apply ((ha.trace_point hs ht.1).add (ih ht.2)).congr_fun
    intro k
    by_cases hk : 2 ∣ k <;> simp [mainColumn,ps,hk,mul_add]

end CP20.Tate
