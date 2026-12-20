import CP20.DiscContinuity
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Coefficientwise Gauss bounds for restricted series

The bound is used directly throughout, without manipulating conditionally
complete suprema or identifying the Gauss norm with pointwise evaluation.
-/
noncomputable section
open IsUltrametricDist PowerSeries Filter Topology Finset
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] {A B : PowerSeries K} {b c : ℝ}

def Cap (A : PowerSeries K) (b : ℝ) : Prop := ∀ n, ‖coeff n A‖ ≤ b
def Fades (A : PowerSeries K) : Prop := Tendsto (fun n => coeff n A) atTop (𝓝 0)

theorem Cap.nonneg (ha : Cap A b) : 0 ≤ b := (norm_nonneg _).trans (ha 0)

theorem Cap.mono (ha : Cap A b) (h : b ≤ c) : Cap A c := fun i => (ha i).trans h

theorem Cap.neg (ha : Cap A b) : Cap (-A) b := by
  intro i
  rw [map_neg,norm_neg]
  exact ha i

theorem Cap.C (x : K) : Cap (PowerSeries.C x) ‖x‖ := by
  intro i
  rw [coeff_C]
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

theorem Cap.one : Cap (1 : PowerSeries K) 1 := by
  simpa using Cap.C (1:K)

theorem Cap.zero (hb : 0 ≤ b) : Cap (0 : PowerSeries K) b := by
  simpa using (Cap.C (0:K)).mono ((norm_zero).le.trans hb)

theorem cap_of_trunc (ha : Cap A b) (N : ℕ) : Cap (↑(trunc N A) : PowerSeries K) b := by
  intro i
  rw [Polynomial.coeff_coe,coeff_trunc]
  split
  · exact ha i
  rw [norm_zero]
  exact ha.nonneg

theorem Fades.restricted (ha : Fades A) : IsRestricted 1 A := by
  rw [isRestricted_iff']
  simpa using ha.norm

theorem fades_of_restricted (ha : IsRestricted 1 A) : Fades A := by
  rw [isRestricted_iff'] at ha
  rw [Fades,tendsto_zero_iff_norm_tendsto_zero]
  simpa using ha

theorem fades_poly (F : K[X]) : Fades (F : PowerSeries K) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop F.natDegree] with n hn
  rw [Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt hn]

theorem Fades.sub (ha : Fades A) (hb : Fades B) : Fades (A-B) := by
  unfold Fades at *
  simpa only [map_sub,sub_zero] using ha.sub hb

variable [IsUltrametricDist K]

theorem minus_bound (x y : K) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max x (-y)).trans_eq (by rw [norm_neg])

theorem Cap.add (ha : Cap A b) (hb : Cap B c) : Cap (A+B) (max b c) := by
  intro i
  rw [map_add]
  exact (norm_add_le_max _ _).trans (max_le_max (ha i) (hb i))

theorem Cap.sub (ha : Cap A b) (hb : Cap B c) : Cap (A-B) (max b c) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem Cap.mul (ha : Cap A b) (hb : Cap B c) : Cap (A*B) (b*c) := by
  intro i
  rw [coeff_mul]
  apply norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha.nonneg hb.nonneg)
  intro j _
  rw [norm_mul]
  exact mul_le_mul (ha _) (hb _) (norm_nonneg _) ha.nonneg

theorem Cap.pow (ha : Cap A b) (n : ℕ) : Cap (A^n) (b^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact Cap.one
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul ha

theorem Fades.mul (ha : Fades A) (hb : Fades B) : Fades (A*B) :=
  fades_of_restricted (isRestricted.mul _ ha.restricted hb.restricted)

end CP20.Tate
