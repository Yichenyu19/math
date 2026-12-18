import CP20.ChartSeries

/-!
# Substituting a strict contraction into arbitrary integral formal series
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist Filter Topology
namespace CP20.Tate
variable {K T : Type} [NormedField K] {A W : PowerSeries K} {r : ℝ}

def inside (A W : PowerSeries K) :=
  PowerSeries.mk (fun n => ∑' j : ℕ, coeff j A * coeff n (W^j))

def insidePart (A W : PowerSeries K) (k : ℕ) :=
  ∑ j ∈ range k, C (coeff j A) * W^j

variable [IsUltrametricDist K]

theorem Fades.pow (hw : Fades W) (k : ℕ) : Fades (W^k) := by
  induction k with
  | zero => rw [pow_zero,← Polynomial.coe_one];exact fades_poly _
  | succ k ih => rw [pow_succ];exact ih.mul hw

theorem inside_coeff_bound (ha : Cap A 1) (hw : Cap W r) (n j : ℕ) :
    ‖coeff j A * coeff n (W^j)‖ ≤ r^j := by
  rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans (hw.pow _ _)

variable [CompleteSpace K]

theorem inside_sum (ha : Cap A 1) (hw : Cap W r) (hr : r < 1) (n : ℕ) :
    HasSum (fun j : ℕ => coeff j A * coeff n (W^j)) (coeff n (inside A W)) := by
  rw [inside,coeff_mk]
  apply Summable.hasSum
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm (inside_coeff_bound ha hw n)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hw.nonneg hr)

theorem inside_cap (ha : Cap A 1) (hw : Cap W r) (hr : r < 1) : Cap (inside A W) 1 :=
  fun n => Disc.norm_hasSum (inside_sum ha hw hr n) zero_le_one
    (fun j => (inside_coeff_bound ha hw n j).trans (pow_le_one₀ hw.nonneg hr.le))

theorem inside_error (ha : Cap A 1) (hw : Cap W r) (hr : r < 1) (k : ℕ) :
    Cap (inside A W - insidePart A W k) (r^k) := by
  intro n
  rw [map_sub,insidePart,map_sum]
  simp only [coeff_C_mul]
  apply Disc.norm_hasSum ((hasSum_nat_add_iff'
    (f:=fun j : ℕ => coeff j A * coeff n (W^j)) (g:=coeff n (inside A W)) k).mpr
      (inside_sum ha hw hr n)) (pow_nonneg hw.nonneg _)
  intro j
  exact (inside_coeff_bound ha hw n _).trans
    (pow_le_pow_of_le_one hw.nonneg hr.le (Nat.le_add_left _ _))

theorem inside_tail {B : T → PowerSeries K} (hb : ∀ x, Cap (B x) 1)
    (hw : Cap W r) (hr : r < 1) (hf : Fades W) :
    UniformTail (fun x => inside (B x) W) := by
  intro ε hε
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε hr
  have ht : UniformTail (fun x => insidePart (B x) W k) := by
    apply UniformTail.sum (s:=range k) (f:=fun j x => C (coeff j (B x)) * W^j)
    intro j _
    have ht' : UniformTail (fun x => C (coeff j (B x))) := by
      intro e he
      refine ⟨1,?_⟩
      intro x i hi
      change ‖coeff i (C (coeff j (B x)))‖ ≤ e
      rw [coeff_C,ite_eq_right (by omega),norm_zero];exact he.le
    exact ht'.mul ((hf.pow j).uniform_const _) (fun x => (Cap.C _).mono (hb x _))
      (fun _ => (hw.pow j).mono (pow_le_one₀ hw.nonneg hr.le))
  obtain ⟨N,hN⟩ := ht ε hε
  refine ⟨N,?_⟩
  intro x n hn
  have h := inside_error (hb x) hw hr k n
  rw [map_sub] at h
  change ‖coeff n (inside (B x) W)‖ ≤ ε
  rw [← sub_add_cancel (coeff n (inside (B x) W)) (coeff n (insidePart (B x) W k))]
  exact (norm_add_le_max _ _).trans (max_le (h.trans hk.le) (hN x n hn))

theorem inside_fades (ha : Cap A 1) (hw : Cap W r) (hr : r < 1) (hf : Fades W) :
    Fades (inside A W) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := inside_tail (fun _ : Unit => ha) hw hr hf (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [dist_zero_right]
  exact (hN () n hn).trans_lt (half_lt_self hε)

end CP20.Tate
