import CP20.Inside

/-!
# Exact disc evaluation and parameter analyticity of contracted substitution
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist Filter Topology
namespace CP20.Tate
variable {K T : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {A W : PowerSeries K} {r : ℝ} {x : K}

theorem Fades.pow_value (hf : Fades W) (hx : ‖x‖ ≤ 1) (k : ℕ) :
    value (W^k) x = (value W x)^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,← Polynomial.coe_one,value_poly _ hx,Polynomial.eval_one]
  | succ k ih => rw [pow_succ,(hf.pow _).mul_value hf hx,ih,pow_succ]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem Fades.finsum {ι : Type} {s : Finset ι} {f : ι → PowerSeries K}
    (h : ∀ i ∈ s, Fades (f i)) : Fades (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact fades_zero K
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem insidePart_value (A : PowerSeries K) (hf : Fades W) (hx : ‖x‖ ≤ 1) (k : ℕ) :
    value (insidePart A W k) x = ∑ j ∈ range k, coeff j A * value W x ^ j := by
  have hh (j) : Fades (C (coeff j A) * W^j) := by
    rw [← Polynomial.coe_C];exact (fades_poly _).mul (hf.pow _)
  rw [insidePart,Fades.sum_value (fun j _ => hh j) hx]
  simp only [value_C_mul,hf.pow_value hx]

theorem inside_value (ha : Cap A 1) (hw : Cap W r) (hr : r < 1) (hf : Fades W)
    (hx : ‖x‖ ≤ 1) :
    value (inside A W) x = value A (value W x) := by
  have hs : HasSum (fun n => coeff n A * (value W x)^n) (value A (value W x)) := by
    apply Summable.hasSum
    simpa only [mul_one,one_pow] using (ha.rescale_sum
      ((hf.value_bound hw hx).trans_lt hr) (show ‖(1:K)‖ ≤ 1 from norm_one.le)).summable
  apply tendsto_nhds_unique _ hs.tendsto_sum_nat
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hε hr
  filter_upwards [eventually_ge_atTop N] with k hk
  have hp : Fades (insidePart A W k) := by
    apply Fades.finsum
    intro j _
    rw [← Polynomial.coe_C];exact (fades_poly _).mul (hf.pow _)
  have h := (inside_fades ha hw hr hf).near hp (inside_error ha hw hr k) hx
  rw [dist_comm,dist_eq_norm,← insidePart_value _ hf hx]
  exact lt_of_le_of_lt h ((pow_le_pow_of_le_one hw.nonneg hr.le hk).trans_lt hN)

theorem UniformRing.Series.inside {R : UniformRing T K} {B : T → PowerSeries K}
    (h : R.Series B) (hb : ∀ x, Cap (B x) 1) (hw : Cap W r) (hr : r < 1) :
    R.Series (fun x => Tate.inside (B x) W) := by
  intro n
  let f := fun j x => coeff j (B x)*coeff n (W^j)
  have hm (j) : R.Mem (f j) := R.mul (h j)
    (R.constant _ ((hw.pow j n).trans (pow_le_one₀ hw.nonneg hr.le)))
  refine UniformRing.summed hm (fun x => inside_sum (hb x) hw hr n) ?_
  intro ε hε
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hε hr
  exact ⟨N,fun x j hj => (inside_coeff_bound (hb x) hw n j).trans
    ((pow_le_pow_of_le_one hw.nonneg hr.le hj).trans hN.le)⟩

end CP20.Tate
