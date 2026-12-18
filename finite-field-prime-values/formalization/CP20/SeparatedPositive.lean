import CP20.SeparatedAnalytic

/-!
# A uniform small AS branch in the admissible separated range
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι σ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {Y : ι → PowerSeries K} {H : Finset ι} {m : ℕ} {a : PowerSeries K} {g τ : K}

theorem separated_uniform (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 4 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ < 1)
    (hp : SepPermitted Y H m g τ) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ A : ℕ → PowerSeries K, (∀ k ≤ m, Cap (A k) 1) → ‖coeff 0 (A m)‖ = 1 →
      ∀ l : ι → List K, (∀ i ∈ H, ↑(l i) = separatedRoots g τ A m (Y i)) →
      ‖(∑ i ∈ H, orient (l i))^2+∑ i ∈ H, orient (l i)‖ ≤ r := by
  obtain ⟨hv,hp⟩ := hp
  rcases hp with h0 | ⟨i,hi,hb⟩
  · subst H
    exact ⟨0,le_rfl,zero_lt_one,fun _ _ _ _ _ => by simp⟩
  let r := max ‖g‖ ‖τ‖
  let b := ‖g‖⁻¹ * ‖τ‖^(expQ (jump m i))
  have hr : r^2 < 1 := pow_lt_one₀ (le_max_of_le_left hg.le) (max_lt hg' hτ) (by decide)
  have hb' : b < 1 := by unfold b;rw [inv_mul_lt_iff₀ hg,mul_one];exact hb
  refine ⟨max (r^2) b,le_max_of_le_left (sq_nonneg _),max_lt hr hb',?_⟩
  intro A hA ht l hl
  have hx := ((paper_separated_sign hA ht hy hc hm he hg hg' hτ).2.2 l hl).1
  rw [admissible_statistic hc hv] at hx
  apply Near.bound hx (le_max_left _ _)
  rw [norm_mul,norm_inv]
  exact le_max_of_le_right (mul_le_mul_of_nonneg_left
    (cluster_jump (head_peak hA ht hm) (by omega) hy hc hτ hi).1 (inv_nonneg.mpr hg.le))

theorem separated_polydisc {A : (σ → integers K) → ℕ → PowerSeries K}
    (hA : ∀ k ≤ m, ∀ n, IntegralAnalytic (fun x => coeff n (A x k)))
    (hb : ∀ x, ∀ k ≤ m, Cap (A x k) 1) (ht : ∀ x, A x m = a) (ha : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 4 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ < 1)
    (hp : SepPermitted Y H m g τ) :
    IntegralAnalytic (fun x => normalizeSign (separatedOrder (A x) Y H m g τ)) := by
  let R := analyticRing (id : (σ → integers K) → σ → integers K)
  have hu (k) (hk : k ≤ m) : R.Series (fun x => A x k) := fun n =>
    analytic_iff.mp (hA k hk n)
  let Z := fun x => separatedOrder (A x) Y H m g τ
  have hs : PolyApprox id (fun x => g^2*(Z x^2+Z x)) :=
    scaled_separated_order hu hb ht ha hy hc hm hg hg' hτ
  obtain ⟨r,hr,hr',hl⟩ := separated_uniform hy hc hm he hg hg' hτ hp
  have hv (x) : ‖Z x^2+Z x‖ ≤ r :=
    hl (A x) (hb x) (by rw [ht,ha]) (fun i => wildList (separatedSeries g τ (A x) m (Y i)) g m)
      (fun _ _ => rfl)
  have hh : R.Mem (fun x => Z x^2+Z x) :=
    hs.cancel_scalar (pow_ne_zero _ (norm_pos_iff.mp hg)) (fun x => (hv x).trans hr'.le)
  exact analytic_iff.mpr (R.normalize hh hr hr' hv)

end CP20.Tate
