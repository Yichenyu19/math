import CP20.MergeUniform
import CP20.AnalyticSignLift

/-!
# Positive analytic section on any closed parameter polydisc in the merged ranges
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
variable {K ι σ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {A : (σ → integers K) → ℕ → PowerSeries K} {Y : ι → PowerSeries K}
variable {H : Finset ι} {m : ℕ} {a : PowerSeries K} {g δ : K}

theorem merged_polydisc (hA : ∀ k ≤ m, ∀ n, IntegralAnalytic (fun x => coeff n (A x k)))
    (hb : ∀ x, ∀ k ≤ m, Cap (A x k) 1) (ht : ∀ x, A x m = a) (ha : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 2 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1)
    (hp : MergePermitted Y H δ g) :
    IntegralAnalytic (fun x => normalizeSign (mergedOrder (A x) Y H m δ g)) := by
  let R := analyticRing (id : (σ → integers K) → σ → integers K)
  have hu (k) (hk : k ≤ m) : R.Series (fun x => A x k) := fun n =>
    analytic_iff.mp (hA k hk n)
  let Z := fun x => mergedOrder (A x) Y H m δ g
  have hs : PolyApprox id (fun x => g^2*(Z x^2+Z x)) :=
    scaled_merged_order hu hb ht ha hy hc hm hg hg' hδ
  obtain ⟨r,hr,hr',hl⟩ := order_uniform hy hc hm he hg hg' hδ hp
  have hv (x) : ‖Z x^2+Z x‖ ≤ r := hl (A x) (hb x) (by rw [ht,ha])
  have hh : R.Mem (fun x => Z x^2+Z x) :=
    hs.cancel_scalar (pow_ne_zero _ (norm_pos_iff.mp hg)) (fun x => (hv x).trans hr'.le)
  exact analytic_iff.mpr (R.normalize hh hr hr' hv)

theorem paper_merged_section (hA : ∀ k ≤ m, ∀ n, IntegralAnalytic (fun x => coeff n (A x k)))
    (hb : ∀ x, ∀ k ≤ m, Cap (A x k) 1) (ht : ∀ x, A x m = a) (ha : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 2 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1)
    (hp : MergePermitted Y H δ g) :
    ∃ F : MvPowerSeries σ K,
      Represents F (fun x => normalizeSign (mergedOrder (A x) Y H m δ g)) ∧
      ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ (∀ n, ‖F n‖ ≤ r) ∧
        ∀ x : σ → integers K,
          let Z := mergedOrder (A x) Y H m δ g
          let y := normalizeSign Z
          ‖y‖ ≤ r ∧ y^2+y = Z^2+Z ∧ (y = Z ↔ ‖Z‖ < 1) := by
  obtain ⟨F,hF⟩ := merged_polydisc hA hb ht ha hy hc hm he hg hg' hδ hp
  obtain ⟨r,hr,hr',hl⟩ := order_uniform hy hc hm he hg hg' hδ hp
  have h (x) : ‖normalizeSign (mergedOrder (A x) Y H m δ g)‖ ≤ r := by
    have hh := hl (A x) (hb x) (by rw [ht,ha])
    rw [normalize_norm (hh.trans_lt hr')];exact hh
  refine ⟨F,hF,r,hr,hr',hF.gauss h,?_⟩
  intro x
  refine ⟨h x,normalize_eq _,?_⟩
  constructor
  · intro heq
    exact heq ▸ ((h x).trans_lt hr')
  intro h'
  exact ite_eq_left h'

end CP20.Tate
