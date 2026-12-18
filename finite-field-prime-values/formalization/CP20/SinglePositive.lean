import CP20.SingleAnalytic

/-!
# All admissible singleton signs have a single convergent small branch
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
open CP20.Disc (theta)
variable {K ι σ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {Y : ι → PowerSeries K} {H : Finset ι} {m : ℕ} {a : PowerSeries K} {g : K}

theorem single_preferred {A : ℕ → PowerSeries K}
    (hA : ∀ k ≤ m, Cap (A k) 1) (ht : ‖coeff 0 (A m)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 4 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1)
    (hp : Vseries Y H = 0) (l : ι → List K) (hl : ∀ i ∈ H, ↑(l i) = singleRoots g A m (Y i)) :
    let Z := ∑ i ∈ H, orient (l i)
    ‖Z^2+Z‖ ≤ ‖g‖^2 ∧ ‖∑ i ∈ H, theta (l i)‖ ≤ ‖g‖ ∧
      ∀ b r : K, ‖b‖ ≤ 1 → r ≠ 0 →
        (‖∑ i ∈ H, orient ((l i).map (fun z => r*(z+b)))‖ < 1 ↔ ‖Z‖ < 1) := by
  have hc' (i) (hi : i ∈ H) : J Y 1 i ≠ 0 :=
    norm_ne_zero_iff.mp ((hc i hi).trans_ne one_ne_zero)
  obtain ⟨hv,_,hd,_⟩ := sheet_admissible hc' hp
  unfold Admissible at hv
  obtain ⟨h1,h2⟩ := (paper_single_sign hA ht hy hc hm he hg hg').2 l hl
  simp only [Near,hd,zero_mul,mul_zero,sub_zero] at h2
  refine ⟨?_,h2,fun b r hb hr => tube_translate (h2.trans_lt hg') hb hr⟩
  simpa [singleStatistic,singleMain,leadingPart,singleRest,hd,hv,hp] using h1

theorem single_polydisc {A : (σ → integers K) → ℕ → PowerSeries K}
    (hA : ∀ k ≤ m, ∀ n, IntegralAnalytic (fun x => coeff n (A x k)))
    (hb : ∀ x, ∀ k ≤ m, Cap (A x k) 1) (ht : ∀ x, A x m = a) (ha : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 4 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1)
    (hp : Vseries Y H = 0) :
    IntegralAnalytic (fun x => normalizeSign (singleOrder (A x) Y H m g)) := by
  let R := analyticRing (id : (σ → integers K) → σ → integers K)
  have hu (k) (hk : k ≤ m) : R.Series (fun x => A x k) := fun n =>
    analytic_iff.mp (hA k hk n)
  let Z := fun x => singleOrder (A x) Y H m g
  have hs : PolyApprox id (fun x => g^2*(Z x^2+Z x)) :=
    scaled_single_order hu hb ht ha hy hc hm hg hg'
  have hv (x) : ‖Z x^2+Z x‖ ≤ ‖g‖^2 :=
    (single_preferred (hb x) (by rw [ht,ha]) hy hc hm he hg hg' hp
      (fun i => wildList (singleSeries (g^2) (A x) m (Y i)) g m) (fun _ _ => rfl)).1
  have hg2 : ‖g‖^2 < 1 := pow_lt_one₀ hg.le hg' (by decide)
  have hh : R.Mem (fun x => Z x^2+Z x) :=
    hs.cancel_scalar (pow_ne_zero _ (norm_pos_iff.mp hg)) (fun x => (hv x).trans hg2.le)
  exact analytic_iff.mpr (R.normalize hh (sq_nonneg _) hg2 hv)

end CP20.Tate
