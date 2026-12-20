import CP20.PolydiscAnalytic

/-!
# Arbitrary finite affine coefficient deformations on the closed unit polydisc
-/
noncomputable section
open PowerSeries IsUltrametricDist Filter Topology Finset
namespace CP20.Tate
variable {K σ : Type} [NormedField K] [IsUltrametricDist K] [Fintype σ]
variable {A : PowerSeries K} {E : σ → PowerSeries K} {d : ℕ} {η b : ℝ}

def deform (A : PowerSeries K) (E : σ → PowerSeries K) (x : σ → integers K) :=
  A + ∑ i, C (x i:K)*E i

structure Directions (E : σ → PowerSeries K) (d : ℕ) (η : ℝ) : Prop where
  bounded : ∀ i, Cap (E i) 1
  small : ∀ i n, d ≤ n → ‖coeff n (E i)‖ ≤ η
  fades : ∀ i, Fades (E i)

theorem deform_coeff (A : PowerSeries K) (E : σ → PowerSeries K) (x : σ → integers K) (n : ℕ) :
    coeff n (deform A E x) = coeff n A + ∑ i, (x i:K)*coeff n (E i) := by
  simp only [deform,map_add,map_sum,coeff_C_mul]

theorem deform_sum (x : σ → integers K) (n : ℕ) (hb : 0 ≤ b)
    (h : ∀ i, ‖coeff n (E i)‖ ≤ b) :
    ‖∑ i, (x i:K)*coeff n (E i)‖ ≤ b := by
  apply norm_sum_le_of_forall_le_of_nonneg hb
  intro i _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (x i).property).trans (h i)

theorem deform_size (x : σ → integers K) (n : ℕ)
    (h : ‖coeff n A‖ ≤ b) (h' : ∀ i, ‖coeff n (E i)‖ ≤ b) :
    ‖coeff n (deform A E x)‖ ≤ b := by
  rw [deform_coeff]
  exact (norm_add_le_max _ _).trans (max_le h (deform_sum x _ ((norm_nonneg _).trans h) h'))

theorem Directions.top (h : Directions E d η) (hη : 0 ≤ η)
    (A : PowerSeries K) (x : σ → integers K) :
    Near η (coeff d (deform A E x)) (coeff d A) := by
  rw [Near,deform_coeff,add_sub_cancel_left]
  exact deform_sum _ _ hη (fun i => h.small _ _ le_rfl)

theorem Directions.tail (h : Directions E d η) (hf : Fades A) : UniformTail (deform A E) := by
  intro ε hε
  have h1 := hf.norm.eventually_lt_const (show ‖(0:K)‖ < ε by rwa [norm_zero])
  have h2 : ∀ᶠ n in atTop, ∀ i, ‖coeff n (E i)‖ < ε := by
    rw [Filter.eventually_all]
    intro i
    exact (h.fades i).norm.eventually_lt_const (show ‖(0:K)‖ < ε by rwa [norm_zero])
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h1.and h2)
  exact ⟨N,fun x n hn => deform_size x n (hN n hn).1.le (fun i => ((hN n hn).2 i).le)⟩

theorem Directions.shape (h : Directions E d η) (ha : Shape A d η)
    (x : σ → integers K) : Shape (deform A E x) d η where
  bounded := fun n => deform_size x _ (ha.bounded _) (fun i => h.bounded i _)
  top := by
    have hh := (deform_sum x d ha.nonneg (fun i => h.small i _ le_rfl)).trans_lt ha.small
    rw [deform_coeff,norm_add_eq_max_of_norm_ne_norm (ha.top.trans_ne hh.ne.symm),ha.top,
      max_eq_left hh.le]
  high := fun n hn => deform_size x n (ha.high _ hn) (fun i => h.small i _ hn.le)
  vanish := by
    rw [Fades,Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := h.tail ha.vanish _ (half_pos hε)
    exact ⟨N,fun n hn => by rw [dist_zero_right];exact (hN x n hn).trans_lt (half_lt_self hε)⟩
  small := ha.small
  nonneg := ha.nonneg

theorem Directions.coefficients (h : Directions E d η) (ha : Shape A d η) (n : ℕ) :
    PolyApprox id (fun x => coeff n (deform A E x)) := by
  let R := analyticRing (K:=K) (σ:=σ) id
  simp only [deform_coeff]
  apply R.add (R.constant _ (ha.bounded n))
  refine R.sum (u:=fun i x => (x i:K)*coeff n (E i)) _ ?_
  intro i _
  exact R.mul (PolyApprox.coordinate id i) (R.constant _ (h.bounded i n))

end CP20.Tate
