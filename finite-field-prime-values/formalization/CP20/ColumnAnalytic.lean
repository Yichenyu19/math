import CP20.MomentAnalytic

/-!
# Scaled Artin–Schreier function on wild root lists as a uniform limit
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
namespace CP20.Tate
open CP20.Roots CP20.Wild
variable {K T : Type} [NormedField K] [IsUltrametricDist K]
variable {A : T → PowerSeries K} {l : T → List K} {R : UniformRing T K} {c : K} {d : ℕ}

theorem pairs_bound {l : List K} {k : K → K → K}
    (h : ∀ x ∈ l, ∀ y ∈ l, ‖k x y‖ ≤ 1) : ‖pairs k l‖ ≤ 1 := by
  induction l with
  | nil => simp [pairs]
  | cons z l ih =>
    simp only [pairs]
    exact (norm_add_le_max _ _).trans (max_le
      (list_bound zero_le_one (fun y hy => h z (by simp) y (List.mem_cons_of_mem _ hy)))
      (ih (fun x hx y hy => h _ (List.mem_cons_of_mem _ hx) _ (List.mem_cons_of_mem _ hy))))

theorem wild_column_bound {l : List K} (h : ∀ x ∈ l, ‖x‖ ≤ 1) (k : ℕ) :
    ‖pairs (wildColumn 1 k) l‖ ≤ 1 := by
  apply pairs_bound
  intro x hx y hy
  rw [wildColumn,pow_one]
  refine unit_product (unit_product (h _ hx) (h _ hy)) (disc_square ?_)
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  apply unit_product
  · rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (disc_square (h _ hx))
  rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (disc_square (h _ hy))

variable [CharP K 2]

omit [IsUltrametricDist K] in
theorem scaled_pairs_series {A : PowerSeries K} {l : List K} (hn : l.Nodup)
    (hr : ∀ z ∈ l, HasSum (fun k => coeff k A*z^(2*k)) (c*z)) :
    HasSum (fun k => (coeff k A)^2 * pairs (wildColumn 1 k) l) (c^2*(orient l^2+orient l)) := by
  have hh := wild_pairs_sum (a:=fun k => coeff k A) (c:=c) (s:=1) le_rfl hn hr
  have hk : Disc.kernel (K:=K) 1 = (fun z y => z*y/(z+y)^2) := by
    funext z y;rw [Disc.kernel,pow_one]
  rw [hk] at hh
  rw [orient_as _ hn,berlekamp]
  exact hh

omit [CharP K 2] in
theorem UniformRing.summed {f : ℕ → T → K} {g : T → K}
    (hm : ∀ k, R.Mem (f k)) (hs : ∀ x, HasSum (fun k => f k x) (g x))
    (hb : ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ x k, N ≤ k → ‖f k x‖ ≤ ε) : R.Mem g := by
  apply R.limit
  intro ε hε
  obtain ⟨N,hN⟩ := hb ε hε
  refine ⟨fun x => ∑ i ∈ range N, f i x,R.sum (u:=f) (range N) (fun i _ => hm i),?_⟩
  intro x
  have hx : HasSum (fun j => f (j+N) x) (g x - ∑ i ∈ range N, f i x) :=
    (hasSum_nat_add_iff' (f:=fun k => f k x) (g:=g x) N).mpr (hs x)
  have hu : ∀ j, ‖f (j+N) x‖ ≤ ε := fun j => hN x _ (Nat.le_add_left _ _)
  exact Disc.norm_hasSum hx hε.le hu


variable [IsAlgClosed K]

theorem UniformRing.Series.scaled_lists (ha : R.Series A) (hf : UniformTail A)
    (hi : ∀ x, Cap (A x) 1) (hl : R.Series (fun x => revProd (l x)))
    (hd : ∀ x, (l x).length = d) (hn : ∀ x, (l x).Nodup)
    (hr : ∀ x, ∀ z ∈ l x, ‖z‖ ≤ 1 ∧ HasSum (fun k => coeff k (A x)*z^(2*k)) (c*z)) :
    R.Mem (fun x => c^2*(orient (l x)^2+orient (l x))) := by
  let w := fun k x => (coeff k (A x))^2 * pairs (wildColumn 1 k) (l x)
  have hw (k) : R.Mem (w k) :=
    R.mul (UniformRing.pow_mem (ha k) 2) (UniformRing.pair_column hl hd k)
  refine UniformRing.summed hw (fun x =>
    scaled_pairs_series (c:=c) (A:=A x) (hn x) (fun z hz => (hr x z hz).2)) ?_
  intro ε hε
  obtain ⟨N,hN⟩ := hf ε hε
  refine ⟨N,?_⟩
  intro x j hj
  unfold w
  rw [norm_mul,norm_pow,sq]
  exact ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (wild_column_bound (fun z hz => (hr x z hz).1) _)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hi x _))).trans (hN _ _ (by omega))

end CP20.Tate
