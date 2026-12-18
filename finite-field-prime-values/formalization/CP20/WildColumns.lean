import CP20.PairMoments

/-!
# Wild two-point columns from the two actual root equations
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Roots
open CP20.Disc (kernel)
variable {K : Type} [NormedField K] {s k : ℕ} {x y c : K} {a : ℕ → K} {l : List K}

def wildColumn (s k : ℕ) (x y : K) :=
  (x*y)^s * (∑ i ∈ range k, (x^2)^i*(y^2)^(k-1-i))^(s+1)

def index (s i : ℕ) := 2*(s+1)*i+s
def pivot (s k : ℕ) := (s+1)*k-1

variable [CharP K 2]

theorem wild_secant (hx : HasSum (fun k => a k*x^(2*k)) (c*x))
    (hy : HasSum (fun k => a k*y^(2*k)) (c*y)) (hxy : x ≠ y) :
    HasSum (fun k => a k*∑ i ∈ range k, (x^2)^i*(y^2)^(k-1-i)) (c/(x+y)) := by
  have hn := add_ne_zero_of_ne hxy
  have hh := (hx.add hy).div_const ((x+y)^2)
  rw [← mul_add,sq,mul_div_mul_right _ _ hn] at hh
  apply hh.congr_fun
  intro k
  rw [← mul_add,← sq,eq_div_iff (pow_ne_zero 2 hn),mul_assoc,CharTwo.add_sq,← CharTwo.sub_eq_add,
    geom_sum₂_mul,pow_mul,pow_mul,CharTwo.sub_eq_add]

theorem wild_column_sum (hs : s ≤ 1)
    (hx : HasSum (fun k => a k*x^(2*k)) (c*x))
    (hy : HasSum (fun k => a k*y^(2*k)) (c*y)) (hxy : x ≠ y) :
    HasSum (fun k => (a k)^(s+1)*wildColumn s k x y) (c^(s+1)*kernel s x y) := by
  have hh := wild_secant hx hy hxy
  interval_cases s
  · simpa only [wildColumn,kernel,pow_zero,one_mul,zero_add,pow_one,mul_one_div] using hh
  have he := (hh.map (frobenius K 2) (show Continuous (fun z : K => z^2)
    from continuous_id.pow 2)).mul_left (x*y)
  simp only [Function.comp_def,frobenius_def,mul_pow,div_pow] at he
  simp only [wildColumn,kernel,pow_one]
  rw [← mul_div_assoc,mul_comm (c^(1+1)) (x*y),mul_div_assoc]
  apply he.congr_fun
  intro k
  rw [mul_left_comm]

theorem wild_pairs_sum (hs : s ≤ 1) (hl : l.Nodup)
    (h : ∀ x ∈ l, HasSum (fun k => a k*x^(2*k)) (c*x)) :
    HasSum (fun k => (a k)^(s+1)*pairs (wildColumn s k) l) (c^(s+1)*pairs (kernel s) l) := by
  simp_rw [← pairs_scale]
  apply Disc.hasSum_pairs hl
  intro x hx y hy hxy
  exact wild_column_sum hs (h _ hx) (h _ hy) hxy

theorem expanded_column (hs : s ≤ 1) (k : ℕ) (x y : K) :
    wildColumn s k x y =
      ∑ i ∈ range k, x^(index s i)*y^(index s (k-1-i)) := by
  have he (f : ℕ → K) : (∑ i ∈ range k, f i)^(s+1) = ∑ i ∈ range k, (f i)^(s+1) := by
    interval_cases s
    · simp
    exact map_sum (frobenius K 2) f _
  rw [wildColumn,he,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    ← pow_add,← pow_add]
  unfold index
  ring_nf

end CP20.Tate
