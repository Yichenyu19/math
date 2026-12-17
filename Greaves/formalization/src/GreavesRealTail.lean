import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
The finite cost of leaving all but a packet's smallest three atoms to
the crude factor two. Work with an ordered list; the analytic theorem
uses the list sorted by the distinct logarithms of the primes.
-/

namespace GreavesRealTail

variable {α : Type*}

def packets : List α → List (List α)
  | [] => [[]]
  | p :: ps => packets ps ++ (packets ps).map (List.cons p)

/-- A packet contributes weight a for its first k atoms and b for
later atoms. If there are fewer than k, it contributes zero. -/
def prefixWeight (a b : α → ℝ) : ℕ → List α → ℝ
  | 0, [] => 1
  | 0, p :: ps => b p * prefixWeight a b 0 ps
  | _ + 1, [] => 0
  | k + 1, p :: ps => a p * prefixWeight a b k ps

def choice (a b : α → ℝ) (k : ℕ) (ps : List α) : ℝ :=
  ((packets ps).map (prefixWeight a b k)).sum

@[simp] theorem choice_zero_nil (a b : α → ℝ) : choice a b 0 [] = 1 := by simp [choice, packets, prefixWeight]

@[simp] theorem choice_succ_nil (a b : α → ℝ) (k : ℕ) :
    choice a b (k + 1) [] = 0 := by simp [choice, packets, prefixWeight]

theorem sum_map_scale (ys : List α) (f : α → ℝ) (r : ℝ) :
    (ys.map (fun y => r * f y)).sum = r * (ys.map f).sum := by
  induction ys with
  | nil => simp
  | cons p ps ih => simp [ih, mul_add]

theorem choice_zero_cons (a b : α → ℝ) (p : α) (ps : List α) :
    choice a b 0 (p :: ps) = (1 + b p) * choice a b 0 ps := by
  simp only [choice, packets, List.map_append, List.sum_append, List.map_map, add_mul, one_mul]
  rw [show (prefixWeight a b 0 ∘ List.cons p) =
    (fun ys => b p * prefixWeight a b 0 ys) from rfl, sum_map_scale]

theorem choice_succ_cons (a b : α → ℝ) (k : ℕ) (p : α) (ps : List α) :
    choice a b (k + 1) (p :: ps) =
    choice a b (k + 1) ps + a p * choice a b k ps := by
  simp only [choice, packets, List.map_append, List.sum_append, List.map_map]
  rw [show (prefixWeight a b (k + 1) ∘ List.cons p) =
    (fun ys => a p * prefixWeight a b k ys) from rfl, sum_map_scale]

theorem prefixWeight_take_drop (a b : α → ℝ) (k : ℕ) (ps : List α) :
    prefixWeight a b k ps =
      if k ≤ ps.length then ((ps.take k).map a).prod * ((ps.drop k).map b).prod
      else 0 := by
  induction ps generalizing k with
  | nil => cases k <;> simp [prefixWeight]
  | cons p ps ih =>
    cases k with
    | zero => simp [prefixWeight, ih]
    | succ k =>
      simp [prefixWeight, ih, mul_ite, mul_assoc]

theorem choice_zero_prod (a b : α → ℝ) (ps : List α) :
    choice a b 0 ps = (ps.map fun p => 1 + b p).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [choice_zero_cons, ih]

theorem choice_zero_nonneg (a b : α → ℝ) (hb : ∀ p, 0 ≤ b p) (ps : List α) :
    0 ≤ choice a b 0 ps := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [choice_zero_cons]
    exact mul_nonneg (by have := hb p; linarith) ih

/-- Running headList sums s1 and s2 contain, respectively, the single
and distinct unordered pair contributions of atoms before ps. -/
def tripleBudget (a b : α → ℝ) : ℝ → ℝ → List α → ℝ
  | _, _, [] => 0
  | s1, s2, p :: ps =>
    a p * s2 * choice a b 0 ps +
    tripleBudget a b (s1 + a p) (s2 + a p * s1) ps

/-- Exact regrouping by the third selected atom, for arbitrary weights. -/
theorem tripleBudget_eq (a b : α → ℝ) (s1 s2 : ℝ) (ps : List α) :
    tripleBudget a b s1 s2 ps =
      choice a b 3 ps + s1 * choice a b 2 ps + s2 * choice a b 1 ps := by
  induction ps generalizing s1 s2 with
  | nil => simp [tripleBudget]
  | cons p ps ih =>
    simp only [tripleBudget, ih]
    rw [show (3 : ℕ) = 2 + 1 from rfl, choice_succ_cons,
      show (2 : ℕ) = 1 + 1 from rfl, choice_succ_cons,
      show (1 : ℕ) = 0 + 1 from rfl, choice_succ_cons]
    ring

/-- Prefix mass and suffix product conditions at each possible third atom. -/
def profile (a b x : α → ℝ) (K₀ K₁ : ℝ) : ℝ → List α → Prop
  | _, [] => True
  | s1, p :: ps =>
      s1 ≤ K₀ * x p ∧ choice a b 0 ps ≤ K₁ / (x p)^2 ∧
      profile a b x K₀ K₁ (s1 + a p) ps

theorem tripleBudget_bound
    (a b x : α → ℝ) (K₀ K₁ : ℝ)
    (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p) (hx : ∀ p, 0 < x p)
    (s1 s2 : ℝ) (ps : List α)
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hq : s2 ≤ s1^2 / 2)
    (hp : profile a b x K₀ K₁ s1 ps) :
    tripleBudget a b s1 s2 ps ≤ (K₀^2 * K₁ / 2) * (ps.map a).sum := by
  induction ps generalizing s1 s2 with
  | nil => simp [tripleBudget]
  | cons p ps ih =>
    rcases hp with ⟨hs, ht, hrest⟩
    have hp0 := ha p
    have hs10 : 0 ≤ s1 + a p := add_nonneg hs1 hp0
    have hm : 0 ≤ a p * s1 := mul_nonneg hp0 hs1
    have hs20 : 0 ≤ s2 + a p * s1 := add_nonneg hs2 hm
    have hq' : s2 + a p * s1 ≤ (s1 + a p)^2 / 2 := by
      nlinarith [sq_nonneg (a p)]
    have htail0 := choice_zero_nonneg a b hb ps
    have hs2' : s2 ≤ K₀^2 * (x p)^2 / 2 := by
      calc
        s2 ≤ s1^2 / 2 := hq
        _ ≤ (K₀*x p)^2 / 2 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hs1 hs 2) (by norm_num)
        _ = _ := by ring
    have hcap : s2 * choice a b 0 ps ≤ K₀^2 * K₁ / 2 := by
      calc
        _ ≤ (K₀^2 * (x p)^2 / 2) * (K₁ / (x p)^2) :=
          mul_le_mul hs2' ht htail0 (by positivity)
        _ = _ := by field_simp [ne_of_gt (hx p)]
    have hhead : a p * s2 * choice a b 0 ps ≤ (K₀^2 * K₁ / 2) * a p := by
      calc
        _ = a p * (s2 * choice a b 0 ps) := mul_assoc _ _ _
        _ ≤ a p * (K₀^2*K₁/2) := mul_le_mul_of_nonneg_left hcap hp0
        _ = _ := mul_comm _ _
    have htail := ih (s1 + a p) (s2 + a p * s1) hs10 hs20 hq' hrest
    simpa [tripleBudget, mul_add, List.map_cons, List.sum_cons] using
      (add_le_add hhead htail)

theorem three_smallest_cost (a b x : α → ℝ) (K₀ K₁ : ℝ)
    (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p) (hx : ∀ p, 0 < x p)
    (ps : List α) (hp : profile a b x K₀ K₁ 0 ps) :
    choice a b 3 ps ≤ (K₀^2 * K₁ / 2) * (ps.map a).sum := by
  have h := tripleBudget_bound a b x K₀ K₁ ha hb hx 0 0 ps
    (by norm_num) (by norm_num) (by norm_num) hp
  simpa [tripleBudget_eq] using h

#print axioms prefixWeight_take_drop
#print axioms tripleBudget_eq
#print axioms three_smallest_cost


theorem choice_exact_zero (a : α → ℝ) (ps : List α) :
    choice a (fun _ => 0) 0 ps = 1 := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [choice_zero_cons, ih]

theorem choice_exact_one (a : α → ℝ) (ps : List α) :
    choice a (fun _ => 0) 1 ps = (ps.map a).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp [choice_succ_cons, ih, choice_exact_zero, add_comm]

theorem choice_exact_two (a : α → ℝ) (ps : List α) :
    choice a (fun _ => 0) 2 ps ≤ ((ps.map a).sum)^2 / 2 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [show (2 : ℕ) = 1 + 1 from rfl, choice_succ_cons, choice_exact_one]
    simp only [List.map_cons, List.sum_cons]
    nlinarith [sq_nonneg (a p)]

theorem sum_map_linear (l : List α) (f g : α → ℝ) :
    (l.map fun p => f p + g p).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_mono (l : List α) (f g : α → ℝ)
    (h : ∀ p ∈ l, f p ≤ g p) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- Sum any pointwise weighted majorants: k<3 exact atoms are charged
their derivative costs, and the large-packet cost is charged at k=3. -/
theorem total_packet_cost
    (a b x : α → ℝ) (K₀ K₁ M₀ M₁ M₂ M₃ : ℝ)
    (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p) (hx : ∀ p, 0 < x p)
    (hK₁ : 0 ≤ K₁) (hm₁ : 0 ≤ M₁) (hm₂ : 0 ≤ M₂) (hm₃ : 0 ≤ M₃)
    (ps : List α)
    (h₀ : 0 ≤ (ps.map a).sum) (hsum : (ps.map a).sum ≤ K₀)
    (hp : profile a b x K₀ K₁ 0 ps)
    (cost : List α → ℝ)
    (hcost : ∀ P ∈ packets ps,
      cost P ≤ M₀ * prefixWeight a (fun _ => 0) 0 P +
        M₁ * prefixWeight a (fun _ => 0) 1 P +
        M₂ * prefixWeight a (fun _ => 0) 2 P +
        M₃ * prefixWeight a b 3 P) :
    ((packets ps).map cost).sum ≤ M₀ + M₁*K₀ + M₂*K₀^2/2 + M₃*K₀^3*K₁/2 := by
  have h1 : choice a (fun _ => 0) 1 ps ≤ K₀ := by simpa [choice_exact_one] using hsum
  have h2 : choice a (fun _ => 0) 2 ps ≤ K₀^2/2 :=
    (choice_exact_two _ _).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ h₀ hsum 2) (by norm_num))
  have h3 : choice a b 3 ps ≤ K₀^3*K₁/2 := by
    calc
      _ ≤ (K₀^2*K₁/2)*(ps.map a).sum := three_smallest_cost a b x K₀ K₁ ha hb hx ps hp
      _ ≤ (K₀^2*K₁/2)*K₀ := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ((packets ps).map fun P =>
        M₀ * prefixWeight a (fun _ => 0) 0 P +
        M₁ * prefixWeight a (fun _ => 0) 1 P +
        M₂ * prefixWeight a (fun _ => 0) 2 P +
        M₃ * prefixWeight a b 3 P).sum := sum_map_mono _ _ _ hcost
    _ = M₀ + M₁ * choice a (fun _ => 0) 1 ps +
           M₂ * choice a (fun _ => 0) 2 ps + M₃ * choice a b 3 ps := by
           rw [sum_map_linear, sum_map_linear, sum_map_linear]
           simp only [sum_map_scale]
           change M₀ * choice a (fun _ => 0) 0 ps +
             M₁ * choice a (fun _ => 0) 1 ps +
             M₂ * choice a (fun _ => 0) 2 ps + M₃ * choice a b 3 ps = _
           simp only [choice_exact_zero, mul_one]
    _ ≤ M₀ + M₁*K₀ + M₂*(K₀^2/2) + M₃*(K₀^3*K₁/2) :=
        add_le_add (add_le_add
          (add_le_add_right (mul_le_mul_of_nonneg_left h1 hm₁) M₀)
          (mul_le_mul_of_nonneg_left h2 hm₂)) (mul_le_mul_of_nonneg_left h3 hm₃)
    _ = _ := by ring

#print axioms total_packet_cost


/-- Turning estimates at every list cut into the recursive headList/suffix
profile. Sorting logarithms places exactly the smaller atoms before,
and the larger atoms after, each pivot. -/
theorem profile_of_cuts_aux
    (a b x : α → ℝ) (K₀ K₁ : ℝ) (headList ps : List α)
    (hc : ∀ pre p post, ps = pre ++ p::post →
       ((headList ++ pre).map a).sum ≤ K₀ * x p ∧
       (post.map (fun q => 1 + b q)).prod ≤ K₁ / (x p)^2) :
    profile a b x K₀ K₁ (headList.map a).sum ps := by
  induction ps generalizing headList with
  | nil => trivial
  | cons p ps ih =>
    rcases hc [] p ps (by simp) with ⟨hs, ht⟩
    refine ⟨by simpa using hs, by simpa only [choice_zero_prod] using ht, ?_⟩
    have htail : profile a b x K₀ K₁ ((headList ++ [p]).map a).sum ps := by
      refine ih (headList ++ [p]) ?_
      intro pre q post hr
      have hh := hc (p::pre) q post (by simpa [hr])
      simpa only [List.append_assoc, List.singleton_append] using hh
    simpa [List.map_append, List.sum_append] using htail

theorem profile_of_cuts
    (a b x : α → ℝ) (K₀ K₁ : ℝ) (ps : List α)
    (hc : ∀ pre p post, ps = pre ++ p::post →
       (pre.map a).sum ≤ K₀ * x p ∧
       (post.map (fun q => 1 + b q)).prod ≤ K₁ / (x p)^2) :
    profile a b x K₀ K₁ 0 ps := by
  simpa using profile_of_cuts_aux a b x K₀ K₁ [] ps (by simpa using hc)

#print axioms profile_of_cuts

end GreavesRealTail
