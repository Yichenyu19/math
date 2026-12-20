import CP20.LinearPerturbation

/-!
# Disc root systems for φ(X) and φ(X²)−cX
-/
noncomputable section
open IsUltrametricDist PowerSeries Filter Topology Finset
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] {A : PowerSeries K} {x c : K} {d : ℕ} {η : ℝ}

def wild (A : PowerSeries K) (c : K) := twice A + C c*X

theorem linear_sum (c x : K) : HasSum (fun n => coeff n (C c*X)*x^n) (c*x) := by
  have hh : HasSum (fun n => coeff n (C c*X)*x^n) (coeff 1 (C c*X)*x^1) := by
    apply hasSum_single
    intro i hi
    rw [linear_coeff,ite_eq_right hi,zero_mul]
  rwa [linear_coeff,ite_eq_left rfl,pow_one] at hh

theorem linear_fades (c : K) : Fades (C c*X) := by
  simpa only [Fades,one_pow,mul_one] using (linear_sum c (1:K)).summable.tendsto_atTop_zero

theorem twice_sum (A : PowerSeries K) (x y : K) :
    HasSum (fun n => coeff n (twice A)*x^n) y ↔
      HasSum (fun n => coeff n A*x^(2*n)) y := by
  let g := fun i : ℕ => 2*i
  have hi : Function.Injective g := fun i j he => by unfold g at he;omega
  have hz (i : ℕ) (h : i ∉ Set.range g) : coeff i (twice A)*x^i = 0 := by
    have he : ¬ 2 ∣ i := fun hh => h (by obtain ⟨j,rfl⟩ := hh;exact ⟨j,rfl⟩)
    rw [twice,coeff_expand_of_not_dvd _ _ _ he,zero_mul]
  rw [← hi.hasSum_iff hz]
  simp only [Function.comp_def,g,twice,coeff_expand_mul]

variable [IsUltrametricDist K]

theorem Shape.wild_shape (h : Shape A d η) (hd : 0 < d) (hc : ‖c‖ ≤ 1) :
    Shape (wild A c) (2*d) η where
  bounded := (h.bounded.twice_bound.add (cap_linear c)).mono (max_le le_rfl hc)
  top := by
    rw [wild,map_add,linear_coeff,ite_eq_right (by omega),add_zero,
      twice,coeff_expand_mul,h.top]
  high := by
    intro i hi
    rw [wild,map_add,linear_coeff,ite_eq_right (by omega),add_zero,twice,coeff_expand]
    split
    · apply h.high;omega
    rw [norm_zero];exact h.nonneg
  vanish := by
    unfold wild Fades
    have h1 := h.vanish.twice_bound
    have h2 := linear_fades c
    unfold Fades at h1 h2
    simpa only [map_add,add_zero] using h1.add h2
  small := h.small
  nonneg := h.nonneg

omit [IsUltrametricDist K] in
theorem Factor.change_eq (h : Factor A d η) (g : Factor (wild A c) (2*d) η) :
    (g.poly:PowerSeries K)*g.unitSeries -
      twice (h.poly:PowerSeries K)*twice h.unitSeries = C c*X := by
  rw [← g.equation,wild]
  unfold twice
  rw [← map_mul,← h.equation,add_sub_cancel_left]

variable [CharP K 2]

omit [IsUltrametricDist K] in
theorem wild_deriv (A : PowerSeries K) (c : K) : derivative (wild A c) = C c := by
  rw [wild,map_add,deriv_twice,zero_add,Derivation.leibniz,derivative_X,derivative_C,
    smul_zero,add_zero,smul_eq_mul,mul_one]

omit [IsUltrametricDist K] in
theorem wild_zero_iff (A : PowerSeries K) (x c : K) :
    HasSum (fun n => coeff n (wild A c)*x^n) 0 ↔
      HasSum (fun n => coeff n A*x^(2*n)) (c*x) := by
  rw [← twice_sum]
  constructor
  · intro hs
    simpa only [wild,map_add,add_mul,add_sub_cancel_right,zero_sub,CharTwo.neg_eq] using
      hs.sub (linear_sum c x)
  intro hs
  simpa only [wild,map_add,add_mul,CharTwo.add_self_eq_zero] using hs.add (linear_sum c x)

theorem Factor.even_change (h : Factor A d η) (g : Factor (wild A c) (2*d) η)
    (hd : 0 < d) (n : ℕ) :
    ‖g.poly.coeff (2*n)-h.poly.coeff n‖ ≤ ‖c‖^2*η := by
  simpa only [Polynomial.coeff_coe] using
    Tate.even_change h.prepared g.prepared hd (h.change_eq g) n

omit [CharP K 2] in
theorem Factor.odd_change (h : Factor A d η) (g : Factor (wild A c) (2*d) η)
    (hd : 0 < d) (n : ℕ) (hn : ¬ 2 ∣ n) :
    ‖g.poly.coeff n‖ ≤ ‖c‖ ∧ (n ≠ 1 → ‖g.poly.coeff n‖ ≤ ‖c‖*η) := by
  have ht := h.prepared.twice_prepared
  have he := h.change_eq g
  have hd' : 1 < 2*d := by omega
  have hs := (perturb_unit ht g.prepared hd' he).1 n
  have h1 := perturb_away ht g.prepared hd' he n
  simpa only [map_sub,twice,coeff_expand_of_not_dvd _ _ _ hn,sub_zero,Polynomial.coeff_coe]
    using And.intro hs h1

variable [CompleteSpace K]

theorem Factor.wild_roots (g : Factor (wild A c) (2*d) η) (x : K) :
    x ∈ g.poly.roots ↔ ‖x‖ ≤ 1 ∧ HasSum (fun n => coeff n A*x^(2*n)) (c*x) := by
  rw [g.roots,wild_zero_iff]

theorem Factor.wild_nodup (g : Factor (wild A c) (2*d) η) (hc : c ≠ 0) :
    g.poly.roots.Nodup := g.simple (wild_deriv _ _) hc

theorem Shape.wild_factors [IsAlgClosed K] (h : Shape A d η) (hd : 0 < d)
    (hc : 0 < ‖c‖) (hc' : ‖c‖ ≤ 1) :
    ∃ (p : Factor A d η) (g : Factor (wild A c) (2*d) η),
      p.poly.roots.card = d ∧ g.poly.roots.card = 2*d ∧ g.poly.roots.Nodup ∧
      (∀ x, x ∈ p.poly.roots ↔ ‖x‖ ≤ 1 ∧ HasSum (fun n => coeff n A*x^n) 0) ∧
      (∀ x, x ∈ g.poly.roots ↔ ‖x‖ ≤ 1 ∧ HasSum (fun n => coeff n A*x^(2*n)) (c*x)) ∧
      (∀ n, ‖g.poly.coeff (2*n)-p.poly.coeff n‖ ≤ ‖c‖^2*η) ∧
      (∀ n, ¬2 ∣ n → ‖g.poly.coeff n‖ ≤ ‖c‖ ∧ (n ≠ 1 → ‖g.poly.coeff n‖ ≤ ‖c‖*η)) := by
  obtain ⟨p⟩ := h.factor
  obtain ⟨g⟩ := (h.wild_shape hd hc').factor
  exact ⟨p,g,IsAlgClosed.card_roots_eq_natDegree.trans p.degree,
    IsAlgClosed.card_roots_eq_natDegree.trans g.degree,g.wild_nodup (norm_pos_iff.mp hc),
    p.roots,g.wild_roots,p.even_change g hd,p.odd_change g hd⟩

end CP20.Tate
