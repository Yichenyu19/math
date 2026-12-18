import CP20.CoefficientGuard
import CP20.RootTrace

/-!
# The reciprocal factors satisfy the parity guard
-/
noncomputable section
open IsUltrametricDist PowerSeries Filter Topology Finset
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild (rev rev_coeff)
variable {K : Type} [NormedField K] {A B : PowerSeries K} {x a b : K}
variable {d n m : ℕ} {η u v : ℝ}

theorem Atom.even_atom (he : 2 ∣ n) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a-b‖ ≤ u^2*v) : Atom u v m n a b := by
  have hh : u^2 ≤ u := by rw [sq];exact mul_le_of_le_one_right hu hu'
  have ht := h.trans (mul_le_of_le_one_right (sq_nonneg _) hv')
  exact ⟨ha,hb,fun h' => False.elim (h' he),ht.trans hh,
    fun _ => h.trans (mul_le_mul_of_nonneg_right hh hv),fun _ => ht,fun _ _ => h⟩

theorem Atom.odd_atom (ho : ¬2 ∣ n) (hu : u ≤ 1)
    (ha : ‖a‖ ≤ u) (hl : n < m → ‖a‖ ≤ u*v) : Atom u v m n a 0 := by
  refine ⟨ha.trans hu,by simp,fun _ => rfl,?_,?_,fun h => False.elim (ho h),
    fun h => False.elim (ho h)⟩
  · rwa [sub_zero]
  rwa [sub_zero]

theorem Atom.scale (h : Atom u v m n a b) (hx : ‖x‖ = 1) : Atom u v m n (x*a) (x*b) := by
  refine ⟨?_,?_,fun he => by rw [h.vacant he,mul_zero],?_,?_,?_,?_⟩
  · rw [norm_mul,hx,one_mul];exact h.bound
  · rw [norm_mul,hx,one_mul];exact h.other
  · rw [← mul_sub,norm_mul,hx,one_mul];exact h.all
  · rw [← mul_sub,norm_mul,hx,one_mul];exact h.low
  · rw [← mul_sub,norm_mul,hx,one_mul];exact h.even
  rw [← mul_sub,norm_mul,hx,one_mul];exact h.improved

theorem Guard.rescaled (h : Guard u v m A B) (hx : ‖x‖ = 1) :
    Guard u v m (rescale x A) (rescale x B) := by
  intro i
  rw [coeff_rescale,coeff_rescale]
  exact (h i).scale (by rw [norm_pow,hx,one_pow])

theorem rev_high {P : K[X]} (hp : P.natDegree = m) (hn : m < n) :
    coeff n (rev m P) = 0 := by
  rw [rev,Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (Polynomial.natDegree_reflect_le.trans_lt (max_lt hn (hp.trans_lt hn)))

variable [IsUltrametricDist K] [CharP K 2]

theorem Factor.guard (p : Factor A d η) (g : Factor (wild A x) (2*d) η)
    (hd : 0 < d) (hx : ‖x‖ ≤ 1) :
    Guard ‖x‖ η (2*d-1) (rev (2*d) g.poly) (twice (rev d p.poly)) := by
  intro n
  by_cases hn : n ≤ 2*d
  · rw [rev_coeff _ hn]
    by_cases he : 2 ∣ n
    · obtain ⟨k,rfl⟩ := he
      rw [twice,coeff_expand_mul,rev_coeff _ (by omega : k ≤ d),← Nat.mul_sub_left_distrib]
      apply Atom.even_atom (dvd_mul_right _ _) (norm_nonneg _) hx p.prepared.nonneg
        p.prepared.small.le
      · rw [← Polynomial.coeff_coe];exact g.prepared.monic.bounded _
      · rw [← Polynomial.coeff_coe];exact p.prepared.monic.bounded _
      exact p.even_change g hd _
    rw [twice,coeff_expand_of_not_dvd _ _ _ he]
    have hh := p.odd_change g hd (2*d-n) (by omega)
    exact Atom.odd_atom he hx hh.1 (fun h => hh.2 (by omega))
  rw [rev_high g.degree (by omega),twice,coeff_expand]
  have h0 : (if 2 ∣ n then coeff (n/2) (rev d p.poly) else 0) = 0 := by
    split
    · exact rev_high p.degree (by omega)
    rfl
  rw [h0]
  exact Atom.diagonal (norm_nonneg _) p.prepared.nonneg (by simp) (fun _ => rfl)

end CP20.Tate
