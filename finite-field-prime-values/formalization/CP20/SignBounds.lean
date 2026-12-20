import CP20.DerivativeTrace

/-!
# The two estimates in §7, uniformly in the size of the wild coefficient
-/
noncomputable section
open PowerSeries
namespace CP20.Tate
open CP20.Roots
open CP20.Disc (kernel theta)
variable {K : Type} [NormedField K] {A : PowerSeries K} {c : K}
variable {s d : ℕ} {η : ℝ} {l t : List K}

theorem pairs_comm_perm {k : K → K → K}
    (h : ∀ x y, k x y = k y x) (hl : l.Perm t) :
    pairs k l = pairs k t := by
  induction hl with
  | nil => rfl
  | cons x hp ih => rw [pairs,pairs,(hp.map _).sum_eq,ih]
  | swap x y l =>
    simp only [pairs,List.map_cons,List.sum_cons,h y x]
    ring
  | trans _ _ ih ih' => exact ih.trans ih'

variable [IsAlgClosed K] [IsUltrametricDist K] [CharP K 2] [CompleteSpace K]

theorem Factor.kernel_error (p : Factor A d η) (g : Factor (wild A c) (2*d) η)
    (ha : Shape A d η) (hd : 0 < d) (he : 4 ∣ d) (hc : 0 < ‖c‖) (hc' : ‖c‖ ≤ 1)
    (hs : s ≤ 1) (hl : ↑l = g.poly.roots) (ht : ↑t = p.poly.roots) :
    ‖c^(s+1)*pairs (kernel s) l - traceList A s t‖ ≤ ‖c‖^2*η := by
  have ht' : t.Perm p.poly.roots.toList := Multiset.coe_eq_coe.mp (by rw [ht,Multiset.coe_toList])
  have hl' : l.Perm g.poly.roots.toList := Multiset.coe_eq_coe.mp (by rw [hl,Multiset.coe_toList])
  have hcomm (x y : K) : kernel s x y = kernel s y x := by rw [kernel,kernel,mul_comm,add_comm x]
  rw [pairs_comm_perm hcomm hl',traceList,(ht'.map _).sum_eq]
  have hn : g.poly.roots.toList.Nodup := Multiset.coe_nodup.mp
    (by rw [Multiset.coe_toList];exact g.wild_nodup (norm_pos_iff.mp hc))
  have h1 := wild_pairs_sum (a:=fun n => coeff n A) (c:=c) hs hn
    (fun x hx => ((g.wild_roots x).mp (Multiset.mem_toList.mp hx)).2)
  have h2 := ha.vanish.trace_list (t:=p.poly.roots.toList) hs
    (fun x hx => ((p.roots x).mp (Multiset.mem_toList.mp hx)).1)
  exact Disc.norm_hasSum (h1.sub h2) (mul_nonneg (sq_nonneg _) ha.nonneg)
    ((p.pair_moments g hd hc').weighted hc.le hs he ha)

theorem Factor.sign_bounds (p : Factor A d η) (g : Factor (wild A c) (2*d) η)
    (ha : Shape A d η) (hd : 0 < d) (he : 4 ∣ d) (hc : 0 < ‖c‖) (hc' : ‖c‖ ≤ 1)
    (hl : ↑l = g.poly.roots) (ht : ↑t = p.poly.roots) :
    ‖orient l ^ 2 + orient l - (c⁻¹)^2 * traceList A 1 t‖ ≤ η ∧
    ‖theta l - c⁻¹ * traceList A 0 t‖ ≤ ‖c‖*η := by
  have hn := norm_pos_iff.mp hc
  have hnodup : l.Nodup := Multiset.coe_nodup.mp (by rw [hl];exact g.wild_nodup hn)
  constructor
  · have hh := p.kernel_error g ha hd he hc hc' (s:=1) le_rfl hl ht
    have hk : kernel (K:=K) 1 = (fun x y => x*y/(x+y)^2) := by
      funext x y;rw [kernel,pow_one]
    rw [hk] at hh
    rw [orient_as _ hnodup,berlekamp]
    apply le_of_mul_le_mul_left _ (pow_pos hc 2)
    rw [← norm_pow,← norm_mul,mul_sub,← mul_assoc,← mul_pow,mul_inv_cancel₀ hn,one_pow,one_mul,norm_pow]
    exact hh
  have hh := p.kernel_error g ha hd he hc hc' (s:=0) zero_le_one hl ht
  have hk : kernel (K:=K) 0 = (fun x y => 1/(x+y)) := by
    funext x y;simp [kernel]
  rw [hk,zero_add,pow_one] at hh
  apply le_of_mul_le_mul_left _ hc
  rw [← norm_mul,mul_sub,← mul_assoc,mul_inv_cancel₀ hn,one_mul,← mul_assoc,← sq]
  exact hh

end CP20.Tate
