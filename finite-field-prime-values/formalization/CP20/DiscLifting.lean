import CP20.DiscSeries
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Lifting the roots with no common lower bound on c

Take the closed ball of radius ‖c‖/2 about an approximate zero.
The divided map contracts there by at least a factor of two. Lifting
in both directions gives an actual bijection of the two finite fibres.
-/
noncomputable section
open scoped Classical NNReal
open Metric
namespace CP20.Disc
variable {K : Type} [NormedField K] [IsUltrametricDist K] {U V : K → K} {c x y : K}

def Fourth (U : K → K) : Prop :=
  ∀ ⦃x y⦄, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖U x - U y‖ ≤ ‖x-y‖^4

omit [IsUltrametricDist K] in
theorem local_contraction (hU : Fourth U) (hc : c ≠ 0) (hc' : ‖c‖ ≤ 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : dist x y ≤ ‖c‖/2) :
    dist (U x/c) (U y/c) ≤ 1/2 * dist x y := by
  rw [dist_eq_norm] at hxy
  rw [dist_eq_norm,dist_eq_norm,div_sub_div_same,norm_div,div_le_iff₀ (norm_pos_iff.mpr hc)]
  refine (hU hx hy).trans ?_
  calc
    _ = ‖x-y‖^3 * ‖x-y‖ := pow_succ _ _
    _ ≤ (‖c‖/2)*‖x-y‖ := mul_le_mul_of_nonneg_right
      ((pow_le_of_le_one (norm_nonneg _) (by linarith) (by decide : 3 ≠ 0)).trans hxy)
      (norm_nonneg _)
    _ = _ := by ring

omit [IsUltrametricDist K] in
theorem unique_near (hU : Fourth U) (hc : c ≠ 0) (hc' : ‖c‖ ≤ 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : dist x y ≤ ‖c‖/2)
    (h1 : U x = c*x) (h2 : U y = c*y) : x = y := by
  have hh := local_contraction hU hc hc' hx hy hxy
  rw [h1,h2,mul_div_cancel_left₀ _ hc,mul_div_cancel_left₀ _ hc] at hh
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x:=x) (y:=y)])

theorem near_ball {r : ℝ} (hr : r ≤ 1) (hx : ‖x‖ ≤ 1) (hy : y ∈ closedBall x r) :
    ‖y‖ ≤ 1 := by
  have he := dist_triangle_max y x 0
  rw [dist_zero_right,dist_zero_right] at he
  exact he.trans (max_le ((mem_closedBall.mp hy).trans hr) hx)

theorem lift_near [CompleteSpace K] (hU : Fourth U) (hc : c ≠ 0) (hc' : ‖c‖ ≤ 1)
    (hx : ‖x‖ ≤ 1) (h0 : ‖U x - c*x‖ ≤ ‖c‖/2 * ‖c‖) :
    ∃ z : K, ‖z‖ ≤ 1 ∧ U z = c*z ∧ dist z x ≤ ‖c‖/2 := by
  let f := fun y => U y/c
  let B := closedBall x (‖c‖/2)
  have hp := norm_pos_iff.mpr hc
  have hr : ‖c‖/2 ≤ 1 := by linarith
  have hx0 : x ∈ B := mem_closedBall_self (by linarith)
  have he0 : dist (f x) x ≤ ‖c‖/2 := by
    rw [dist_eq_norm,show f x-x = (U x - c*x)/c by
      rw [sub_div,mul_div_cancel_left₀ _ hc],norm_div]
    exact (div_le_iff₀ hp).mpr h0
  have hg (y : K) (hy : y ∈ B) (w : K) (hw : w ∈ B) :
      dist (f y) (f w) ≤ 1/2 * dist y w :=
    local_contraction hU hc hc' (near_ball hr hx hy) (near_ball hr hx hw)
      ((dist_triangle_max y x w).trans (max_le (mem_closedBall.mp hy)
        (by rw [dist_comm];exact mem_closedBall.mp hw)))
  have hb : Set.MapsTo f B B := by
    intro y hy
    apply mem_closedBall.mpr
    refine (dist_triangle_max _ (f x) x).trans (max_le ((hg y hy x hx0).trans ?_) he0)
    linarith [mem_closedBall.mp hy]
  have hh : ContractingWith (1/2 : ℝ≥0) (hb.restrict f B B) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact hg _ u.property _ v.property
  obtain ⟨z,hz,hz',_⟩ := hh.exists_fixedPoint' isClosed_closedBall.isComplete hb hx0
    (edist_ne_top _ _)
  exact ⟨z,near_ball hr hx hz,((div_eq_iff hc).mp hz'.eq).trans (mul_comm _ _),mem_closedBall.mp hz⟩

theorem lift_finite [CompleteSpace K] (hU : Fourth U) (hV : Fourth V)
    (hc : c ≠ 0) (hc' : ‖c‖ ≤ 1)
    (hclose : ∀ x : K, ‖x‖ ≤ 1 → ‖U x-V x‖ ≤ ‖c‖/2 * ‖c‖)
    (S : Finset K) (hS : ∀ x, x ∈ S ↔ ‖x‖ ≤ 1 ∧ V x = c*x) :
    ∃ T : Finset K, T.card = S.card ∧ ∀ z, z ∈ T ↔ ‖z‖ ≤ 1 ∧ U z = c*z := by
  have hex (x : K) (hx : x ∈ S) : ∃ z : K, ‖z‖ ≤ 1 ∧ U z = c*z ∧ dist z x ≤ ‖c‖/2 := by
    obtain ⟨hh,he⟩ := (hS x).mp hx
    exact lift_near hU hc hc' hh (by rw [← he];exact hclose x hh)
  choose! g hg using hex
  have hi : Set.InjOn g (S : Set K) := by
    intro x hx y hy hxy
    obtain ⟨hx',hx''⟩ := (hS x).mp hx
    obtain ⟨hy',hy''⟩ := (hS y).mp hy
    refine unique_near hV hc hc' hx' hy' ?_ hx'' hy''
    refine (dist_triangle_max x (g x) y).trans (max_le ?_ ?_)
    · rw [dist_comm]
      exact (hg x hx).2.2
    rw [hxy]
    exact (hg y hy).2.2
  refine ⟨S.image g,Finset.card_image_of_injOn hi,fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(hg x hx).1,(hg x hx).2.1⟩
  rintro ⟨hz,he⟩
  obtain ⟨x,hx,hx',hx''⟩ := lift_near hV hc hc' hz
    (by rw [← he,norm_sub_rev];exact hclose z hz)
  have hxm := (hS x).mpr ⟨hx,hx'⟩
  obtain ⟨hy,hy',hy''⟩ := hg x hxm
  exact Finset.mem_image.mpr ⟨x,hxm,unique_near hU hc hc' hy hz
    ((dist_triangle_max _ x _).trans (max_le hy'' hx'')) hy' he⟩

end CP20.Disc
