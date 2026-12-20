import IndexedHits
import IndexedSupport
import IndexedBad
import IndexedGeom
import Assemble

/- This theorem takes actual ordered input coordinates. Every chronological
word, bad edge, probability mass, and physical convex vertex is constructed
from those coordinates. No measure or trajectory hypothesis is an input. -/
noncomputable section
open Set MeasureTheory FX013 FX013.Cross FX014.Indexed FX014.IndexedGeom
open scoped ENNReal
namespace FX014.Ordered

theorem main (p : Sites) (N : ℕ) (D : ℝ) (hD : 1 ≤ D) (hDN : D ≤ (N:ℝ))
    (hb : ∀ i<N, (p i).2 ∈ Icc (0:ℝ) D)
    (hx : ∀ i<N, ∀ k<N, i<k → (p i).1<(p k).1)
    (hm : ∀ i<N, (p i).1 ≤ (p (i+1)).1)
    (span : (p N).1 - (p 0).1 ≤ D)
    (sep : ∀ i<N, ∀ k<N, i≠k → 1≤((p i).1-(p k).1)^2+((p i).2-(p k).2)^2) :
    ∃ T : Finset ℕ, T ⊆ Finset.range N ∧ ((N:ℝ)/D)^((2:ℝ)/3)/(5*262144) ≤ (T.card:ℝ) ∧
      ConvexIndependent ℝ (fun i : T => p i) := by
  classical
  let t := FX014.Params.t N D
  let e := FX014.Params.eps t
  let h := FX014.Params.gap t
  let j := FX014.Params.jump t
  obtain ⟨ht,hcube,hpow⟩ := FX014.Params.root_spec N D hD hDN
  change 1 ≤ t at ht
  change (N:ℝ)=D*t^3 at hcube
  change t^2 = ((N:ℝ)/D)^((2:ℝ)/3) at hpow
  obtain ⟨he,heu,hH,hj,hmargin,het,heh,hvol⟩ := FX014.Params.data N D t hD ht hcube
  change 0 < e at he
  change 2*D+2*e+2*(N:ℝ)*e*j ≤ 5*D at hvol
  let E := active e j (word p 0 N)
  have hE : MeasurableSet E := FX014.History.active_meas e j _
  have hcap : phaseMeasure E ≤ ENNReal.ofReal (5*D) :=
    (FX014.Indexed.support_area p N D e j he.le hj hm hb span).trans
      (ENNReal.ofReal_le_ofReal hvol)
  have hbnd := shortCost_integral p N e j h he.le heu hj hH hx sep
  have h864 : 432*(N:ℝ)*e^2*h ≤ 864*(N:ℝ)*e^2*h := by
    have hp : 0 ≤ (N:ℝ)*e^2*h := by
      have h0 : 0 ≤ h := le_trans (by norm_num) hH
      positivity
    linarith only [hp,show 432*(N:ℝ)*e^2*h = 432*((N:ℝ)*e^2*h) by ring,
      show 864*(N:ℝ)*e^2*h = 864*((N:ℝ)*e^2*h) by ring]
  obtain ⟨T,hT,hs,hc⟩ := FX014.Assemble.one_witness N D t e h j
    (fun i => (p i).1) (fun i => (p i).2) (hitSet p N e j)
    (fun z i => (state p e j i z).1) (fun z i => (state p e j i z).2)
    E hE (by linarith) (by linarith) hcube het heh hj hmargin
    (fun z i hi => Finset.mem_range.mpr (((mem_hitSet ..).mp hi).1))
    (FX014.Indexed.hitSet_eq_empty_of_notMem_active p N e j)
    hx (physical_error p N e j) (physical_word p N e j hm)
    (shortCost_measurable p N e j h) (FX014.IndexedHits.total_hitSet_mass p N e j)
    (hbnd.trans (ENNReal.ofReal_le_ofReal h864)) hcap
  exact ⟨T,hT,hpow ▸ hs,hc⟩

#print axioms main
end FX014.Ordered
