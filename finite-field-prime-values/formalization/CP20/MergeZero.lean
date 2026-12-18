import CP20.MergeJet

/-!
# The translation trace vanishes on the unperturbed merged fibre
-/
noncomputable section
open Polynomial
namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] [IsAlgClosed K] [CharP K 2]
variable {F : K[X]} {δ y u : K} {m : ℕ}

theorem centre_unweighted (δ : K) (F : K[X]) (f : K → K) :
    ((F.comp (twoCentre δ)).roots.map (fun z => f ((twoCentre δ).eval z))).sum = 0 := by
  refine Eq.trans (trace_fibres (show 0 < (twoCentre δ).natDegree by rw [centre_degree];decide)
    F (fun r => Function.const K (f r))) ?_
  simp only [Multiset.map_const,Multiset.sum_replicate,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_sub_C,centre_degree,
    two_smul,CharTwo.add_self_eq_zero]
  simp

variable [IsUltrametricDist K] [CompleteSpace K]

theorem merge_S (h : PeakLevel (mergeBase F δ y u) (2*m)) (hu : u ≠ 0) :
    discS (mergeBase F δ y u:PowerSeries K) (2*m) = 0 := by
  rw [← response_one,← Polynomial.coe_one,h.disc_response,merge_roots hu]
  simp only [Polynomial.eval_one,one_mul,merge_derivative]
  exact centre_unweighted δ (F-C y) (fun r => u*(δ^2*(derivative F).eval r))

end CP20.Tate
