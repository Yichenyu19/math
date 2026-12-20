import CP20.MergeSplits
import CP20.TangentLine

/-!
# Zero D, nonzero V: variation in one explicit tangent direction suffices
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K ι : Type} [NontriviallyNormedField K] [CharP K 2] [IsAlgClosed K]
variable {g δ : K} {Y : ι → PowerSeries K} {H : Finset ι} {m : ℕ}
variable {a : PowerSeries K} {F : K[X]}

theorem tangent_statistic (hd : D (J Y 1) H = 0) (hf : Allowed F (coeff 0 a) m)
    (hm : 0 < m) (he : 2 ∣ m) (x δ g : K) :
    mergedStatistic (tangentLine a F m x) Y H m δ g =
      δ^4*(V (J Y 0) (J Y 1) H*dotS F (fixedTop a m) + coeff 2 (Vseries Y H)*S (rev m F) m) +
      δ^4*V (J Y 0) (J Y 1) H*S (rev m F) m*x := by
  rw [mergedStatistic,mergeMain,hd,tangent_head hf,tangent_signal hf hm he]
  ring

variable [IsUltrametricDist K] [CompleteSpace K]

theorem tangent_blocked (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 2 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hδ : ‖δ‖ = 1)
    (hd : D (J Y 1) H = 0) (hv : ‖V (J Y 0) (J Y 1) H‖ = 1)
    (hf : Allowed F (coeff 0 a) m) (hu : Cap (F:PowerSeries K) 1) (hs : ‖S (rev m F) m‖ = 1) :
    ¬MergeSplits (tangentLine a F m) Y H m δ g := by
  intro h
  obtain ⟨f,hf',hh⟩ := h.approximate (tangent_line ha hf hu) ht hy hc hm he hg hg' hδ.le
  have h1 : ‖δ^4*V (J Y 0) (J Y 1) H*S (rev m F) m‖ = 1 := by
    rw [norm_mul,norm_mul,norm_pow,hδ,hv,hs,one_pow,mul_one,mul_one]
  apply linear_plus_constant_test h1.ge
    ((pow_lt_one₀ hg.le hg' (show 2 ≠ 0 by decide)).trans_eq h1.symm)
    (δ^4*(V (J Y 0) (J Y 1) H*dotS F (fixedTop a m) + coeff 2 (Vseries Y H)*S (rev m F) m))
  refine ⟨f,hf',?_⟩
  intro x hx
  rw [← tangent_statistic hd hf hm he x δ g]
  exact hh x hx

end CP20.Tate
