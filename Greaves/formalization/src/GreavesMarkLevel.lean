import GreavesMarkIntegral
import GreavesBandLower

open Filter MeasureTheory Set GreavesSecondOrder
open scoped Topology
noncomputable section
namespace GreavesQuadratic

theorem marked_packetMobius_integral {K : Kernel} {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 2) (hi : weightedBoxIntegrable K 2) (n : ℕ) :
    ∀ᵐ ω ∂packetBox 2 n,
      packetMobius (kernelOnPacket (markedKernel K a b) ω) Finset.univ =
        ∫ x, W a x * packetMobius (kernelOnPacket (withHead K x) ω) Finset.univ ∂openWindowBase b := by
  have hS : ∀ᵐ ω ∂packetBox 2 n, ∀ S : Finset (Fin n),
      Integrable (fun x => W a x * kernelOnPacket (withHead K x) ω S) (openWindowBase b) := by
    rw [ae_all_iff]
    intro S
    have hp := (mark_integrand_integrable ha hb hi S.card).prod_left_ae
    exact (sortedPacket_quasiMeasurePreserving_measure (openWindowBase 2) S).ae hp
  filter_upwards [hS] with ω hω
  let U := (Finset.univ : Finset (Fin n))
  let F := fun (S : Finset (Fin n)) (x : ℝ) =>
    (-1:ℝ)^(U.card-S.card) * (W a x * kernelOnPacket (withHead K x) ω S)
  have hI : ∀ S ∈ U.powerset, Integrable (F S) (openWindowBase b) :=
    fun S _ => (hω S).const_mul _
  calc
    _ = ∑ S ∈ U.powerset, ∫ x, F S x ∂openWindowBase b := by
      apply Finset.sum_congr rfl
      intro S _
      unfold F
      rw [integral_const_mul]
      rfl
    _ = ∫ x, ∑ S ∈ U.powerset, F S x ∂openWindowBase b := (integral_finsetSum _ hI).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      unfold packetMobius
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      unfold F U
      ring

/-- No separate integrability is required for either unmixed coefficient
near zero: the first identity is used only inside the joint integral. -/
theorem marked_level {K : Kernel} {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 2) (hi : weightedBoxIntegrable K 2) (hl : boxLevel K 2) :
    boxLevel (markedKernel K a b) 2 := by
  intro n
  have ht := (cons_preserving 2 n).quasiMeasurePreserving.ae (hl (n+1))
  have hc := ae_mono (Measure.prod_mono (window_mono hb) le_rfl) ht
  have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hc
  filter_upwards [Measure.ae_ae_of_ae_prod hswap,hl n,
    marked_packetMobius_integral ha hb hi n] with ω hω hω' he
  intro hsum
  rw [he]
  apply integral_eq_zero_of_ae
  filter_upwards [hω,ae_restrict_mem (μ := volume) (measurableSet_Ioo
    (a := (0:ℝ)) (b := b))] with x hx hx'
  have hsum' : 1 < ∑ i : Fin (n+1), (Fin.cons x ω : Fin (n+1) → ℝ) i := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    linarith [hx'.1]
  rw [packetMobius_withHead, hω' hsum, show
    packetMobius (kernelOnPacket K (Fin.cons x ω)) Finset.univ = 0 from hx hsum']
  simp

theorem marked_zero (K : Kernel) (a b : ℝ) :
    markedKernel K a b 0 Fin.elim0 = dMass a b (kernelSingleton K) := by
  apply integral_congr_ae
  filter_upwards with x
  have h : (Fin.cons x (Fin.elim0 : Fin 0 → ℝ) : Fin 1 → ℝ) = (fun _ => x) := by
    funext i; fin_cases i; rfl
  unfold withHead Wone kernelSingleton
  rw [h]

theorem marked_one (K : Kernel) (a b : ℝ) :
    kernelSingleton (markedKernel K a b) = markedSingleton a b (kernelPair K) := by
  funext y
  apply integral_congr_ae
  filter_upwards with x
  have h : (Fin.cons x (fun _ : Fin 1 => y) : Fin 2 → ℝ) =
      (fun i => if i=0 then x else y) := by
    funext i; fin_cases i <;> rfl
  unfold withHead Wpair kernelPair
  rw [h]

#print axioms marked_packetMobius_integral
#print axioms marked_level
#print axioms marked_zero
#print axioms marked_one
end GreavesQuadratic
