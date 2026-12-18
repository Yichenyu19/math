import CP20.JumpSignal

/-!
# Inadmissible separated clusters cannot split analytically
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι : Type} [NontriviallyNormedField K]

def SeparatedSplits (A : K → ℕ → PowerSeries K) (Y : ι → PowerSeries K)
    (H : Finset ι) (m : ℕ) (g τ : K) : Prop :=
  ∃ f : PowerSeries K, Fades f ∧ ∀ x : K, ‖x‖ ≤ 1 →
    ∃ l : ι → List K, (∀ i ∈ H, (↑(l i) : Multiset K) = separatedRoots g τ (A x) m (Y i)) ∧
      value f x^2 + value f x = (∑ i ∈ H, orient (l i))^2 + ∑ i ∈ H, orient (l i)

variable [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K 2]
variable {Y : ι → PowerSeries K} {H : Finset ι} {m : ℕ} {a : PowerSeries K} {F : K[X]} {g τ : K}

theorem separated_principal {A : ℕ → PowerSeries K} (hA : ∀ k ≤ m, Cap (A k) 1)
    (ht : ‖coeff 0 (A m)‖ = 1) (hy : ∀ i ∈ H, Cap (Y i) 1)
    (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1) (hm : 0 < m) (he : 2 ∣ m)
    (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ < 1) :
    Near (‖g‖⁻¹) (separatedStatistic A Y H m g τ)
      (leadingPart (headPoly A 0 m) m g (D (J Y 1) H) (V (J Y 0) (J Y 1) H)) := by
  have hi := (one_lt_inv₀ hg).mpr hg'
  have h : Near (‖g‖⁻¹) (separatedStatistic A Y H m g τ) (singleStatistic A Y H m g) := by
    rw [Near,separatedStatistic,add_sub_cancel_left,norm_mul,norm_inv]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hg.le)
      ((cluster_small (head_peak hA ht hm) hy hc hτ).trans hτ.le)
  exact h.trans (le_trans (single_principal hA ht hy hc hm he g) hi.le)

theorem separated_necessity (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 44 ≤ m) (he : 4 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ < 1)
    (hv : Vseries Y H ≠ 0 → ‖V (J Y 0) (J Y 1) H‖ = 1)
    (h : ∀ A, LocalTest A a m → SeparatedSplits A Y H m g τ) : Vseries Y H = 0 := by
  by_contra hn
  obtain ⟨F,hf,hu,hs⟩ := S_unit ht hm (by omega)
  have hA := weight_line ha hf hu
  obtain ⟨f,hf',hl⟩ := h _ hA
  have hi := (one_lt_inv₀ hg).mpr hg'
  have hr : ‖g‖⁻¹ < (‖g‖⁻¹)^2 := by rw [sq];exact lt_mul_of_one_lt_right (by positivity) hi
  apply leading_test hf (by omega) (by omega) (hv hn) hs (D (J Y 1) H) hg hg' hr
  refine ⟨f,hf',?_⟩
  intro x hx
  obtain ⟨l,hr,hz⟩ := hl x hx
  rw [hz]
  have ht' : ‖coeff 0 (weightLine a F m x m)‖ = 1 := by rw [hA.leading,ht]
  have hp := ((paper_separated_sign (hA.bounded x hx) ht' hy hc
    (by omega) he hg hg' hτ).2.2 l hr).1
  have hb : (max ‖g‖ ‖τ‖)^2 ≤ ‖g‖⁻¹ :=
    (pow_le_one₀ (le_max_of_le_left hg.le) (max_le hg'.le hτ.le)).trans hi.le
  exact Near.trans (le_trans hp hb)
    (separated_principal (hA.bounded x hx) ht' hy hc (by omega) (by omega) hg hg' hτ)

end CP20.Tate
