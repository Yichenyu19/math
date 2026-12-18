import CP20.SingleSignal

/-!
# Analytic obstruction on a true coefficient curve when the singleton is inadmissible
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι : Type} [NontriviallyNormedField K]

def SingleSplits (A : K → ℕ → PowerSeries K) (Y : ι → PowerSeries K)
    (H : Finset ι) (m : ℕ) (g : K) : Prop :=
  ∃ f : PowerSeries K, Fades f ∧ ∀ x : K, ‖x‖ ≤ 1 →
    ∃ l : ι → List K, (∀ i ∈ H, (↑(l i) : Multiset K) = singleRoots g (A x) m (Y i)) ∧
      value f x^2 + value f x = (∑ i ∈ H, orient (l i))^2 + ∑ i ∈ H, orient (l i)

variable [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K 2]
variable {Y : ι → PowerSeries K} {H : Finset ι} {m : ℕ} {a : PowerSeries K} {F : K[X]} {g : K}

theorem single_blocked (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 4 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1)
    (hv : ‖V (J Y 0) (J Y 1) H‖ = 1)
    (hf : Allowed F (coeff 0 a) m) (hu : Cap (F:PowerSeries K) 1) (hs : ‖S (rev m F) m‖ = 1) :
    ¬SingleSplits (weightLine a F m) Y H m g := by
  rintro ⟨f,hf',hl⟩
  have hA := weight_line ha hf hu
  apply leading_test hf hm (by omega) hv hs (D (J Y 1) H) hg hg' (leading_big hg hg')
  refine ⟨f,hf',?_⟩
  intro x hx
  obtain ⟨l,hr,hz⟩ := hl x hx
  rw [hz]
  have ht' : ‖coeff 0 (weightLine a F m x m)‖ = 1 := by rw [hA.leading,ht]
  have hp := ((paper_single_sign (hA.bounded x hx) ht' hy hc hm he hg hg').2 l hr).1
  exact Near.trans (le_trans hp (pow_le_one₀ hg.le hg'.le))
    (single_principal (hA.bounded x hx) ht' hy hc hm (by omega) g)

theorem single_necessity (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 44 ≤ m) (he : 4 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1)
    (hv : Vseries Y H ≠ 0 → ‖V (J Y 0) (J Y 1) H‖ = 1)
    (h : ∀ A, LocalTest A a m → SingleSplits A Y H m g) : Vseries Y H = 0 := by
  by_contra hn
  obtain ⟨F,hf,hu,hs⟩ := S_unit ht hm (by omega)
  exact single_blocked ha ht hy hc (by omega) he hg hg' (hv hn) hf hu hs
    (h _ (weight_line ha hf hu))

end CP20.Tate
