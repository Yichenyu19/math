import CP20.LocalTestAnalytic

/-!
# Exact analytic test-line criterion for the merged sign in the original radii
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {A : K → ℕ → PowerSeries K} {Y : ι → PowerSeries K}
variable {H : Finset ι} {m : ℕ} {a : PowerSeries K} {g δ Δ w : K}

theorem LocalTest.splits (h : LocalTest A a m) (ha : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 2 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1)
    (hp : MergePermitted Y H δ g) :
    MergeSplits A Y H m δ g := by
  let Z := fun x => mergedOrder (A x) Y H m δ g
  have h1 := merged_polydisc (A:=fun x : Unit → integers K => A (x ())) h.analytic
    (fun x => h.bounded _ (x ()).property) (fun x => h.leading _) ha hy hc hm he hg hg' hδ hp
  obtain ⟨F,hF⟩ := h1
  have hf : LineSeries (F:PowerSeries K) (fun x => normalizeSign (Z x)) := Represents.line hF
  refine ⟨F,hf.vanish,?_⟩
  intro x hx
  refine ⟨fun i => wildList (mergedSeries (g^2) δ (A x) m (Y i)) g (2*m),fun _ _ => rfl,?_⟩
  rw [show value (F:PowerSeries K) x = normalizeSign (Z x) from (hf.sums _ hx).tsum_eq,
    normalize_eq]
  rfl

theorem paper_merged_iff (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 44 ≤ m) (he : 2 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1)
    (hw : g^2 = w) (hΔ : ‖Δ‖ ≤ ‖g‖)
    (hd : D (J Y 1) H ≠ 0 → ‖D (J Y 1) H‖ = 1)
    (hv : Vseries Y H ≠ 0 → ‖V (J Y 0) (J Y 1) H‖ = 1) :
    (∀ A, LocalTest A a m → MergeSplits A Y H m (Δ/g) g) ↔
      MergePosition Y H Δ g w := by
  have hδ : ‖Δ/g‖ ≤ 1 := by rw [norm_div,div_le_one₀ hg];exact hΔ
  rw [merge_position_iff hg hg' hw]
  exact ⟨merged_necessity ha ht hy hc hm he hg hg' hδ hd hv,
    fun hp _ h => h.splits ht hy hc (by omega) he hg hg' hδ hp⟩

end CP20.Tate
