import CP20.AsClasses

/-!
# Canonical AS right-hand sides on a shared coefficient box
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι κ : Type} [NontriviallyNormedField K]
variable {m n : ℕ} {g τ r s : K} {Y : ι → PowerSeries K} {H : Finset ι}

def endCode (A : ℕ → PowerSeries K) (Y : ι → PowerSeries K) (H : Finset ι) (m : ℕ)
    (g τ : K) := separatedOrder A Y H m g τ ^ 2 + separatedOrder A Y H m g τ

variable [IsUltrametricDist K] {a b : PowerSeries K}

def boxCode (a : PowerSeries K) (r : K) (Y : ι → PowerSeries K) (H : Finset ι)
    (m n : ℕ) (g τ : K) (x : BoxIndex m n → integers K) :=
  endCode (coefficientBox a r x) Y H m g τ

variable [CharP K 2]

omit [IsUltrametricDist K] in
theorem endCode_order {A : ℕ → PowerSeries K} {l : ι → List K}
    (hl : ∀ i ∈ H, ↑(l i) = separatedRoots g τ A m (Y i)) :
    endCode A Y H m g τ = (∑ i ∈ H, orient (l i))^2 + ∑ i ∈ H, orient (l i) :=
  orient_sum_perm (u:=fun i => wildList (separatedSeries g τ A m (Y i)) g m)
    (v:=l) (fun i hi => (hl i hi).symm)

theorem boxCode_iff :
    HasAS (boxCode a r Y H m n g τ) ↔ SeparatedBoxSplits a r Y H m n g τ := by
  constructor
  · rintro ⟨F,hF,h⟩
    exact ⟨F,hF,fun x _ hl => (h x).trans (endCode_order hl)⟩
  rintro ⟨F,hF,h⟩
  refine ⟨F,hF,?_⟩
  intro x
  exact h x (fun i => wildList (separatedSeries g τ (coefficientBox a r x) m (Y i)) g m)
    (fun _ _ => rfl)

omit [IsUltrametricDist K] [CharP K 2] in
theorem endCode_empty (A : ℕ → PowerSeries K) (Y : ι → PowerSeries K) (m : ℕ) (g τ : K) :
    endCode A Y ∅ m g τ = 0 := by simp [endCode,separatedOrder]

end CP20.Tate
