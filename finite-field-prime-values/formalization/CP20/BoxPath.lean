import CP20.RawLines

/-!
# Simultaneous analytic pullback of all free coefficient slots
-/
noncomputable section
open PowerSeries
namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {m n : ℕ} {r : K} {a : PowerSeries K} {A : K → ℕ → PowerSeries K}

def boxPath (h : LocalTest A a m) (hr : ‖r‖ ≤ 1) (x : K) (i : BoxIndex m n) : integers K :=
  if hx : ‖x‖ ≤ 1 then
    ⟨rawLine r (coeff 0 (A x i.1.val)) (coeff 1 (A x i.1.val)) i.2.val,
      raw_bounded hr (h.bounded x hx _ (by have := i.1.isLt;omega) 0)
        (h.bounded x hx _ (by have := i.1.isLt;omega) 1) _⟩
  else 0

theorem boxPath_on (h : LocalTest A a m) (hr : ‖r‖ ≤ 1) {x : K} (hx : ‖x‖ ≤ 1)
    (i : BoxIndex m n) :
    (boxPath h hr x i : K) =
      rawLine r (coeff 0 (A x i.1.val)) (coeff 1 (A x i.1.val)) i.2.val := by
  rw [boxPath,dite_eq_left hx]

theorem boxPath_analytic [CompleteSpace K] [IsAlgClosed K] [CharP K 2]
    (h : LocalTest A a m) (hr : ‖r‖ ≤ 1) (i : BoxIndex m n) :
    IntegralAnalytic (fun x : Unit → integers K => (boxPath h hr (x ()) i:K)) := by
  obtain ⟨p,hp⟩ := h.raw_poly r i.1.val (by have := i.1.isLt;omega) i.2.val
  have he (x : Unit → integers K) : (boxPath h hr (x ()) i:K) = p.eval (x ():K) := by
    rw [boxPath_on h hr (x ()).property,hp]
  simp only [he]
  apply analytic_polynomial_line
  intro x hx
  rw [← hp,← boxPath_on h hr hx i]
  exact (boxPath h hr x i).property

theorem boxPath_realizes (h : LocalTest A a m) (hr : ‖r‖ ≤ 1)
    (hn : 2 ≤ n) {x : K} (hx : ‖x‖ ≤ 1) (k : ℕ) (hk : k ≤ m) :
    coefficientBox a r (boxPath (n:=n) h hr x) k = A x k := by
  rcases hk.eq_or_lt with rfl | hk'
  · rw [box_leading,h.leading]
  rw [coefficientBox,ite_eq_right hk'.ne]
  split
  next hi =>
    conv_rhs => rw [h.affine hk' x]
    exact raw_expand hn _ _ _ (fun j => boxPath_on h hr hx (⟨k,hi⟩,j))
  next hi => exact (h.gap x k (by omega) hk').symm

omit [IsUltrametricDist K] in
theorem merged_roots_congr {B D : ℕ → PowerSeries K} (h : ∀ k ≤ m, B k = D k)
    (g δ : K) (Y : PowerSeries K) :
    mergedRoots g δ B m Y = mergedRoots g δ D m Y := by
  have he : commonSeries (g^2) B (twoCentre δ) m = commonSeries (g^2) D (twoCentre δ) m := by
    exact Finset.sum_congr rfl (fun k hk => by rw [h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))])
  rw [mergedRoots,mergedRoots,mergedSeries,mergedSeries,he]

end CP20.Tate
