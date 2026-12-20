import CP20.CRT

/-!
# Counting admissible class refinements, top and bottom simultaneously

Within a fixed class of free dimension D we retain m more leading
coefficients and replace S by ST. The label is the actual residue
modulo ST and the m new coefficients. Every nonempty fiber is an
entire progression, not just equinumerous to one.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Classes
variable {K : Type} [Field K] [Fintype K]

def label (S T : K[X]) (D m : ℕ) (Y : K[X]) : K[X] × (Fin m → K) :=
  (Y %ₘ (S*T), fun i => Y.coeff (S.natDegree+D-m+i.val))

def labels (Q : K[X][X]) (F S T : K[X]) (D m : ℕ) :=
  (inputs Q F S T D).image (label S T D m)

theorem label_fiber {Q : K[X][X]} {F Y S T : K[X]} {D m : ℕ}
    (hs : S.Monic) (ht : T.Monic) (hw : m+T.natDegree ≤ D)
    (hy : Y ∈ inputs Q F S T D) :
    ((inputs Q F S T D).filter (fun Z => label S T D m Z = label S T D m Y)) =
      progression Y (S*T) (D-m-T.natDegree) := by
  obtain ⟨hY,hc⟩ := Finset.mem_filter.mp hy
  have hdeg : (S*T).natDegree + (D-m-T.natDegree) = S.natDegree+D-m := by
    rw [hs.natDegree_mul ht];omega
  ext Z
  rw [inputs,Finset.mem_filter,Finset.mem_filter,mem_class_iff (hs.mul ht).ne_zero,hdeg,
    label,label,Prod.mk.injEq,mod_iff (hs.mul ht)]
  constructor
  · rintro ⟨⟨hz,_⟩,h,h'⟩
    refine ⟨h,fun j hj => ?_⟩
    by_cases hk : S.natDegree+D ≤ j
    · exact same_top hs.ne_zero hz hY j hk
    · let i : Fin m := ⟨j-(S.natDegree+D-m),by omega⟩
      have hi : S.natDegree+D-m+i.val = j := by dsimp [i];omega
      have hh : Z.coeff (S.natDegree+D-m+i.val) = Y.coeff (S.natDegree+D-m+i.val) :=
        congrFun h' i
      rwa [hi] at hh
  · rintro ⟨h,htop⟩
    obtain ⟨hy,hy'⟩ := (mem_class_iff hs.ne_zero).mp hY
    have hd : S ∣ Z-F := by simpa using dvd_add ((dvd_mul_right S T).trans h) hy
    exact ⟨⟨(mem_class_iff hs.ne_zero).mpr ⟨hd,fun j hj =>
      (htop j (by omega)).trans (hy' j hj)⟩,(eval_coprime_iff Q h).mpr hc⟩,
      h,funext fun i => htop _ (by omega)⟩

/-- Exact number of occupied admissible refinements, independent of the
representative F and the former leading coefficients. -/
theorem labels_card {Q : K[X][X]} {F S T : K[X]} {D m : ℕ}
    (hs : S.Monic) (ht : T.Monic) (ha : IsCoprime S (Q.eval F))
    (hw : m+T.natDegree ≤ D) :
    (labels Q F S T D m).card =
      localProduct Q S T * Fintype.card K ^ (m+T.natDegree-(fresh S T).natDegree) := by
  let C := inputs Q F S T D
  let π := label S T D m
  have hf : ∀ u ∈ C.image π, (C.filter fun Z => π Z = u).card =
      Fintype.card K ^ (D-m-T.natDegree) := by
    intro u hu
    obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp hu
    exact congrArg Finset.card (label_fiber hs ht hw hy) |>.trans
      (card_progression _ (hs.mul ht).ne_zero _)
  have hh := Finset.card_eq_sum_card_fiberwise (s:=C) (t:=C.image π)
    (f:=π) (fun _ hy => Finset.mem_image_of_mem _ hy)
  rw [Finset.sum_congr rfl hf,Finset.sum_const,smul_eq_mul] at hh
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (Fintype.card_pos (α:=K)) (D-m-T.natDegree))
  change (C.image π).card * _ = _
  have hd := natDegree_le_of_dvd (fresh_props S ht).2.1 ht.ne_zero
  rw [← hh]
  unfold C
  rw [inputs_card hs ht ha (by omega),fresh_count Q S ht,mul_assoc,← pow_add,
    show m+T.natDegree-(fresh S T).natDegree+(D-m-T.natDegree) = D-(fresh S T).natDegree by omega]

theorem labels_positive {Q : K[X][X]} {F S T : K[X]} {D m : ℕ}
    (hq : Q.IsPrimitive) (hl : Q.natDegree < Fintype.card K)
    (hs : S.Monic) (ht : T.Monic) (ha : IsCoprime S (Q.eval F))
    (hw : m+T.natDegree ≤ D) : 0 < (labels Q F S T D m).card := by
  rw [labels_card hs ht ha hw]
  exact Nat.mul_pos (localProduct_pos hq hl _ ht) (pow_pos Fintype.card_pos _)

end CP20.Classes
