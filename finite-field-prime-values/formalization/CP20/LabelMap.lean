import CP20.Labels

/-!
# Projection between the actual admitted labels (§1)

The base class is a fixed leading coefficient (and optionally a
common fixed initial segment). The base low modulus is 1. Projection
is independent of the choice of representative.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Classes
variable {K : Type} [Field K] [Fintype K]

abbrev Data (Q : K[X][X]) (F S : K[X]) (D b : ℕ) :=
  ↥(labels Q F 1 S D b)

variable {Q : K[X][X]} {F S T : K[X]} {D b m : ℕ}

theorem representative_exists (a : Data Q F S D b) :
    ∃ Y ∈ inputs Q F 1 S D, label 1 S D b Y = a.val :=
  Finset.mem_image.mp a.property

def representative (a : Data Q F S D b) : K[X] :=
  Classical.choose (representative_exists a)

theorem representative_spec (a : Data Q F S D b) :
    representative a ∈ inputs Q F 1 S D ∧ label 1 S D b (representative a) = a.val :=
  Classical.choose_spec (representative_exists a)

theorem forget_inputs {Y : K[X]} (hy : Y ∈ inputs Q F 1 (S*T) D) :
    Y ∈ inputs Q F 1 S D := by
  obtain ⟨h,hc⟩ := Finset.mem_filter.mp hy
  rw [one_mul] at hc
  exact Finset.mem_filter.mpr ⟨h,by rw [one_mul]; exact (IsCoprime.mul_left_iff.mp hc).1⟩

omit [Fintype K] in
theorem forget_label {Y Z : K[X]} (hs : S.Monic) (ht : T.Monic) (hw : b+m ≤ D)
    (h : label 1 (S*T) D (b+m) Y = label 1 (S*T) D (b+m) Z) :
    label 1 S D b Y = label 1 S D b Z := by
  simp only [label,one_mul,natDegree_one,zero_add,Prod.mk.injEq] at h ⊢
  refine ⟨(mod_iff hs).mpr ((dvd_mul_right S T).trans ((mod_iff (hs.mul ht)).mp h.1)),?_⟩
  funext i
  have h' : Y.coeff (D-(b+m)+(Fin.natAdd m i).val) = Z.coeff (D-(b+m)+(Fin.natAdd m i).val) :=
    congrFun h.2 (Fin.cast (Nat.add_comm m b) (Fin.natAdd m i))
  rwa [show D-(b+m)+(Fin.natAdd m i).val = D-b+i.val by simp;omega] at h'

def project (a : Data Q F (S*T) D (b+m)) : Data Q F S D b :=
  ⟨label 1 S D b (representative a),
    Finset.mem_image.mpr ⟨_,forget_inputs (representative_spec a).1,rfl⟩⟩

theorem project_spec (a : Data Q F (S*T) D (b+m)) (hs : S.Monic) (ht : T.Monic)
    (hw : b+m ≤ D) {Y : K[X]} (hy : label 1 (S*T) D (b+m) Y = a.val) :
    (project a : Data Q F S D b).val = label 1 S D b Y :=
  forget_label hs ht hw ((representative_spec a).2.trans hy.symm)

theorem old_label_inputs (a : Data Q F S D b) (hs : S.Monic) (hw : b+S.natDegree ≤ D) :
    ((inputs Q F 1 (S*T) D).filter (fun Y => label 1 S D b Y = a.val)) =
      inputs Q (representative a) S T (D-b-S.natDegree) := by
  have hf := label_fiber monic_one hs hw (representative_spec a).1
  rw [(representative_spec a).2,one_mul] at hf
  change _ = (progression (representative a) S (D-b-S.natDegree)).filter
    (fun Y => IsCoprime (S*T) (Q.eval Y))
  rw [← hf]
  ext Y
  rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
  constructor
  · rintro ⟨hy,he⟩
    refine ⟨⟨forget_inputs hy,he⟩,?_⟩
    have h := (Finset.mem_filter.mp hy).2
    rwa [one_mul] at h
  · rintro ⟨⟨hy,he⟩,hc⟩
    exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,by rwa [one_mul]⟩,he⟩

end CP20.Classes
