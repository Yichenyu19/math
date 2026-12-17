import GreavesOrderedPacketMeasure

/-! An actual ordered k-packet can also be summed directly over
injective maps Fin k → retained primes. This equivalence is needed
when using one fixed ambient tuple and varying its Möbius subset. -/

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Topology ENNReal NNReal

namespace GreavesMertens

noncomputable def tuplePrimeSet {S : Finset ℕ} {k : ℕ} (z : Fin k → S) : Finset ℕ :=
  Finset.univ.image (fun i => (z i).val)

noncomputable def orderedTupleEquiv (S : Finset ℕ) (k : ℕ) :
    (↥(S.powersetCard k) × Equiv.Perm (Fin k)) ≃
      {z : Fin k → S // Function.Injective z} := by
  classical
  let labels (v : ↥(S.powersetCard k) × Equiv.Perm (Fin k)) (i : Fin k) :=
    orderedLabels v.1.val (Finset.mem_powersetCard.mp v.1.property).2 v.2 i
  let enc (v : ↥(S.powersetCard k) × Equiv.Perm (Fin k)) (i : Fin k) : S :=
    ⟨labels v i,(Finset.mem_powersetCard.mp v.1.property).1
      (((v.1.val.orderIsoOfFin (Finset.mem_powersetCard.mp v.1.property).2) (v.2 i)).property)⟩
  have hInj v : Function.Injective (enc v) := fun i j e =>
    orderedLabels_injective v.1.val (Finset.mem_powersetCard.mp v.1.property).2 v.2
      (congrArg (fun p : S => p.val) e)
  have hPic v : tuplePrimeSet (enc v) = v.1.val :=
    orderedLabels_range v.1.val (Finset.mem_powersetCard.mp v.1.property).2 v.2
  let encode (v : ↥(S.powersetCard k) × Equiv.Perm (Fin k)) :
      {z : Fin k → S // Function.Injective z} := ⟨enc v,hInj v⟩
  refine Equiv.ofBijective encode ⟨?_,?_⟩
  · rintro ⟨T,σ⟩ ⟨U,τ⟩ he
    have hEnc := congrArg Subtype.val he
    have hTU : T.val = U.val := (hPic (T,σ)).symm.trans ((congrArg tuplePrimeSet hEnc).trans (hPic (U,τ)))
    have hTU' : T=U := Subtype.ext hTU
    subst U
    congr 1
    apply Equiv.ext
    intro i
    apply (T.val.orderIsoOfFin (Finset.mem_powersetCard.mp T.property).2).injective
    exact Subtype.ext (congrArg (fun f : Fin k → S => (f i).val) hEnc)
  · intro z
    let T := tuplePrimeSet z.val
    have hz : Function.Injective (fun i => (z.val i).val) := fun i j he =>
      z.property (Subtype.ext he)
    have hT : T.card = k := by
      unfold T tuplePrimeSet
      rw [Finset.card_image_of_injective _ hz,Finset.card_univ,Fintype.card_fin]
    have hTS : T ⊆ S := by
      intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      exact (z.val i).property
    let T' : (S.powersetCard k : Finset (Finset ℕ)) := ⟨T,Finset.mem_powersetCard.mpr ⟨hTS,hT⟩⟩
    obtain ⟨σ,hσ⟩ := (orderedPacketFiberEquiv T hT).surjective
      ⟨(fun i => (z.val i).val),hz,rfl⟩
    refine ⟨(T',σ),Subtype.ext (funext fun i => Subtype.ext ?_)⟩
    exact congrArg (fun f : {f : Fin k → ℕ // Function.Injective f ∧ Finset.univ.image f = T} => f.val i) hσ

theorem orderedPacket_as_injective_tuples (S : Finset ℕ) (x : ℕ → ℝ) (k : ℕ)
    (f : Finset ℕ → ℝ) :
    let _ : Fintype {z : Fin k → S // Function.Injective z} := Fintype.ofFinite _
    orderedPacketPositiveMeasure S x k f =
      ∑ z : {z : Fin k → S // Function.Injective z},
        (f (tuplePrimeSet z.val)).toNNReal • finiteAtom (fun i => x ((z.val i).val)) := by
  classical
  intro inst
  let e := orderedTupleEquiv S k
  let g (z : {z : Fin k → S // Function.Injective z}) :=
    (f (tuplePrimeSet z.val)).toNNReal • finiteAtom (fun i => x ((z.val i).val))
  have hval (v : ↥(S.powersetCard k) × Equiv.Perm (Fin k)) :
      ∀ i, ((e v).val i).val =
        orderedLabels v.1.val (Finset.mem_powersetCard.mp v.1.property).2 v.2 i := by
    intro i
    rfl
  have hT (v : ↥(S.powersetCard k) × Equiv.Perm (Fin k)) :
      tuplePrimeSet (e v).val = v.1.val :=
    orderedLabels_range v.1.val (Finset.mem_powersetCard.mp v.1.property).2 v.2
  change orderedPacketPositiveMeasure S x k f = ∑ z, g z
  rw [← e.sum_comp g,Fintype.sum_prod_type]
  unfold orderedPacketPositiveMeasure finiteAtoms
  rw [Finset.univ_eq_attach]
  apply Finset.sum_congr rfl
  intro T hT'
  apply Finset.sum_congr rfl
  intro σ hσ
  change _ = g (e (T,σ))
  unfold g
  rw [hT (T,σ)]
  rfl

#print axioms orderedTupleEquiv
#print axioms orderedPacket_as_injective_tuples
end GreavesMertens
