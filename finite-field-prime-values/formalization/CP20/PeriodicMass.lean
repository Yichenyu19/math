import CP20.GoodModulus

/-!
# Counting simultaneous modular conditions

A condition P is periodic mod M exactly when membership is stable under
congruence mod M. All counts below refer to actual finite polynomials.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Classes
variable {K : Type} [Field K] [Fintype K]

def Period (M : K[X]) (P : K[X] → Prop) : Prop := ∀ Y Z, M ∣ Y-Z → (P Y ↔ P Z)

def mass (M : K[X]) (P : K[X] → Prop) := ((short K M.natDegree).filter P).card

omit [Fintype K] in
theorem eval_period (M : K[X]) (Q : K[X][X]) : Period M (fun Y => M ∣ Q.eval Y) :=
  fun Y Z hd => dvd_iff_dvd_of_dvd_sub (hd.trans (sub_dvd_eval_sub Y Z Q))

theorem period_count {F S M : K[X]} {D : ℕ} (hs : S.Monic) (hm : M.Monic)
    (hc : IsCoprime S M) (hd : M.natDegree ≤ D) {P : K[X] → Prop} (hp : Period M P) :
    ((progression F S D).filter P).card = mass M P * Fintype.card K ^ (D-M.natDegree) := by
  let π := fun Y => Y %ₘ M
  let A := (progression F S D).filter P
  let B := (short K M.natDegree).filter P
  have hf : ∀ Y ∈ A, π Y ∈ B := by
    intro Y hy
    exact Finset.mem_filter.mpr ⟨short_mod hm Y,(hp _ _ (dvd_modByMonic_sub Y M)).mpr
      (Finset.mem_filter.mp hy).2⟩
  have hg : ∀ Z ∈ B, (A.filter fun Y => π Y = Z).card = Fintype.card K ^ (D-M.natDegree) := by
    intro Z hz
    obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
    have hiff (Y : K[X]) : π Y = Z ↔ M ∣ Y-Z := by
      rw [← mod_iff hm,short_mod_eq hm hz]
    have hset : A.filter (fun Y => π Y = Z) =
        (progression F S D).filter (fun Y => M ∣ Y-Z) := by
      ext Y
      simp only [A,Finset.mem_filter,hiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(hp _ _ h.2).mpr hz'⟩,h.2⟩⟩
    rw [hset]
    exact residue_card hs hm hc hd id (fun _ _ => Iff.rfl) Z
  change A.card = B.card * _
  rw [Finset.card_eq_sum_card_fiberwise (s:=A) (t:=B) (f:=π) (fun _ hy => hf _ hy),
    Finset.sum_congr rfl hg,Finset.sum_const,smul_eq_mul]

theorem mass_mul {M N : K[X]} (hm : M.Monic) (hn : N.Monic) (hc : IsCoprime M N)
    {P Q : K[X] → Prop} (hp : Period M P) (hq : Period N Q) :
    mass (M*N) (fun Y => P Y ∧ Q Y) = mass M P * mass N Q := by
  let A := (short K (M*N).natDegree).filter fun Y => P Y ∧ Q Y
  let B := (short K M.natDegree).filter P
  let π := fun Y => Y %ₘ M
  have hf : ∀ Y ∈ A, π Y ∈ B := by
    intro Y hy
    exact Finset.mem_filter.mpr ⟨short_mod hm Y,(hp _ _ (dvd_modByMonic_sub Y M)).mpr
      (Finset.mem_filter.mp hy).2.1⟩
  have hg : ∀ Z ∈ B, (A.filter fun Y => π Y = Z).card = mass N Q := by
    intro Z hz
    obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
    have hiff (Y : K[X]) : π Y = Z ↔ M ∣ Y-Z := by
      rw [← mod_iff hm,short_mod_eq hm hz]
    have hd : Z.degree < (↑(M.natDegree+N.natDegree) : WithBot ℕ) :=
      (mem_short.mp hz).trans_le (by exact_mod_cast (Nat.le_add_right M.natDegree N.natDegree))
    have hset : A.filter (fun Y => π Y = Z) = (progression Z M N.natDegree).filter Q := by
      ext Y
      simp only [A,Finset.mem_filter,hiff,mem_short,hm.natDegree_mul hn,mem_progression hm.ne_zero]
      constructor
      · rintro ⟨⟨hy,_,hy'⟩,hdv⟩
        exact ⟨⟨hdv,(degree_sub_le _ _).trans_lt (max_lt hy hd)⟩,hy'⟩
      · rintro ⟨⟨hdv,hh⟩,hy⟩
        have he := (degree_add_le (Y-Z) Z).trans_lt (max_lt hh hd)
        rw [sub_add_cancel] at he
        exact ⟨⟨he,(hp _ _ hdv).mpr hz',hy⟩,hdv⟩
    rw [hset,period_count hm hn hc le_rfl hq,Nat.sub_self,pow_zero,mul_one]
  have ha : mass (M*N) (fun Y => P Y ∧ Q Y) = A.card := by
    apply congrArg Finset.card
    ext Y
    simp only [A,Finset.mem_filter]
  rw [ha,Finset.card_eq_sum_card_fiberwise (s:=A) (t:=B) (f:=π) (fun _ hy => hf _ hy),
    Finset.sum_congr rfl hg,Finset.sum_const,smul_eq_mul]
  rfl

variable {ι : Type}

omit [Fintype K] in
theorem prod_period {M : ι → K[X]} {P : ι → K[X] → Prop}
    (hp : ∀ i, Period (M i) (P i)) (A : Finset ι) :
    Period (∏ i ∈ A, M i) (fun Y => ∀ i ∈ A, P i Y) := by
  intro Y Z h
  exact forall_congr' fun i => forall_congr' fun hi =>
    hp i Y Z ((Finset.dvd_prod_of_mem M hi).trans h)

theorem mass_prod {M : ι → K[X]} (hm : ∀ i, (M i).Monic)
    (hc : Pairwise (fun i j => IsCoprime (M i) (M j))) {P : ι → K[X] → Prop}
    (hp : ∀ i, Period (M i) (P i)) (A : Finset ι) :
    mass (∏ i ∈ A, M i) (fun Y => ∀ i ∈ A, P i Y) = ∏ i ∈ A, mass (M i) (P i) := by
  induction A using Finset.induction_on with
  | empty => simp [mass,card_short]
  | @insert i A hi ih =>
    have hm' := monic_prod_of_monic A M (fun j _ => hm j)
    have hc' : IsCoprime (M i) (∏ j ∈ A, M j) :=
      IsCoprime.prod_right fun j hj => hc (fun h => hi (h.symm ▸ hj))
    simp only [Finset.prod_insert hi,Finset.forall_mem_insert]
    rw [mass_mul (hm i) hm' hc' (hp i) (prod_period hp A),ih]

end CP20.Classes
