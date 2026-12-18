import CP20.Middle

/-!
# A middle estimate for the quadratic tuple

The number of degrees spent on all columns may be as high as the
dimension of the progression. Only the distinguished column's local
admissibility is used. The requirement X | S applies when there is
another column (the resultant is supported at X).
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Quadratic
open Divisor Classes
variable {K ι : Type} [Field K] [Fintype K] [CharP K 2] [Fintype ι]

theorem middle_head {F S : K[X]} {D j : ℕ} (hs : S.Monic)
    (hn : 0 < F.natDegree) (hw : S.natDegree + D ≤ F.natDegree)
    {a : K} (ha : a ≠ 0) (had : IsCoprime S (value F a))
    {c : ι → K} (hc : ∀ i, c i ≠ 0) (hneq : ∀ i, c i ≠ a)
    (hx : ∀ _ : ι, X ∣ S) {t : ι → ℕ} (ht : j + ∑ i, t i ≤ D) :
    (Fintype.card K:ℤ)^j *
      |∑ Y ∈ progression F S D, B (normalize (value Y a)) j * profileB (normalized c Y) t| ≤
      (Fintype.card K:ℤ)*2^(j+(S.natDegree+∑ i, t i))*(Fintype.card K:ℤ)^D *
        2^(Fintype.card ι*(2*F.natDegree)) := by
  have hf : F ≠ 0 := fun he => by rw [he,natDegree_zero] at hn;omega
  rw [← Nat.cast_pow (Fintype.card K) D, ← card_progression F hs.ne_zero D]
  refine sieve_bound_weight _ _ (fun Y _ => normalized_monic hc Y) _ _ ?_
    (pow_nonneg (Int.natCast_nonneg _) _) (by positivity) ?_
  · intro Y hY
    have hy := (degree_and_lead hf hs.ne_zero hw hY).1
    simp only [normalized_degree hc (show 0 < Y.natDegree by rwa [hy]),hy,
      Finset.sum_const,Finset.card_univ,smul_eq_mul,le_refl]
  · intro M hM
    obtain ⟨hm,hdeg⟩ := choice_props hM
    have hh : (S*∏ i, M i).natDegree = S.natDegree+∑ i, t i := by
      rw [hs.natDegree_mul hm,hdeg]
    rw [← hh]
    refine refined_B_bound hs (hs.mul hm) (dvd_mul_right _ _) (by omega)
      (fun Y => dividesAll (normalized c Y) M)
      (fun _ _ h => stable_divisors h) ha ?_
    intro Y hY hdiv
    have hy := coprime_in_class hs.ne_zero had hY
    refine hy.mul_left (IsCoprime.prod_left fun i _ => ?_)
    exact (pair_coprime (hneq i) (hy.of_isCoprime_of_dvd_left (hx i))).of_isCoprime_of_dvd_left
      ((normalize_associated _).dvd_iff_dvd_right.mp (hdiv i))

theorem middle_range {F S : K[X]} {D : ℕ} (hs : S.Monic)
    (hn : 0 < F.natDegree) (hw : S.natDegree + D ≤ F.natDegree)
    {c : ι → K} (hc : ∀ i, c i ≠ 0) (hinj : Function.Injective c)
    (i : ι) (had : IsCoprime S (value F (c i))) (hx : ∀ k, k ≠ i → X ∣ S)
    {j : ι → ℕ} (hj : (∑ k, j k) ≤ D) :
    (Fintype.card K:ℤ)^(j i) *
      |∑ Y ∈ progression F S D, profileB (normalized c Y) j| ≤
      (Fintype.card K:ℤ)*2^(S.natDegree+∑ k, j k)*(Fintype.card K:ℤ)^D *
        2^((Fintype.card ι-1)*(2*F.natDegree)) := by
  let R := (Finset.univ : Finset ι).erase i
  let d : ↥R → K := fun k => c k.val
  let t : ↥R → ℕ := fun k => j k.val
  have hne : ∀ k : ↥R, k.val ≠ i := fun k => (Finset.mem_erase.mp k.property).1
  have hc' : Fintype.card ↥R = Fintype.card ι - 1 := by
    unfold R
    rw [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
  have he : j i + (∑ k, t k) = ∑ k, j k := by
    rw [show (∑ k, t k) = ∑ k ∈ R, j k from Finset.sum_coe_sort R j]
    exact Finset.add_sum_erase _ _ (Finset.mem_univ i)
  have hp (Y : K[X]) : profileB (normalized c Y) j =
      B (normalize (value Y (c i))) (j i)*profileB (normalized d Y) t := by
    have h : profileB (normalized d Y) t = ∏ k ∈ R, B (normalized c Y k) (j k) :=
      Finset.prod_coe_sort R (fun k => B (normalized c Y k) (j k))
    rw [h]
    exact (Finset.mul_prod_erase _ (fun k => B (normalized c Y k) (j k))
      (Finset.mem_univ i)).symm
  have h := middle_head hs hn hw (hc i) had (c:=d) (fun k => hc k.val)
    (fun k h => hne k (hinj h)) (fun k => hx _ (hne k)) (j:=j i) (t:=t) (he.le.trans hj)
  rw [hc',show j i+(S.natDegree+∑ k, t k) = S.natDegree+∑ k, j k by omega] at h
  simp_rw [hp]
  exact h

/-- Reflection in a binary relation changes the sum by a constant
sign. Thus the budget condition can be imposed *after* reflection. -/
theorem balanced_middle {F S : K[X]} {D f : ℕ} (hs : S.Monic)
    (hn : 0 < F.natDegree) (hw : S.natDegree + D ≤ F.natDegree)
    (hq : Fintype.card K = 2^f) {c : ι → K} (hc : ∀ i, c i ≠ 0)
    (hinj : Function.Injective c) {H : Finset ι} (hr : ∑ i ∈ H, (c i)⁻¹ = 0)
    (i : ι) (had : IsCoprime S (value F (c i))) (hx : ∀ k, k ≠ i → X ∣ S)
    {j : ι → ℕ} (hj : (∑ k, j k) ≤ D) (hji : 0 < j i) :
    (Fintype.card K:ℤ)^(j i - 1) *
      |∑ Y ∈ progression F S D, profileB (normalized c Y)
        (high (fun _ => 2*F.natDegree) H j)| ≤
      ((2:ℤ)^(1+2*(Fintype.card ι-1)))^F.natDegree * (Fintype.card K:ℤ)^D := by
  have hf : F ≠ 0 := fun he => by rw [he,natDegree_zero] at hn;omega
  have he : ∀ Y ∈ progression F S D, profileB (normalized c Y)
      (high (fun _ => 2*F.natDegree) H j) =
      (-1:ℤ)^(H.card*f*(F.natDegree/2))*profileB (normalized c Y) j := by
    intro Y hY
    have hy := (degree_and_lead hf hs.ne_zero hw hY).1
    have hn' : 0 < Y.natDegree := by rwa [hy]
    rw [← hy,← relation_product hn' hq hc hr]
    have ht : ∀ k ∈ H, j k ≤ (normalized c Y k).natDegree := by
      intro k _
      have hk : j k ≤ ∑ l, j l := Finset.single_le_sum (f:=j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)
      rw [normalized_degree hc hn']
      omega
    have h := profile_complement (normalized_monic hc Y) (H:=H) (t:=j)
      (fun k _ => normalized_squarefree hc Y k) ht
    simp_rw [normalized_degree hc hn'] at h
    exact h
  rw [Finset.sum_congr rfl he, ← Finset.mul_sum,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have hq' : 0 < (Fintype.card K:ℤ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  apply le_of_mul_le_mul_left _ hq'
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hji]
  refine (middle_range hs hn hw hc hinj i had hx hj).trans ?_
  have ht : (2:ℤ)^(S.natDegree+∑ k, j k) ≤ 2^F.natDegree :=
    pow_le_pow_right₀ (by decide) (by omega)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht hq'.le) (pow_nonneg hq'.le D))
    (pow_nonneg (by decide : (0:ℤ) ≤ 2) _)).trans_eq ?_
  rw [← pow_mul,show (1+2*(Fintype.card ι-1))*F.natDegree =
    F.natDegree+(Fintype.card ι-1)*(2*F.natDegree) by ring,pow_add]
  ring

end CP20.Quadratic
