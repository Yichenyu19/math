import CP20.HenselCount

/-!
# Choosing a divisor of medium degree and summing its fibers
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Separation
open Classes Divisor
variable {K : Type} [Field K] {D H j : ℕ} {M F S Y : K[X]} {Q : K[X][X]}

theorem choose_medium {M : K[X]} (hm : M.Monic) (hd : 4*H ≤ D) (hh : H ≤ M.natDegree)
    (h : ∀ P ∈ primes M, 2*P.natDegree ≤ D) :
    ∃ B : K[X], B.Monic ∧ B ∣ M ∧ H ≤ B.natDegree ∧ 2*B.natDegree ≤ D := by
  by_cases hw : 2*M.natDegree ≤ D
  · exact ⟨M,hm,dvd_refl _,hh,hw⟩
  have nh : ¬IsUnit M := fun hu => by have := natDegree_eq_zero_of_isUnit hu;omega
  obtain ⟨P,hp⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hm.ne_zero nh
  have he : P ∈ primes M := Multiset.mem_toFinset.mpr hp
  obtain ⟨hi,hp',hp''⟩ := (mem_primes hm.ne_zero).mp he
  by_cases hv : H ≤ P.natDegree
  · exact ⟨P,hp',hp'',hv,h P he⟩
  obtain ⟨A,ha⟩ := hp''
  have hm' := hp'.of_mul_monic_left (ha ▸ hm : (P*A).Monic)
  have he' := hp'.natDegree_mul hm'
  rw [← ha] at he'
  have hdv : A ∣ M := by rw [ha]; exact dvd_mul_left _ _
  have hl := hi.natDegree_pos
  have hl' : A.natDegree < M.natDegree := by omega
  obtain ⟨B,hB,hB',hh',hw'⟩ := choose_medium hm' hd (by omega)
    (fun L hL => h L (by
      obtain ⟨i,l,d⟩ := (mem_primes hm'.ne_zero).mp hL
      exact (mem_primes hm.ne_zero).mpr ⟨i,l,d.trans hdv⟩))
  exact ⟨B,hB,hB'.trans hdv,hh',hw'⟩
termination_by M.natDegree

def SmoothSquare (Q : K[X][X]) (S : K[X]) (H : ℕ) (Y : K[X]) : Prop :=
  ∃ M : K[X], M.Monic ∧ H ≤ M.natDegree ∧ M^2 ∣ Q.eval Y ∧
    IsCoprime M ((derivative Q).eval Y * S)

def Medium (Q : K[X][X]) (S : K[X]) (j : ℕ) (Y : K[X]) : Prop :=
  ∃ M : K[X], M.Monic ∧ M.natDegree = j ∧ M^2 ∣ Q.eval Y ∧
    IsCoprime M ((derivative Q).eval Y * S)

theorem small_or_large (hd : 4*H ≤ D) (h : SmoothSquare Q S H Y)
    (hl : ¬ LargeRepeated Q S D Y) : ∃ j ∈ Finset.Icc H (D/2), Medium Q S j Y := by
  obtain ⟨A,hm,hh,hv,hc⟩ := h
  have hf (P : K[X]) (hp : P ∈ primes A) : 2*P.natDegree ≤ D := by
    obtain ⟨hi,hp',hdv⟩ := (mem_primes hm.ne_zero).mp hp
    exact le_of_not_ge (fun he => hl ⟨P,hp',hi,he,(pow_dvd_pow_of_dvd hdv 2).trans hv,
      hc.of_isCoprime_of_dvd_left hdv⟩)
  obtain ⟨B,hb,hb',h1,h2⟩ := choose_medium hm hd hh hf
  exact ⟨_,Finset.mem_Icc.mpr ⟨h1,by omega⟩,B,hb,rfl,(pow_dvd_pow_of_dvd hb' 2).trans hv,
    hc.of_isCoprime_of_dvd_left hb'⟩

variable [Fintype K]

theorem medium_degree (hq : Q.IsPrimitive) (hs : S.Monic)
    (hd : 2*j ≤ D) (hh : H ≤ j) (T : Finset K[X]) (ht : ∀ Y ∈ T, Y ∈ progression F S D)
    (h : ∀ Y ∈ T, Medium Q S j Y) :
    T.card ≤ (Q.natDegree+1)^D * Fintype.card K ^ (D-H) := by
  let C (M Y : K[X]) := M^2 ∣ Q.eval Y ∧ IsCoprime M ((derivative Q).eval Y * S)
  have hM : T.card ≤ (monics K j).card *
      ((Q.natDegree+1)^j * Fintype.card K ^ (D-2*j)) := by
    refine finite_cover T (monics K j) C ?_ ?_
    · intro Y hy
      obtain ⟨M,hm,he,hw,hc⟩ := h Y hy
      exact ⟨M,mem_monics.mpr ⟨hm,he⟩,hw,hc⟩
    intro M hm
    obtain ⟨hm',he⟩ := mem_monics.mp hm
    rcases (T.filter (C M)).eq_empty_or_nonempty with ha|⟨a,ha⟩
    · rw [ha,Finset.card_empty]; exact Nat.zero_le _
    have hc : IsCoprime S M := (Finset.mem_filter.mp ha).2.2.of_mul_right_right.symm
    rw [← he]
    exact small_fixed hq hs hm' hc (by rwa [he]) _
      (fun Y hy => ht Y (Finset.mem_filter.mp hy).1)
      (fun _ hy => (Finset.mem_filter.mp hy).2.1)
      (fun _ hy => (Finset.mem_filter.mp hy).2.2.of_mul_right_left)
  rw [card_monics,mul_left_comm,← pow_add] at hM
  exact hM.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
    (Nat.pow_le_pow_right Fintype.card_pos (by omega)))

theorem medium_bound (hq : Q.IsPrimitive) (hs : S.Monic)
    (hd : 4*H ≤ D) (T : Finset K[X]) (ht : ∀ Y ∈ T, Y ∈ progression F S D)
    (h : ∀ Y ∈ T, SmoothSquare Q S H Y) (hl : ∀ Y ∈ T, ¬LargeRepeated Q S D Y) :
    T.card ≤ (D+1) * ((Q.natDegree+1)^D * Fintype.card K ^ (D-H)) := by
  have hI : (Finset.Icc H (D/2)).card ≤ D+1 := by rw [Nat.card_Icc];omega
  refine le_trans ?_ (Nat.mul_le_mul_right _ hI)
  refine finite_cover T _ (Medium Q S) (fun Y hy => small_or_large hd (h Y hy) (hl Y hy)) ?_
  intro j hj
  obtain ⟨hj',hj''⟩ := Finset.mem_Icc.mp hj
  exact medium_degree hq hs (j:=j) (by omega) hj' _ (fun Y hy => ht Y (Finset.mem_filter.mp hy).1)
    (fun _ hy => (Finset.mem_filter.mp hy).2)

end CP20.Separation
