import GreavesGuardSchedule

open Finset
open scoped BigOperators
namespace GreavesGuard
noncomputable section
set_option maxHeartbeats 1750000

def oneParents (Y : ℝ) (m : ℕ) : Finset ℕ := m.primeFactors.filter (fun p => Y < (p:ℝ) ∧ (p:ℝ) ≤ 2*Y)
def twoParents (Y : ℝ) (m : ℕ) : Finset (ℕ × ℕ) :=
  ((oneParents Y m).product (oneParents Y m)).filter (fun p => p.1 ≠ p.2)

theorem oneParents_spec {Y : ℝ} {m p : ℕ} (h : p ∈ oneParents Y m) :
    p.Prime ∧ p ∣ m ∧ m ≠ 0 ∧ Y < (p:ℝ) ∧ (p:ℝ) ≤ 2*Y := by
  have A := Finset.mem_filter.mp h
  exact ⟨(Nat.mem_primeFactors.mp A.1).1,(Nat.mem_primeFactors.mp A.1).2.1,
    (Nat.mem_primeFactors.mp A.1).2.2,A.2.1,A.2.2⟩

theorem twoParents_spec {Y : ℝ} {m : ℕ} {p : ℕ × ℕ} (h : p ∈ twoParents Y m) :
    p.1 ∈ oneParents Y m ∧ p.2 ∈ oneParents Y m ∧ p.1 ≠ p.2 := by
  have A := Finset.mem_filter.mp h
  exact ⟨(Finset.mem_product.mp A.1).1,(Finset.mem_product.mp A.1).2,A.2⟩

theorem mk_oneParents {Y : ℝ} {m p : ℕ} (hp : p.Prime) (hdiv : p ∣ m) (hm : 0 < m)
    (hy : Y < (p:ℝ)) (hz : (p:ℝ) ≤ 2*Y) : p ∈ oneParents Y m :=
  Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hdiv,hm.ne'⟩,hy,hz⟩

theorem mk_twoParents {Y : ℝ} {m : ℕ} {p q : ℕ} (hp : p ∈ oneParents Y m) (hq : q ∈ oneParents Y m)
    (hne : p ≠ q) : (p,q) ∈ twoParents Y m :=
  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hne⟩

theorem abs_int_sign_le_one (e : ℤ) : |e.sign| ≤ 1 := by
  by_cases h : e = 0
  · simp [h]
  · simp [Int.abs_sign_of_ne_zero h]

theorem abs_cast_int_sign_le_one (e : ℤ) : |(e.sign : ℝ)| ≤ 1 := by
  exact_mod_cast abs_int_sign_le_one e

def oneAllowance (N : ℕ) (cap : ℕ → ℝ) (d : ℕ) := cap d / (N : ℝ) + 1
def twoAllowance (N : ℕ) (cap : ℕ → ℝ) (d : ℕ) := cap d / ((N:ℝ)^2) + 1

def parentBudget (Y : ℝ) (N : ℕ) (cap : ℕ → ℝ) (m : ℕ) : ℝ :=
  (∑ p ∈ oneParents Y m, oneAllowance N cap (m/p)) +
    ∑ q ∈ twoParents Y m, twoAllowance N cap (m/(q.1*q.2))

def parentStep (Y : ℝ) (N : ℕ) (cap : ℕ → ℝ) (m d : ℕ) : ℝ :=
  (∑ p ∈ oneParents Y m, if m = d*p then oneAllowance N cap d else 0) +
    ∑ q ∈ twoParents Y m, if m = d*(q.1*q.2) then twoAllowance N cap d else 0

theorem only_matching_parent_sums (B m q : ℕ) (hq : 0 < q) (f : ℕ → ℝ)
    (hf : 0 ≤ f (m/q)) :
    (∑ i ∈ Finset.range B, if m = (i+1)*q then f (i+1) else 0) ≤ f (m/q) := by
  classical
  by_cases h : ∃ i ∈ Finset.range B, m = (i+1)*q
  · obtain ⟨i,hi,he⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [if_pos he,he,Nat.mul_div_cancel _ hq]
    · intro j hj hne
      apply if_neg
      intro he'
      have hh := Nat.eq_of_mul_eq_mul_right hq (he'.symm.trans he)
      omega
  · rw [Finset.sum_eq_zero]
    · exact hf
    · intro i hi
      exact if_neg (fun he => h ⟨i,hi,he⟩)

theorem sum_parentStep_le (Y : ℝ) (N B m : ℕ) (cap : ℕ → ℝ)
    (hn : ∀ n, 0 ≤ cap n) :
    (∑ i ∈ Finset.range B, parentStep Y N cap m (i+1)) ≤ parentBudget Y N cap m := by
  unfold parentStep parentBudget
  rw [Finset.sum_add_distrib,Finset.sum_comm,Finset.sum_comm (s := Finset.range B)]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro p hp
    exact only_matching_parent_sums B m p (oneParents_spec hp).1.pos _
      (add_nonneg (div_nonneg (hn _) (by positivity)) zero_le_one)
  · apply Finset.sum_le_sum
    intro q hq
    have h := twoParents_spec hq
    exact only_matching_parent_sums B m (q.1*q.2)
      (Nat.mul_pos (oneParents_spec h.1).1.pos (oneParents_spec h.2.1).1.pos) _
      (add_nonneg (div_nonneg (hn _) (by positivity)) zero_le_one)

theorem early_hit_indicator_le {D N : ℕ} {Y : ℝ} {g : Routing} (hg : Balanced D Y N g)
    {d m M : ℕ} (hd : 0 < d) (hdD : d ≤ D) (hm : d < m) (i : Fin M) :
    (if m = d ∨ m = d*(g d M i).1 ∨ m = d*(g d M i).2 ∨
      m = d*((g d M i).1*(g d M i).2) then (1:ℝ) else 0) ≤
    (∑ p ∈ oneParents Y m, if m = d*p ∧ ((g d M i).1 = p ∨ (g d M i).2 = p) then (1:ℝ) else 0) +
      ∑ q ∈ twoParents Y m,
        if m = d*(q.1*q.2) ∧ (g d M i).1*(g d M i).2 = q.1*q.2 then (1:ℝ) else 0 := by
  let u := (g d M i).1
  let v := (g d M i).2
  rcases hg.legal d hd hdD M i with ⟨hu,hv,huv,hu₁,hu₂,hv₁,hv₂,_⟩
  have hm₀ : 0 < m := by omega
  have hA : 0 ≤ ∑ p ∈ oneParents Y m,
      if m = d*p ∧ ((g d M i).1 = p ∨ (g d M i).2 = p) then (1:ℝ) else 0 :=
    Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  have hB : 0 ≤ ∑ q ∈ twoParents Y m,
      if m = d*(q.1*q.2) ∧ (g d M i).1*(g d M i).2 = q.1*q.2 then (1:ℝ) else 0 :=
    Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  split_ifs with he
  · rcases he with he|he|he|he
    · omega
    · have hx : u ∣ m := he.symm ▸ Nat.dvd_mul_left u d
      have huM := mk_oneParents hu hx hm₀ hu₁ hu₂
      have h := Finset.single_le_sum (f := fun p => if m = d*p ∧
        ((g d M i).1 = p ∨ (g d M i).2 = p) then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) huM
      have h1 : m = d*u ∧ ((g d M i).1 = u ∨ (g d M i).2 = u) :=
        ⟨he,Or.inl rfl⟩
      rw [if_pos h1] at h
      linarith
    · have hx : v ∣ m := he.symm ▸ Nat.dvd_mul_left v d
      have hvM := mk_oneParents hv hx hm₀ hv₁ hv₂
      have h := Finset.single_le_sum (f := fun p => if m = d*p ∧
        ((g d M i).1 = p ∨ (g d M i).2 = p) then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hvM
      have h1 : m = d*v ∧ ((g d M i).1 = v ∨ (g d M i).2 = v) :=
        ⟨he,Or.inr rfl⟩
      rw [if_pos h1] at h
      linarith
    · have hprod : u*v ∣ m := he.symm ▸ Nat.dvd_mul_left (u*v) d
      have huM := mk_oneParents hu ((Nat.dvd_mul_right u v).trans hprod) hm₀ hu₁ hu₂
      have hvM := mk_oneParents hv ((Nat.dvd_mul_left v u).trans hprod) hm₀ hv₁ hv₂
      have hp := mk_twoParents huM hvM huv
      have h := Finset.single_le_sum (f := fun q : ℕ × ℕ => if m = d*(q.1*q.2) ∧
        (g d M i).1*(g d M i).2 = q.1*q.2 then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hp
      have h1 : m = d*((u,v).1*(u,v).2) ∧
        (g d M i).1*(g d M i).2 = (u,v).1*(u,v).2 := ⟨he,rfl⟩
      rw [if_pos h1] at h
      linarith
  · exact add_nonneg hA hB

theorem batch_early_bound {D N : ℕ} {Y : ℝ} {g : Routing} (hg : Balanced D Y N g)
    {K : ℕ} (hK : D*(⌈2*Y⌉₊)^2 ≤ K) {d m : ℕ} (hd : 0 < d) (hdD : d ≤ D) (hm : d < m)
    (e : ℤ) (cap : ℕ → ℝ) (he : (e.natAbs:ℝ) ≤ cap d) :
    |(rowSum K m (batch g d e) : ℝ)| ≤ parentStep Y N cap m d := by
  classical
  let M := e.natAbs
  have heM : (M:ℝ) ≤ cap d := he
  let A (i : Fin M) : ℝ :=
    if m = d ∨ m = d*(g d M i).1 ∨ m = d*(g d M i).2 ∨ m = d*((g d M i).1*(g d M i).2)
      then 1 else 0
  have ha : 0 ≤ ∑ i, A i := Finset.sum_nonneg (fun i _ => by unfold A; split <;> norm_num)
  have hI : (rowSum K m (batch g d e) : ℝ) = (e.sign : ℝ) * ∑ i, A i := by
    rw [rowSum_batch hg hK hd hdD]
    simp only [Int.cast_mul,Int.cast_sum,A]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  rw [hI,abs_mul,abs_of_nonneg ha]
  refine (mul_le_of_le_one_left ha (abs_cast_int_sign_le_one e)).trans ?_
  calc
    _ ≤ ∑ i : Fin M,
      ((∑ p ∈ oneParents Y m, if m = d*p ∧ ((g d M i).1 = p ∨ (g d M i).2 = p) then (1:ℝ) else 0) +
        ∑ q ∈ twoParents Y m, if m = d*(q.1*q.2) ∧ (g d M i).1*(g d M i).2 = q.1*q.2 then (1:ℝ) else 0) :=
      Finset.sum_le_sum fun i _ => early_hit_indicator_le hg hd hdD hm i
    _ ≤ _ := by
      unfold parentStep
      rw [Finset.sum_add_distrib,Finset.sum_comm,Finset.sum_comm (s := Finset.univ)]
      apply add_le_add
      · apply Finset.sum_le_sum
        intro p hp
        by_cases hmp : m = d*p
        · simp only [hmp, true_and,ite_true]
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
          have hload := hg.one d hd hdD M p
          have hc : ((M/N:ℕ):ℝ) ≤ (M:ℝ)/(N:ℝ) := Nat.cast_div_le
          have ht := div_le_div_of_nonneg_right heM (by positivity : 0 ≤ (N:ℝ))
          have hh : (((Finset.univ : Finset (Fin M)).filter
              (fun i => (g d M i).1 = p ∨ (g d M i).2 = p)).card : ℝ) ≤
              ((M/N:ℕ):ℝ) + 1 := by exact_mod_cast hload
          exact hh.trans (by simpa [oneAllowance,twoAllowance,add_comm] using add_le_add_right (hc.trans ht) 1)
        · simp [hmp]
      · apply Finset.sum_le_sum
        intro q hq
        by_cases hmq : m = d*(q.1*q.2)
        · simp only [hmq,true_and,ite_true]
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
          obtain ⟨hu,hv,hne⟩ := twoParents_spec hq
          have hload := hg.two d hd hdD M q.1 q.2 (oneParents_spec hu).1 (oneParents_spec hv).1 hne
          have hc0 : ((M/N^2:ℕ):ℝ) ≤ (M:ℝ)/((N^2:ℕ):ℝ) := Nat.cast_div_le
          have hc : ((M/N^2:ℕ):ℝ) ≤ (M:ℝ)/((N:ℝ)^2) := by exact_mod_cast hc0
          have ht := div_le_div_of_nonneg_right heM (sq_nonneg (N:ℝ))
          have hh : (((Finset.univ : Finset (Fin M)).filter
              (fun i => (g d M i).1*(g d M i).2 = q.1*q.2)).card : ℝ) ≤
              ((M/N^2:ℕ):ℝ) + 1 := by exact_mod_cast hload
          exact hh.trans (by simpa [oneAllowance,twoAllowance,add_comm] using add_le_add_right (hc.trans ht) 1)
        · simp [hmq]

theorem residual_bound_of_parentBudget {D N : ℕ} {Y : ℝ} {g : Routing} (hg : Balanced D Y N g)
    {K : ℕ} (hK : D*(⌈2*Y⌉₊)^2 ≤ K) (target seed : ℕ → ℤ) (cap err : ℕ → ℝ)
    (hn : ∀ n, 0 ≤ cap n)
    (hErr : ∀ m, 0 < m → m ≤ D → |((target m - rowSum K m seed : ℤ):ℝ)| ≤ err m)
    (hBud : ∀ m, 0 < m → m ≤ D → err m + parentBudget Y N cap m ≤ cap m) :
    ∀ m, 0 < m → m ≤ D → ((residual K g target seed m).natAbs:ℝ) ≤ cap m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hD
    rw [show ((residual K g target seed m).natAbs:ℝ) = |(residual K g target seed m : ℝ)| by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]]
    unfold residual
    rw [rowSum_schedule_as_sum]
    push_cast
    rw [sub_add_eq_sub_sub]
    have hI := abs_sub (target m - rowSum K m seed : ℝ)
      (∑ i ∈ Finset.range (m-1), (rowSum K m (batch g (i+1) (residual K g target seed (i+1))) : ℝ))
    refine hI.trans ((add_le_add (by simpa using hErr m hm hD) ?_).trans (hBud m hm hD))
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum ?_).trans (sum_parentStep_le Y N _ _ cap hn))
    intro i hi
    have hi' : i+1 < m := by have := Finset.mem_range.mp hi; omega
    exact batch_early_bound hg hK (by omega) (by omega) hi' _ cap
      (ih (i+1) hi' (by omega) (by omega))

#print axioms sum_parentStep_le
#print axioms early_hit_indicator_le
#print axioms batch_early_bound
#print axioms residual_bound_of_parentBudget
end
end GreavesGuard
