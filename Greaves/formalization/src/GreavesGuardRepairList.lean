import GreavesGuardNumeric
import GreavesFinite

open Finset
open scoped BigOperators
namespace GreavesGuard
noncomputable section
set_option maxHeartbeats 1500000

theorem admitted_representation_factor_four {Y : ℝ} (hY : 0 < Y)
    {l : ℕ} {p q : ℕ × ℕ} (hp : Allowed Y l p) (hl : 0 < l)
    (hq : q ∈ twoParents Y (l*(p.1*p.2))) :
    (l:ℝ) ≤ 4 * (((l*(p.1*p.2))/(q.1*q.2):ℕ):ℝ) := by
  let n := l*(p.1*p.2)
  let r := n/(q.1*q.2)
  have hqpos : 0 < q.1*q.2 := Nat.mul_pos
    (oneParents_spec (twoParents_spec hq).1).1.pos
    (oneParents_spec (twoParents_spec hq).2.1).1.pos
  have hr : ((r:ℝ)*(q.1:ℝ)*(q.2:ℝ)) = (n:ℝ) := by
    have H : (r:ℝ)*((q.1:ℝ)*(q.2:ℝ)) = n := by
      exact_mod_cast Nat.div_mul_cancel (twoParents_prod_dvd hq)
    rwa [mul_assoc]
  have hu : Y^2 ≤ (p.1:ℝ)*(p.2:ℝ) := by
    rw [sq]
    exact mul_le_mul hp.2.2.2.1.le hp.2.2.2.2.2.1.le hY.le (by positivity)
  have hv : (q.1:ℝ)*(q.2:ℝ) ≤ 4*Y^2 := by
    have hh := mul_le_mul (oneParents_spec (twoParents_spec hq).1).2.2.2.2
      (oneParents_spec (twoParents_spec hq).2.1).2.2.2.2
      (by positivity : 0 ≤ (q.2:ℝ)) (by positivity : 0 ≤ 2*Y)
    nlinarith only [hh]
  have hn₁ : (l:ℝ)*Y^2 ≤ (n:ℝ) := by
    unfold n
    push_cast
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hn₂ : (n:ℝ) ≤ (r:ℝ)*(4*Y^2) := by
    rw [← hr,mul_assoc]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hy2 : 0 < Y^2 := by positivity
  have ht : (l:ℝ)*Y^2 ≤ (4*(r:ℝ))*Y^2 := by linarith only [hn₁,hn₂]
  exact le_of_mul_le_mul_right ht hy2

theorem reserveBudget_sqrt_upper {Y S : ℝ} (hY : 0 < Y) (hS : 0 ≤ S) (D X R : ℕ)
    {l : ℕ} {p : ℕ × ℕ} (hl : 0 < l) (hp : Allowed Y l p)
    (hR : (l*(p.1*p.2)).primeFactors.card ≤ R) :
    reserveBudget Y D (amplitude S X) (l*(p.1*p.2)) ≤
      8*(R:ℝ)^2*S*Real.sqrt ((X:ℝ)*D)/(l:ℝ) := by
  let n := l*(p.1*p.2)
  have hn0 : 0 < n := Nat.mul_pos hl (allowed_ok hp).2.2.1
  change reserveBudget Y D (amplitude S X) n ≤ _
  unfold reserveBudget
  calc
    _ ≤ ∑ _ ∈ twoParents Y n, (8*S*Real.sqrt ((X:ℝ)*D)/(l:ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      let r := n/(q.1*q.2)
      have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hn0 (twoParents_prod_dvd hq))
        (Nat.mul_pos (oneParents_spec (twoParents_spec hq).1).1.pos
          (oneParents_spec (twoParents_spec hq).2.1).1.pos)
      have he : (l:ℝ) ≤ 4*(r:ℝ) := admitted_representation_factor_four hY hp hl hq
      have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
      have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
      have h1 : (1:ℝ)/(r:ℝ) ≤ 4/(l:ℝ) := (div_le_div_iff₀ hr' hl').mpr (by linarith)
      refine (sum_amplitude_multiples_le hS D X r hr).trans ?_
      calc
        _ = (2*S*Real.sqrt ((X:ℝ)*D))* (1/(r:ℝ)) := by ring
        _ ≤ (2*S*Real.sqrt ((X:ℝ)*D))* (4/(l:ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    _ ≤ (R:ℝ)^2*(8*S*Real.sqrt ((X:ℝ)*D)/(l:ℝ)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have hP : ((twoParents Y n).card:ℝ) ≤ (R:ℝ)^2 := by
        exact_mod_cast card_twoParents_le (Y := Y) hR
      exact mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by ring

theorem divisorCount_countP (xs : List ℕ) (d : ℕ) :
    GreavesFinite.divisorCount xs id d = xs.countP (fun n => decide (d ∣ n)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [GreavesFinite.divisorCount,GreavesFinite.tally,List.countP_cons,id_eq] at ih ⊢
    split <;> omega

def seedOf (xs : List ℕ) (n : ℕ) : ℤ := xs.count n

theorem rowSum_seedOf {K : ℕ} (xs : List ℕ) (hK : ∀ n ∈ xs, n ≤ K) (d : ℕ) :
    rowSum K d (seedOf xs) = (GreavesFinite.divisorCount xs id d : ℤ) := by
  classical
  induction xs with
  | nil => simp [rowSum,seedOf,divisorCount_countP]
  | cons a xs ih =>
    have hA : a ≤ K := hK _ (List.mem_cons_self)
    have hXs : ∀ n ∈ xs, n ≤ K := fun n hn => hK n (List.mem_cons_of_mem _ hn)
    have he : seedOf (a::xs) = fun n => seedOf xs n + if n = a then 1 else 0 := by
      funext n
      simp only [seedOf,List.count_cons,Int.natCast_add]
      by_cases h : n = a
      · subst n
        simp
      · have h' : a ≠ n := Ne.symm h
        simp [h,h']
    rw [he,rowSum_add,ih hXs,divisorCount_countP,divisorCount_countP,List.countP_cons]
    have hE : rowSum K d (fun n => if n = a then 1 else 0) = if d ∣ a then 1 else 0 := by
      unfold rowSum
      have ha : a ∈ Finset.range (K+1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single_of_mem a ha]
      · simp
      · intro n _ hn
        simp [hn]
    rw [hE]
    by_cases h : d ∣ a <;> simp [h]

def materialize (w : ℕ → ℤ) : ℕ → List ℕ
  | 0 => []
  | k+1 => materialize w k ++ List.replicate (w k).toNat k

theorem materialize_mem {w : ℕ → ℤ} {k n : ℕ} (h : n ∈ materialize w k) :
    w n ≠ 0 := by
  induction k with
  | zero => simp [materialize] at h
  | succ k ih =>
    rw [materialize,List.mem_append] at h
    rcases h with h|h
    · exact ih h
    · obtain ⟨ht,rfl⟩ := List.mem_replicate.mp h
      intro hz
      simp [hz] at ht

theorem materialize_count (w : ℕ → ℤ) (hw : ∀ n, 0 ≤ w n) (d k : ℕ) :
    (GreavesFinite.divisorCount (materialize w k) id d : ℤ) =
      ∑ n ∈ Finset.range k, if d ∣ n then w n else 0 := by
  induction k with
  | zero => simp [materialize,divisorCount_countP]
  | succ k ih =>
    rw [materialize,divisorCount_countP,List.countP_append,Int.natCast_add,
      ← divisorCount_countP,ih,Finset.sum_range_succ,List.countP_replicate]
    by_cases h : d ∣ k <;> simp [h,Int.toNat_of_nonneg (hw k)]

theorem countP_div_one (xs : List ℕ) :
    GreavesFinite.divisorCount xs id 1 = xs.length := by
  simp [divisorCount_countP]

/-- Full deterministic repair of any sample satisfying the stated numeric
size comparisons. The cut-off for finite vectors can be chosen internally. -/
theorem repair_sample_exact {D N X R : ℕ} {Y L c : ℝ} {g : Routing}
    (hg : Balanced D Y N g) (hD : 0 < D) (hX : 0 < X) (hY : 0 < Y)
    (hL : 0 < L) (hc : 0 < c)
    (xs : List ℕ) (hPos : ∀ n ∈ xs, 0 < n)
    (hR : ∀ m, 0 < m → m ≤ D*(⌈2*Y⌉₊)^2 → m.primeFactors.card ≤ R)
    (hErr : ∀ d, 0 < d → d ≤ D →
      |(GreavesFinite.divisorCount xs id d : ℝ)-((X/d:ℕ):ℝ)| ≤ L*Real.sqrt ((X:ℝ)/(d:ℝ)))
    (hHave : ∀ l p, 0 < l → l ≤ D → Allowed Y l p →
      c*(X:ℝ)/(8*(l:ℝ)*Y^2*L^2) ≤ (xs.count (l*(p.1*p.2)):ℝ))
    (hScale : (R:ℝ)*Real.sqrt (2*Y)/(N:ℝ) + (R:ℝ)^2*(2*Y)/(N:ℝ)^2 ≤ 1/4)
    (hAdd : (R:ℝ)+(R:ℝ)^2 ≤ amplitude (2*L) X D/4)
    (hReserve : 8*(R:ℝ)^2*(2*L)*Real.sqrt ((X:ℝ)*(D:ℝ)) ≤ c*(X:ℝ)/(8*Y^2*L^2)) :
    ∃ ys : List ℕ, ys.length = X ∧ (∀ n ∈ ys, 0<n ∧ n∈xs) ∧
      ∀ d, 0 < d → d ≤ D → GreavesFinite.divisorCount ys id d = X/d := by
  let K := xs.sum + D*(⌈2*Y⌉₊)^2
  let target (d : ℕ) : ℤ := (X/d:ℕ)
  let seed := seedOf xs
  let w := schedule K g target seed D
  have hK : D*(⌈2*Y⌉₊)^2 ≤ K := by unfold K; omega
  have hCeil : 0 < ⌈2*Y⌉₊ := by
    have h := Nat.le_ceil (2*Y)
    by_contra! h'
    have hh : ⌈2*Y⌉₊ = 0 := by omega
    simp [hh] at h
    linarith
  have hRsm (n : ℕ) (hn : 0 < n) (hnD : n ≤ D) : n.primeFactors.card ≤ R :=
    hR n hn (hnD.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have hxs (n : ℕ) (hn : n ∈ xs) : n ≤ K :=
    (List.le_sum_of_mem hn).trans (by unfold K; omega)
  have hE : ∀ m, 0 < m → m ≤ D → |((target m-rowSum K m seed : ℤ):ℝ)| ≤ amplitude L X m := by
    intro m hm hd
    rw [rowSum_seedOf xs hxs]
    push_cast
    rw [abs_sub_comm]
    exact hErr m hm hd
  have hcap := residual_sqrt_bound hg hK hY.le hL.le target seed hRsm hE hScale hAdd
  have hS : ∀ n, 0 ≤ seed n := fun n => by unfold seed seedOf; positivity
  have hRes : ∀ n, GuardRepresentation Y D n → reserveBudget Y D (amplitude (2*L) X) n ≤ (seed n:ℝ) := by
    intro n hn
    obtain ⟨l,p,hl,hlD,hp,rfl⟩ := hn
    have hRa := hR _ (Nat.mul_pos hl (allowed_ok hp).2.2.1) (allowed_size_bound hlD hp)
    refine (reserveBudget_sqrt_upper hY (by positivity) D X R hl hp hRa).trans ?_
    have ha := div_le_div_of_nonneg_right hReserve (by positivity : 0 ≤ (l:ℝ))
    have hEb : (c*(X:ℝ)/(8*Y^2*L^2))/(l:ℝ) = c*(X:ℝ)/(8*(l:ℝ)*Y^2*L^2) := by ring
    rw [hEb] at ha
    exact ha.trans (by simpa [seed,seedOf] using hHave l p hl hlD hp)
  have hRep : ∀ n, GuardRepresentation Y D n → seed n > 0 := by
    intro n hn
    obtain ⟨l,p,hl,hlD,hp,rfl⟩ := hn
    have H := hHave l p hl hlD hp
    have hp' : (0:ℝ) < c*(X:ℝ)/(8*(l:ℝ)*Y^2*L^2) := by positivity
    change 0 < (xs.count (l*(p.1*p.2)):ℤ)
    exact_mod_cast hp'.trans_le H
  obtain ⟨hNN,hSup⟩ := schedule_end_nonneg_and_supported hg target seed _ hcap hS hRes hRep
  let ys := materialize w (K+1)
  have hCount (d : ℕ) (hd : 0 < d) (hdD : d ≤ D) :
      GreavesFinite.divisorCount ys id d = X/d := by
    apply Int.ofNat_inj.mp
    rw [materialize_count w hNN]
    exact schedule_correct hg hK target seed (by rfl : D ≤ D) hd hdD
  refine ⟨ys,?_,?_,hCount⟩
  · have h := hCount 1 (by norm_num) (by omega)
    simpa [countP_div_one] using h
  · intro n hn
    have h := hSup n (materialize_mem hn)
    have hx : n ∈ xs := List.count_pos_iff.mp (by
      have hh : (xs.count n : ℤ) ≠ 0 := h
      exact Nat.pos_of_ne_zero (by exact_mod_cast hh))
    exact ⟨hPos n hx,hx⟩

#print axioms admitted_representation_factor_four
#print axioms reserveBudget_sqrt_upper
#print axioms rowSum_seedOf
#print axioms materialize_count
#print axioms repair_sample_exact
end
end GreavesGuard
