import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Exact integer columns used by R36 guard rounding. -/
open Finset
open scoped BigOperators ArithmeticFunction.Moebius
namespace GreavesGuard
noncomputable section
set_option maxHeartbeats 1000000

def rowSum (K m : ℕ) (w : ℕ → ℤ) : ℤ :=
  ∑ n ∈ Finset.range (K+1), if m ∣ n then w n else 0

def move (d : ℕ) (p : ℕ × ℕ) (n : ℕ) : ℤ :=
  ∑ l ∈ d.divisors, if n = l * (p.1*p.2) then μ (d/l) else 0

def Allowed (Y : ℝ) (d : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1.Prime ∧ p.2.Prime ∧ p.1 ≠ p.2 ∧
  Y < (p.1:ℝ) ∧ (p.1:ℝ) ≤ 2*Y ∧ Y < (p.2:ℝ) ∧ (p.2:ℝ) ≤ 2*Y ∧ d.Coprime (p.1*p.2)

theorem allowed_ok {Y : ℝ} {d : ℕ} {p : ℕ × ℕ} (h : Allowed Y d p) :
    1 < p.1 ∧ 1 < p.2 ∧ 0 < p.1*p.2 ∧ d.Coprime (p.1*p.2) :=
  ⟨h.1.one_lt,h.2.1.one_lt,Nat.mul_pos h.1.pos h.2.1.pos,h.2.2.2.2.2.2.2⟩

theorem rowSum_add (K m : ℕ) (f g : ℕ → ℤ) :
    rowSum K m (fun n => f n + g n) = rowSum K m f + rowSum K m g := by
  unfold rowSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

theorem rowSum_mul (K m : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    rowSum K m (fun n => c * f n) = c * rowSum K m f := by
  unfold rowSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

theorem rowSum_sum {ι : Type*} (K m : ℕ) (S : Finset ι) (f : ι → ℕ → ℤ) :
    rowSum K m (fun n => ∑ i ∈ S, f i n) = ∑ i ∈ S, rowSum K m (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rowSum]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha, rowSum_add, ih]

theorem mobius_divisor_indicator (a d : ℕ) (hd : 0 < d) :
    (∑ l ∈ d.divisors, if a ∣ l then μ (d/l) else 0) = if d = a then 1 else 0 := by
  let f (n : ℕ) : ℤ := if n = a then 1 else 0
  let g (n : ℕ) : ℤ := if a ∣ n then 1 else 0
  have hh : ∀ n > 0, ∑ i ∈ n.divisors, f i = g n := by
    intro n hn
    unfold f g
    rw [Finset.sum_ite_eq']
    simp [Nat.mem_divisors,hn.ne']
  have h := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (f := f) (g := g)).mp hh d hd
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => μ i • g j)] at h
  simpa [f,g,zsmul_eq_mul, mul_ite] using h

theorem dvd_mul_coprime_tail_iff {l g m : ℕ} (hg : 0 < g) (hc : l.Coprime g) :
    m ∣ l*g ↔ m / m.gcd g ∣ l := by
  have hpos : 0 < m.gcd g := Nat.gcd_pos_of_pos_right _ hg
  constructor
  · intro h
    have hz := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr h
    have he : m / m.gcd g = m.gcd l := Nat.div_eq_of_eq_mul_right hpos (by simpa only [mul_comm] using hz.symm)
    exact he ▸ Nat.gcd_dvd_right m l
  · intro h
    have he : m / m.gcd g * m.gcd g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m g)
    exact he ▸ Nat.mul_dvd_mul h (Nat.gcd_dvd_right m g)

theorem primitive_part_eq_iff {d g m : ℕ} (hg : 0 < g) (hc : d.Coprime g) :
    d = m / m.gcd g ↔ ∃ q, q ∣ g ∧ m = d*q := by
  constructor
  · intro he
    exact ⟨m.gcd g,Nat.gcd_dvd_right _ _, by rw [he,Nat.div_mul_cancel (Nat.gcd_dvd_left m g)]⟩
  · rintro ⟨q,hq,rfl⟩
    rw [Nat.gcd_mul_of_coprime_of_dvd hc hq]
    have hq0 := Nat.pos_of_dvd_of_pos hq hg
    exact (Nat.div_eq_of_eq_mul_right hq0 (by rw [mul_comm])).symm

theorem divided_move_row {d m : ℕ} (p : ℕ × ℕ) (hd : 0 < d)
    (hp : 0 < p.1*p.2) (hc : d.Coprime (p.1*p.2)) :
    (∑ l ∈ d.divisors, if m ∣ l*(p.1*p.2) then μ (d/l) else 0) =
    if d = m / m.gcd (p.1*p.2) then 1 else 0 := by
  have hh (l : ℕ) (hl : l ∈ d.divisors) :
      m ∣ l*(p.1*p.2) ↔ m / m.gcd (p.1*p.2) ∣ l :=
    dvd_mul_coprime_tail_iff hp (hc.of_dvd_left (Nat.mem_divisors.mp hl).1)
  calc
    _ = ∑ l ∈ d.divisors, if m / m.gcd (p.1*p.2) ∣ l then μ (d/l) else 0 := by
      apply Finset.sum_congr rfl
      intro l hl
      simp only [hh l hl]
    _ = _ := by
      rw [mobius_divisor_indicator _ _ hd]

theorem prime_pair_divisors {u v q : ℕ} (hu : u.Prime) (hv : v.Prime) (hne : u ≠ v) :
    q ∣ u*v ↔ q = 1 ∨ q = u ∨ q = v ∨ q = u*v := by
  constructor
  · intro hq
    have hc : u.Coprime v := hu.coprime_iff_not_dvd.mpr
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hu hv).mp h))
    have hh := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr hq
    rcases (Nat.dvd_prime hu).mp (Nat.gcd_dvd_right q u) with h|h <;>
      rcases (Nat.dvd_prime hv).mp (Nat.gcd_dvd_right q v) with h'|h' <;>
      simp_all
  · rintro (rfl|rfl|rfl|rfl)
    · exact one_dvd _
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left _ _
    · exact dvd_rfl

theorem exact_hit_iff {d m : ℕ} {p : ℕ × ℕ} (hp : p.1.Prime) (hq : p.2.Prime) (hne : p.1 ≠ p.2) :
    (∃ q, q ∣ p.1*p.2 ∧ m = d*q) ↔ m = d ∨ m = d*p.1 ∨ m = d*p.2 ∨ m = d*(p.1*p.2) := by
  simp only [prime_pair_divisors hp hq hne]
  constructor
  · rintro ⟨q,(rfl|rfl|rfl|rfl),he⟩ <;> simp_all
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨1,Or.inl rfl,(Nat.mul_one _).symm⟩
    · exact ⟨p.1,Or.inr (Or.inl rfl),rfl⟩
    · exact ⟨p.2,Or.inr (Or.inr (Or.inl rfl)),rfl⟩
    · exact ⟨p.1*p.2,Or.inr (Or.inr (Or.inr rfl)),rfl⟩

theorem move_row (K m d : ℕ) (p : ℕ × ℕ) (hd : 0 < d)
    (hp : 0 < p.1*p.2) (hc : d.Coprime (p.1*p.2)) (hK : d*(p.1*p.2) ≤ K) :
    rowSum K m (move d p) = if d = m / m.gcd (p.1*p.2) then 1 else 0 := by
  classical
  rw [← divided_move_row p hd hp hc]
  unfold rowSum move
  have he (n : ℕ) :
      (if m ∣ n then ∑ l ∈ d.divisors, if n = l*(p.1*p.2) then μ (d/l) else 0 else 0) =
      ∑ l ∈ d.divisors, if n = l*(p.1*p.2) ∧ m ∣ n then μ (d/l) else 0 := by
    split_ifs with h
    · simp [h]
    · simp [h]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  have hL : l*(p.1*p.2) ∈ Finset.range (K+1) :=
    Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
      (Nat.mul_le_mul_right _ (Nat.divisor_le hl)).trans hK
  have hpoint (n : ℕ) : (n = l*(p.1*p.2) ∧ m ∣ n) ↔
      n = l*(p.1*p.2) ∧ m ∣ l*(p.1*p.2) := by
    constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩
  simp only [hpoint]
  by_cases h : m ∣ l*(p.1*p.2)
  · simp [h,hL]
  · simp [h]

theorem move_row_allowed {Y : ℝ} (K m d : ℕ) (p : ℕ × ℕ) (hd : 0 < d)
    (hp : Allowed Y d p) (hK : d*(p.1*p.2) ≤ K) :
    rowSum K m (move d p) =
      if m = d ∨ m = d*p.1 ∨ m = d*p.2 ∨ m = d*(p.1*p.2) then 1 else 0 := by
  rw [move_row K m d p hd (allowed_ok hp).2.2.1 (allowed_ok hp).2.2.2 hK]
  have he := (primitive_part_eq_iff (m := m) (allowed_ok hp).2.2.1 (allowed_ok hp).2.2.2).trans
    (exact_hit_iff hp.1 hp.2.1 hp.2.2.1)
  by_cases h : d = m / m.gcd (p.1*p.2)
  · rw [if_pos h,if_pos (he.mp h)]
  · rw [if_neg h,if_neg ((not_congr he).mp h)]

theorem move_zero_of_no_rep (d n : ℕ) (p : ℕ × ℕ)
    (h : ¬ ∃ l ∈ d.divisors, n = l*(p.1*p.2)) : move d p n = 0 := by
  unfold move
  exact Finset.sum_eq_zero (fun l hl => if_neg (fun he => h ⟨l,hl,he⟩))

theorem move_abs_le_one (d n : ℕ) (p : ℕ × ℕ) (hp : 0 < p.1*p.2) :
    |move d p n| ≤ 1 := by
  classical
  by_cases h : ∃ l ∈ d.divisors, n = l*(p.1*p.2)
  · obtain ⟨l,hl,rfl⟩ := h
    unfold move
    rw [Finset.sum_eq_single_of_mem l hl]
    · simpa using ArithmeticFunction.abs_moebius_le_one (n := d/l)
    · intro j hJ hJ'
      exact if_neg (fun he => hJ' (Nat.eq_of_mul_eq_mul_right hp he.symm))
  · rw [move_zero_of_no_rep d n p h]
    norm_num

#print axioms mobius_divisor_indicator
#print axioms divided_move_row
#print axioms move_row_allowed
#print axioms move_abs_le_one
end
end GreavesGuard
