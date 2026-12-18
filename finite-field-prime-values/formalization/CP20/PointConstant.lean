import CP20.RegularRepeated

/-!
# Explicit exponential dependence in the large-square estimate

Only the total outer degree s enters C_s. We use N≤(s+1)n and
D≥n/2; the latter holds in the paper with room to spare.
-/
noncomputable section
open scoped Classical
namespace CP20.Separation
variable {n D N d s : ℕ}

def largeExponent (t : ℕ) :=
  let m := 2+2*t
  (t+(1+4*t)) + (m + (m + 2*(m*(4*t))))

def pointConstant (s : ℕ) := 2^(max (largeExponent (s+1)) (1+s) + 1)

theorem large_exponential (hn : 0 < n) (hD : D ≤ n) (hN : N ≤ (s+1)*n) (hd : d ≤ s) :
    largeCost D N (4*(s+1)) d ≤ 2^(largeExponent (s+1)*n) := by
  let t := s+1
  let m := 2+2*t
  have h1 : N+1 ≤ 2^N := Nat.lt_two_pow_self
  have h2 : 2*(4*t+1) ≤ 2^(1+4*t) := by
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self
  have hm : D+(N+(N+1)) ≤ m*n := by
    change N ≤ t*n at hN
    unfold m
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have hm' : max (d-1) (4*t) ≤ 4*t := by unfold t;omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (incidenceCost_mono hm hm')).trans ?_
  unfold incidenceCost
  rw [← pow_add,← pow_add,← pow_add]
  refine Nat.pow_le_pow_right (by decide) ?_
  have ht := Nat.le_mul_of_pos_right (1+4*t) hn
  calc
    _ ≤ t*n + ((1+4*t)*n) + (m*n+(m*n+2*(m*n*(4*t)))) :=
      Nat.add_le_add_right (Nat.add_le_add hN ht) _
    _ = largeExponent (s+1)*n := by change _ = largeExponent t*n;unfold largeExponent;dsimp;unfold m;ring

theorem medium_exponential (hD : D ≤ n) (hd : d ≤ s) :
    (D+1)*(d+1)^D ≤ 2^((1+s)*n) := by
  have h1 : D+1 ≤ 2^D := Nat.lt_two_pow_self
  have h2 : d+1 ≤ 2^s := (Nat.succ_le_succ hd).trans Nat.lt_two_pow_self
  refine (Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 _)).trans ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul,one_mul];exact Nat.add_le_add hD (Nat.mul_le_mul_left s hD))

theorem point_exponential (hn : 0 < n) (hD : D ≤ n) (hN : N ≤ (s+1)*n) (hd : d ≤ s) :
    largeCost D N (4*(s+1)) d + (D+1)*(d+1)^D ≤ pointConstant s ^ n := by
  let b := max (largeExponent (s+1)) (1+s)
  have hl := (large_exponential hn hD hN hd).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right n (le_max_left (largeExponent (s+1)) (1+s))))
  have hm := (medium_exponential hD hd).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right n (le_max_right (largeExponent (s+1)) (1+s))))
  refine (Nat.add_le_add hl hm).trans ?_
  rw [← two_mul,pointConstant,← pow_mul]
  change 2*2^(b*n) ≤ 2^((b+1)*n)
  rw [Nat.add_mul,one_mul,add_comm (b*n),pow_add]
  exact Nat.mul_le_mul_right _ ((show 2 ≤ 2^1 from by decide).trans
    (Nat.pow_le_pow_right (by decide) hn))

end CP20.Separation
