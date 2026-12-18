import CP20.TraceWitness

/-!
# Bounds for the sparse specialization, including the dyadic gap
-/
noncomputable section
open scoped Polynomial
namespace CP20.Wild
variable {K : Type} [Field K] {a : K} {m W k l r s i u : ℕ}

theorem test_indices (hw : ¬2 ∣ W) (hl : 0 < l) (hk : l ≤ k) (hr : k = 2^r)
    (h1 : 27+8*k ≤ W) (h2 : W ≤ k*m) (h3 : 9+2*k ≤ m) :
    Nonempty (TestIndices m W l) := by
  have hp := hl.trans_le hk
  let b := 9+(W-27)%(2*k)
  let d := 2*((W-27)/(2*k))
  have hb : 9 ≤ b := by unfold b;omega
  have hb' : b < m := by
    have h := Nat.mod_lt (W-27) (by omega : 0 < 2*k)
    unfold b
    omega
  have he : 2 ∣ d := dvd_mul_right _ _
  have hd : 8 ≤ d := by
    have hh : 4 ≤ (W-27)/(2*k) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    unfold d
    omega
  have ht : W = 18+b+k*d := by
    have hh := Nat.mod_add_div (W-27) (2*k)
    unfold b d
    rw [← mul_assoc k 2,mul_comm k 2]
    omega
  have hd' : d ≤ m := Nat.le_of_mul_le_mul_left (by omega : k*d ≤ k*m) hp
  have ho : ¬2 ∣ b := by
    have hh := dvd_mul_of_dvd_right he k
    omega
  exact ⟨⟨k,b,d,hd,hb,hd',hb',he,ho,hl,hk,⟨r,hr⟩,ht⟩⟩

theorem jump_upper (hm : 0 < m) (hi : 0 < i) :
    2^(jump m i) ≤ 2*((2*i-1)*m) := by
  have hj := jump_pos hm hi
  have h := jump_min (show jump m i - 1 < jump m i by omega)
  conv_lhs => rw [← Nat.sub_add_cancel hj,pow_succ']
  exact Nat.mul_le_mul_left _ h

theorem dyadic_gap (hm : 0 < m) (hi : 0 < i) (hu : 2^u ∣ m) :
    2^u + (2*i-1)*m ≤ 2^(jump m i) := by
  have hg := jump_gt m i
  have hh : 2^u ∣ (2*i-1)*m := dvd_mul_of_dvd_right hu _
  have he : 2^u ≤ (2*i-1)*m :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) hm) hh
  have hj : u ≤ jump m i := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (he.trans hg.le)
  have hd : 2^u ∣ 2^(jump m i)-(2*i-1)*m := Nat.dvd_sub (Nat.pow_dvd_pow 2 hj) hh
  have h0 := Nat.le_of_dvd (Nat.sub_pos_of_lt hg) hd
  omega

theorem jump_indices (hm : 0 < m) (he : 2 ∣ m) (hi : 0 < i) (his : i < s)
    (hu : 2^u ∣ m) (hs : 10^5*s^2 < 2^u) :
    Nonempty (TestIndices m (weight m (jump m i) i) (2*i+2)) := by
  let k := 2^(jump 1 (i+1))
  have hk : 2*i+2 ≤ k := by
    have h := jump_gt 1 (i+1)
    unfold k
    omega
  have hk' : k ≤ 4*s := by
    have h := jump_upper (m:=1) (i:=i+1) (by decide) (by omega)
    unfold k
    omega
  have h0 := Nat.le_of_dvd hm hu
  have hh : 28+32*s ≤ 2^u := by nlinarith
  have hw : weight m (jump m i) i + ((2*i-1)*m) + 1 = 2^(jump m i) := by
    have h := jump_gt m i
    have h1 := Nat.mul_le_mul_left m (show 1 ≤ 2*i by omega)
    rw [mul_one,← mul_assoc,mul_comm m 2] at h1
    unfold weight
    rw [Nat.sub_mul,one_mul,mul_comm (2*i),← mul_assoc,mul_comm m 2] at h ⊢
    omega
  have h1 := dyadic_gap hm hi hu
  have h2 := jump_upper hm hi
  have h3 := Nat.mul_le_mul_right m (show 2*i-1 ≤ k by omega)
  exact test_indices (weight_odd he hm (jump_pos hm hi) (weight_jump hm hi)) (by omega)
    hk (r:=jump 1 (i+1)) rfl (by omega) (by omega) (by omega)

variable [CharP K 2] [Infinite K]

theorem P_nonzero (ha : a ≠ 0) (hm : 44 ≤ m) :
    ∃ F : K[X], Allowed F a m ∧ P (rev m F) m ≠ 0 := by
  obtain ⟨h⟩ := test_indices (m:=m) (W:=2*m-1) (l:=1) (k:=2) (r:=1)
    (by omega) (by decide) (by decide) rfl (by omega) (by omega) (by omega)
  simpa only [testValue,pow_one,P] using test_nonzero ha h

theorem S_nonzero (ha : a ≠ 0) (hm : 44 ≤ m) (he : 2 ∣ m) :
    ∃ F : K[X], Allowed F a m ∧ S (rev m F) m ≠ 0 := by
  obtain ⟨h⟩ := test_indices (m:=m) (W:=m-1) (l:=2) (k:=2) (r:=1)
    (by omega) (by decide) (by decide) rfl (by omega) (by omega) (by omega)
  exact test_nonzero ha h

theorem jump_nonzero (ha : a ≠ 0) (hm : 0 < m) (he : 2 ∣ m)
    (hi : 0 < i) (his : i < s) (hu : 2^u ∣ m) (hs : 10^5*s^2 < 2^u) :
    ∃ F : K[X], Allowed F a m ∧ Tcoeff (rev m F) m (jump m i) i ≠ 0 := by
  obtain ⟨h⟩ := jump_indices hm he hi his hu hs
  obtain ⟨F,hF,hv⟩ := test_nonzero ha h
  refine ⟨F,hF,?_⟩
  rw [Tcoeff_eq,ite_eq_left (weight_jump hm hi)]
  exact hv

end CP20.Wild
