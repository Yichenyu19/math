import CP20.WildOrbits

/-!
# Section 6: the specialization index and ramification degrees

Take the inverse of e v modulo l, and shift by l if necessary.
This gives the two tests on the specialization without any search.
-/
noncomputable section
open scoped Classical
namespace CP20.Monodromy
variable {p l e E b v j m : ℕ} [Fact p.Prime] [Fact l.Prime]

theorem choose_index (hp : p < l) (he : 0 < e) (hv : 0 < v) (hw : e*v < l) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2*l ∧ ¬p ∣ j ∧ ¬l ∣ j ∧ l ∣ e*v*j - 1 := by
  have hl := (Fact.out : l.Prime)
  have hp' := (Fact.out : p.Prime)
  have hg : l.Coprime (e*v) := hl.coprime_iff_not_dvd.mpr
    (fun h => hw.not_ge (Nat.le_of_dvd (Nat.mul_pos he hv) h))
  let i := ((↑(e*v) : ZMod l)⁻¹).val
  have hi : i < l := ZMod.val_lt _
  have hmul : ((↑(e*v):ZMod l) * i) = 1 := (mul_comm _ _).trans (ZMod.val_inv_mul hg.symm)
  have hi0 : i ≠ 0 := fun h => zero_ne_one (by simpa only [h,Nat.cast_zero,mul_zero] using hmul :
    (0:ZMod l) = 1)
  have ht : ¬ p ∣ l := fun h => hp.ne (((Nat.dvd_prime hl).mp h).resolve_left hp'.ne_one)
  have hw' : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2*l ∧ ¬p ∣ j ∧ (j:ZMod l) = ↑i := by
    by_cases h : p ∣ i
    · refine ⟨i+l,by omega,by omega,mt (Nat.dvd_add_right h).mp ht,?_⟩
      rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff l l).mpr (dvd_refl _),add_zero]
    · exact ⟨i,by omega,by omega,h,rfl⟩
  obtain ⟨j,hj,hj',hj'',hh⟩ := hw'
  have he' : (↑(e*v*j) : ZMod l) = 1 := by rw [Nat.cast_mul,hh,hmul]
  refine ⟨j,hj,hj',hj'',?_,?_⟩
  · intro h
    rw [Nat.cast_mul,(ZMod.natCast_eq_zero_iff j l).mpr h,mul_zero] at he'
    exact zero_ne_one he'
  · refine (Nat.modEq_iff_dvd' (Nat.mul_pos (Nat.mul_pos he hv) hj)).mp ?_
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_one,he'])

theorem safe_orbit {a u : ℕ} (ha : 0 < a) (hal : a < l)
    (hu : ¬l ∣ u) (hp : ¬p ∣ u) :
    ¬l ∣ a*u ∧ ∀ k, p^k ∣ a*u → p^k < l := by
  have hl := (Fact.out : l.Prime)
  have hc := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp
  refine ⟨fun h => ((hl.dvd_mul.mp h).resolve_right hu) |> fun he =>
    hal.not_ge (Nat.le_of_dvd ha he),fun k hk => ?_⟩
  exact (Nat.le_of_dvd ha ((hc.pow_left k).dvd_of_dvd_mul_right hk)).trans_lt hal

theorem other_lengths (he : 0 < e) (hb : 0 < b) (hl : b*e < l)
    (hm : j ≤ m) (hm' : l ∣ m) (hm'' : p ∣ m) (hj : ¬l ∣ j) (hj' : ¬p ∣ j)
    {n : ℕ} (hn : n = 1 ∨ n = e*j ∨ n = b*e*(m-j)) :
    ¬l ∣ n ∧ ∀ k, p^k ∣ n → p^k < l := by
  rcases hn with rfl|rfl|rfl
  · have hp := (Fact.out : l.Prime)
    exact ⟨hp.not_dvd_one,fun _ h => (Nat.le_of_dvd (by decide : 0 < 1) h).trans_lt hp.one_lt⟩
  · exact safe_orbit he ((Nat.le_mul_of_pos_left _ hb).trans_lt hl) hj hj'
  · exact safe_orbit (Nat.mul_pos hb he) hl (mt (Nat.dvd_sub_iff_right hm hm').mp hj)
      (mt (Nat.dvd_sub_iff_right hm hm'').mp hj')

end CP20.Monodromy
