import GreavesClassPartition
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic

/-! Exact reduction to the interval in the variable v with n = u*d*v.
No asymptotic estimates or abstract row-count tables are used here. -/

noncomputable section
namespace GreavesFinite
open Finset

def quotientInterval (Y X b : ℕ) : Finset ℕ :=
  Ioc (Y/b) ((Y+X)/b)

theorem mem_quotientInterval_iff {Y X b v : ℕ} (hb : 0 < b) :
    v ∈ quotientInterval Y X b ↔ b*v ∈ translatedInterval Y X := by
  rw [quotientInterval, Finset.mem_Ioc, translatedInterval_mem,
    Nat.div_lt_iff_lt_mul hb, Nat.le_div_iff_mul_le hb, Nat.mul_comm v b]

theorem r05_mem_before_iff_full {beta tau U X Y u m : ℕ} {t : Bool}
    (hbt : beta ≤ tau) (hu : u ∈ r05Classes beta U t) :
    m ∈ r05Before beta tau U X Y t u ↔
      u*m ∈ translatedInterval Y X ∧
      IntervalRoughPrimes (r05Cut beta tau t) m ∧ R05NoSquares (r05Cut beta tau t) X m := by
  constructor
  · intro hm
    refine ⟨?_,r05_before_rough beta tau U X Y t u m hm⟩
    have hh : u*m ∈ (r05Before beta tau U X Y t u).map (fun m => u*m) :=
      List.mem_map.mpr ⟨m,hm,rfl⟩
    rw [r05_reconstruct_bucket] at hh
    exact (r05_mem_bucket.mp hh).1
  · rintro ⟨hi,hr,hs⟩
    have hh : u*m ∈ r05Bucket beta tau U X Y (some (t,u)) := by
      apply r05_mem_bucket.mpr
      refine ⟨hi,?_⟩
      cases t
      · have he : u = 1 := by simpa [r05Classes] using hu
        subst u
        rw [r05_classify_beta_iff]
        simpa [r05Cut,R05BetaRow] using And.intro hr hs
      · have hlabel : R05TauLabel beta U u := by
          apply (r05_mem_tauLabels beta U u).mp
          simpa [r05Classes] using hu
        exact (r05_classify_tau_iff hbt).mpr ⟨hlabel,m,rfl,hr,hs⟩
    rw [← r05_reconstruct_bucket] at hh
    obtain ⟨k,hk,he⟩ := List.mem_map.mp hh
    have hu0 : 0 < u := by
      rw [translatedInterval_mem] at hi
      by_contra! h
      interval_cases u
      simp at hi
    exact (Nat.eq_of_mul_eq_mul_left hu0 he) ▸ hk

theorem r05_before_nodup_full (beta tau U X Y : ℕ) (t : Bool) (u : ℕ) :
    (r05Before beta tau U X Y t u).Nodup := by
  have h : (r05Bucket beta tau U X Y (some (t,u))).Nodup := by
    classical
    exact List.filter_sublist.nodup (translatedInterval_nodup Y X)
  rw [← r05_reconstruct_bucket] at h
  exact List.Nodup.of_map (fun m => u*m) h

private theorem tally_eq_length_filter (f : α → Bool) (l : List α) :
    tally f l = (l.filter f).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp [tally, h, ih, Nat.add_comm]

def actualClassM (beta tau U X Y : ℕ) (t : Bool) (u d : ℕ) : ℕ :=
  divisorCount (r05Before beta tau U X Y t u) id d

def classCofactors (cut X Y u d : ℕ) : Finset ℕ := by
  classical
  exact (quotientInterval Y X (u*d)).filter (fun v =>
    IntervalRoughPrimes cut (d*v) ∧ R05NoSquares cut X (d*v))

def wallCofactors (cut X Y u d j : ℕ) : Finset ℕ :=
  (classCofactors cut X Y u d).filter (fun v => j ∣ v)

/-- Exact count for an original class and a divisor d*j, using the common
interval at progresssion tensor u*d. -/
theorem actualClassM_mul_eq_card {beta tau U X Y u d j : ℕ} {t : Bool}
    (hbt : beta ≤ tau) (hu : u ∈ r05Classes beta U t)
    (hu0 : 0 < u) (hd : 0 < d) :
    actualClassM beta tau U X Y t u (d*j) =
      (wallCofactors (r05Cut beta tau t) X Y u d j).card := by
  classical
  let before := r05Before beta tau U X Y t u
  let L := before.filter (fun m => decide (d*j ∣ m))
  have hL : L.Nodup := List.filter_sublist.nodup (r05_before_nodup_full beta tau U X Y t u)
  have hcount : actualClassM beta tau U X Y t u (d*j) = L.toFinset.card := by
    rw [List.toFinset_card_of_nodup hL]
    exact tally_eq_length_filter (fun m : ℕ => decide (d*j ∣ m)) before
  rw [hcount]
  unfold wallCofactors classCofactors
  have hcoord : ∀ m ∈ L.toFinset, m ∈ before ∧ d*j ∣ m := by
    intro m hm
    simpa [L] using hm
  have hdvd : ∀ m ∈ L.toFinset, d ∣ m :=
    fun m hm => (Nat.dvd_mul_right d j).trans (hcoord m hm).2
  apply Finset.card_bij (fun m (_ : m ∈ L.toFinset) => m/d)
  · intro m hm
    have hk := (r05_mem_before_iff_full hbt hu).mp (hcoord m hm).1
    have he := Nat.mul_div_cancel' (hdvd m hm)
    rw [mem_filter,mem_filter,mem_quotientInterval_iff (Nat.mul_pos hu0 hd),Nat.mul_assoc,he]
    refine ⟨hk,?_⟩
    apply (Nat.mul_dvd_mul_iff_left hd).mp
    rw [he]
    exact (hcoord m hm).2
  · intro m hm m' hm' h
    rw [← Nat.mul_div_cancel' (hdvd m hm),← Nat.mul_div_cancel' (hdvd m' hm'),h]
  · intro v hv
    obtain ⟨hv₁,h3⟩ := mem_filter.mp hv
    obtain ⟨h1,h2⟩ := mem_filter.mp hv₁
    have hi : u*(d*v) ∈ translatedInterval Y X := by
      rw [← Nat.mul_assoc]
      exact (mem_quotientInterval_iff (Nat.mul_pos hu0 hd)).mp h1
    refine ⟨d*v, ?_, Nat.mul_div_cancel_left v hd⟩
    simp only [L,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨(r05_mem_before_iff_full hbt hu).mpr ⟨hi,h2⟩,Nat.mul_dvd_mul_left d h3⟩

/-- Exact count for each original class, after removing the tested divisor d. -/
theorem actualClassM_eq_card {beta tau U X Y u d : ℕ} {t : Bool}
    (hbt : beta ≤ tau) (hu : u ∈ r05Classes beta U t)
    (hu0 : 0 < u) (hd : 0 < d) :
    actualClassM beta tau U X Y t u d =
      (classCofactors (r05Cut beta tau t) X Y u d).card := by
  simpa [wallCofactors] using actualClassM_mul_eq_card (j := 1) hbt hu hu0 hd

end GreavesFinite
#print axioms GreavesFinite.actualClassM_mul_eq_card
#print axioms GreavesFinite.actualClassM_eq_card

#print axioms GreavesFinite.tally_eq_length_filter
