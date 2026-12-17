import GreavesData
import GreavesCap
import GreavesRepair
import GreavesPrimeSupply
import GreavesFactorList
import GreavesSupplyData
import GreavesRepairSizedSupply

/-!
# The deterministic tail of R37

Apply the cap to the entire reconstructed list. This avoids needing to
distinguish the retained rows in the proof of the all-moduli bound: no
count increases at this step, and every count through X is unchanged.
All prime powers are tracked exactly through repair and final padding.
This file does not assert the existence of the input reconstruction.
-/
namespace GreavesFinite

theorem natProduct_pos_of_primes {ps : List Nat}
    (hp : ∀ p ∈ ps, IsPrime p) : 0 < natProduct ps := by
  induction ps with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    have hp' := (hp p (by simp)).1
    exact Nat.mul_pos (by omega : 0 < p)
      (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

theorem natProduct_le_pow_of_le {ps : List Nat} {X : Nat}
    (hp : ∀ p ∈ ps, p ≤ X) : natProduct ps ≤ X ^ ps.length := by
  induction ps with
  | nil => simp [natProduct]
  | cons p ps ih =>
    rw [natProduct, List.length_cons, Nat.pow_succ, Nat.mul_comm (X^ps.length)]
    exact Nat.mul_le_mul (hp p (by simp)) (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

/-- The product of a list of pairwise different primes is squarefree.
It suffices to peel a prime off the list once and use coprimality. -/
theorem sq_not_dvd_natProduct {ps : List Nat} {p : Nat} (hp : IsPrime p)
    (hnd : ps.Nodup) (hall : ∀ q ∈ ps, IsPrime q) : ¬ p^2 ∣ natProduct ps := by
  induction ps with
  | nil =>
    intro hd
    have hp1 := Nat.le_of_dvd (by decide : 0 < 1) (Nat.dvd_of_pow_dvd (by decide : 1 ≤ 2) hd)
    have := hp.1
    omega
  | cons q qs ih =>
    intro hd
    have hq := hall q (by simp)
    have hs : ∀ r ∈ qs, IsPrime r := fun r hr => hall r (List.mem_cons_of_mem _ hr)
    obtain ⟨hnq, htail⟩ := List.nodup_cons.mp hnd
    change p^2 ∣ q * natProduct qs at hd
    by_cases hpq : p ∣ q
    · have he := prime_dvd_prime hp hq hpq
      subst q
      rw [Nat.pow_two] at hd
      have hpos : 0 < p := by have := hp.1; omega
      exact hnq ((prime_dvd_product_iff hp hs).mp (Nat.dvd_of_mul_dvd_mul_left hpos hd))
    · exact ih htail hs (((prime_coprime_of_not_dvd hp hpq).pow_left 2).dvd_of_dvd_mul_left hd)

/-- An absent prime can be newly introduced, but no exponent ≥ 2 changes. -/
theorem repeated_power_iff_append {n p k : Nat} {ps : List Nat}
    (hp : IsPrime p) (hk : 2 ≤ k) (hnd : ps.Nodup)
    (hall : ∀ q ∈ ps, IsPrime q ∧ ¬ q ∣ n) :
    p^k ∣ n * natProduct ps ↔ p^k ∣ n := by
  refine ⟨?_, fun h => Nat.dvd_trans h (Nat.dvd_mul_right _ _)⟩
  intro hd
  have hs : ∀ q ∈ ps, IsPrime q := fun q hq => (hall q hq).1
  by_cases hm : p ∣ natProduct ps
  · have hn := (hall p ((prime_dvd_product_iff hp hs).mp hm)).2
    have hpow := ((prime_coprime_of_not_dvd hp hn).pow_left k).dvd_of_dvd_mul_left hd
    exact False.elim (sq_not_dvd_natProduct hp hnd hs (Nat.pow_dvd_of_le_of_pow_dvd hk hpow))
  · exact ((prime_coprime_of_not_dvd hp hm).pow_left k).dvd_of_dvd_mul_right hd

/-- Exact gain in the number of distinct prime divisors on adjoining a fresh list. -/
theorem distinctPrimeCount_append {n : Nat} {ps : List Nat}
    (hn : 0 < n) (hnd : ps.Nodup) (hall : ∀ q ∈ ps, IsPrime q ∧ ¬ q ∣ n) :
    distinctPrimeCount (n * natProduct ps) = distinctPrimeCount n + ps.length := by
  have hs : ∀ q ∈ ps, IsPrime q := fun q hq => (hall q hq).1
  have hpos := Nat.mul_pos hn (natProduct_pos_of_primes hs)
  have hdis : ∀ p ∈ primeDivisorList n, p ∉ ps :=
    fun p hm hpm => (hall p hpm).2 ((mem_primeDivisorList_iff hn).mp hm).2
  have hl := nodup_append_disjoint (primeDivisorList_nodup n) hnd hdis
  have heq : ∀ p, p ∈ primeDivisorList n ++ ps ↔ IsPrime p ∧ p ∣ n * natProduct ps := by
    intro p
    rw [List.mem_append, mem_primeDivisorList_iff hn]
    constructor
    · rintro (⟨hp, hd⟩ | hm)
      · exact ⟨hp, Nat.dvd_trans hd (Nat.dvd_mul_right _ _)⟩
      · exact ⟨hs p hm, Nat.dvd_trans (mem_dvd_product hm) (Nat.dvd_mul_left _ _)⟩
    · rintro ⟨hp,hd⟩
      rcases prime_dvd_mul hp hd with h | h
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr ((prime_dvd_product_iff hp hs).mp h)
  have h := distinctPrimeCount_eq_of_list hpos hl heq
  rw [List.length_append] at h
  exact h.symm

def repairedRow (X n : Nat) (rs : List Nat) : Nat :=
  capRow X n * natProduct rs

theorem repairedRow_support {X n p : Nat} {rs : List Nat} (hX : 0 < X)
    (hp : IsPrime p) (hr : ∀ q ∈ rs, IsPrime q ∧ q ≤ X) (hd : p ∣ repairedRow X n rs) :
    p ≤ X := by
  rcases prime_dvd_mul hp hd with h | h
  · have h1 : p^1 ∣ capRow X n := by simpa using h
    simpa using ((prime_pow_dvd_capRow_iff hp hX).mp h1).2
  · exact (hr p ((prime_dvd_product_iff hp (fun q hq => (hr q hq).1)).mp h)).2

theorem repairedRow_size {A J X T n : Nat} {rs : List Nat}
    (hX : 0 < X) (hXT : X ≤ T^2) (hn : 0 < n) (hA : n ≤ X^A)
    (hl : rs.length ≤ J) (hr : ∀ q ∈ rs, IsPrime q ∧ q ≤ X) :
    0 < repairedRow X n rs ∧ repairedRow X n rs ≤ T^(2*(A+J)) := by
  refine ⟨Nat.mul_pos (capRow_pos hn) (natProduct_pos_of_primes (fun q hq => (hr q hq).1)), ?_⟩
  have hcap := Nat.le_trans (Nat.le_of_dvd hn (capRow_dvd X n)) hA
  have hprod := Nat.le_trans (natProduct_le_pow_of_le (fun q hq => (hr q hq).2))
    (Nat.pow_le_pow_right hX hl)
  rw [Nat.pow_mul]
  have hpow := Nat.pow_le_pow_left hXT (A + J)
  rw [Nat.pow_add] at hpow
  exact Nat.le_trans (Nat.mul_le_mul hcap hprod) hpow

theorem nodup_map_of_inj_on_list {xs : List α} {f : α → Nat}
    (hn : xs.Nodup) (hinj : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hhead,htail⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih htail (fun j hj k hk =>
      hinj j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))⟩
    intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    have hji := hinj j (List.mem_cons_of_mem _ hj) i (by simp) he
    exact hhead (hji ▸ hj)

theorem divisorCount_map (xs : List α) (f : α → Nat) (d : Nat) :
    divisorCount (xs.map f) id d = divisorCount xs f d := by
  unfold divisorCount
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons, tally, tally, ih]
    rfl

#print axioms natProduct_pos_of_primes
#print axioms natProduct_le_pow_of_le
#print axioms sq_not_dvd_natProduct
#print axioms repeated_power_iff_append
#print axioms distinctPrimeCount_append
#print axioms repairedRow_support
#print axioms repairedRow_size
#print axioms nodup_map_of_inj_on_list
#print axioms divisorCount_map


/-- Honest input to the deterministic tail. These are exact counts *before*
the cap or either kind of labelling. No claim about the final support,
factor count, injectivity, or discrepancy enters this definition. -/
structure RawTable (xs : List α) (a : α → Nat) (Y X A C : Nat) : Prop where
  nodup : xs.Nodup
  card : xs.length = X
  positive : ∀ i ∈ xs, 0 < a i
  size : ∀ i ∈ xs, a i ≤ X^A
  short : ∀ d : Nat, 0 < d → d ≤ X → divisorCount xs a d = (Y+X)/d - Y/d
  long : ∀ d : Nat, X < d → divisorCount xs a d ≤ C

/-- Explicit hypotheses on repair labels. Cross-row avoidance of *old*
prime factors is deliberately not assumed. -/
structure RepairFor (xs : List α) (a : α → Nat) (rs : α → List Nat)
    (X T J : Nat) : Prop where
  local_tags : ∀ i ∈ xs, (rs i).Nodup ∧ (rs i).length ≤ J ∧
    ∀ p ∈ rs i, IsPrime p ∧ T < p ∧ p ≤ X ∧ ¬ p ∣ capRow X (a i)
  disjoint : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ rs i, p ∉ rs j

/-- No prime-supply or real-variable assertion is implicit: the only input
after the repair labels is the finite stock of candidates specified by
TerminalSupply. All three R03 padding hypotheses, the two pre-padding
count bounds and the distinct-prime witness lists are deduced. -/
theorem finiteR37_from_reconstruction (xs : List α) (a : α → Nat) (rs : α → List Nat)
    (Y X T U R A J C : Nat) (hX : 0 < X) (hXT : X ≤ T^2)
    (hr : RawTable xs a Y X A C) (hrp : RepairFor xs a rs X T J)
    (hsupply : TerminalSupply xs (fun i => repairedRow X (a i) (rs i)) X U R) :
    ∃ ys : List Nat, FiniteR37Data ys Y X T U R (max 2 (C+2*(A+J)+1)) (xs.flatMap rs).length := by
  let c : α → Nat := fun i => capRow X (a i)
  let m : α → Nat := fun i => repairedRow X (a i) (rs i)
  let old : α → List Nat := fun i => primeDivisorList (m i)
  have hT : 0 < T := by
    by_cases he : T = 0
    · rw [he] at hXT
      have hh : X ≤ 0 := by simpa using hXT
      omega
    · omega
  have hlower : ∀ i ∈ xs, ∀ p ∈ rs i, IsPrime p ∧ T < p := by
    intro i hi p hm
    have hh := (hrp.local_tags i hi).2.2 p hm
    exact ⟨hh.1,hh.2.1⟩
  have hupper : ∀ i ∈ xs, ∀ p ∈ rs i, IsPrime p ∧ p ≤ X := by
    intro i hi p hm
    have hh := (hrp.local_tags i hi).2.2 p hm
    exact ⟨hh.1,hh.2.2.1⟩
  have hms : ∀ i ∈ xs, 0 < m i ∧ m i ≤ T^(2*(A+J)) := by
    intro i hi
    exact repairedRow_size hX hXT (hr.positive i hi) (hr.size i hi)
      (hrp.local_tags i hi).2.1 (hupper i hi)
  have hmSupport : ∀ i ∈ xs, ∀ p, IsPrime p → p ∣ m i → p ≤ X :=
    fun i hi p hp hd => repairedRow_support hX hp (hupper i hi) hd
  have hcshort : ∀ d : Nat, 0 < d → d ≤ X →
      divisorCount xs c d = (Y+X)/d - Y/d := by
    intro d hd hdx
    exact (capRow_short_counts xs a hd hdx).trans (hr.short d hd hdx)
  have hclong : ∀ d : Nat, X < d → divisorCount xs c d ≤ C :=
    fun d hd => Nat.le_trans (capRow_all_counts xs a X d) (hr.long d hd)
  obtain ⟨hshort,hlong⟩ := repair_pre_padding_counts xs c rs Y X T C (2*(A+J))
    hT hXT hr.nodup hlower hrp.disjoint (fun i hi _ => hms i hi) hcshort hclong
  obtain ⟨pool,cand,hpn,hpa,hpd,hcand⟩ := hsupply
  obtain ⟨fresh,hfresh,hdis,hsize⟩ := padding_labels_from_supply xs m old X R U
    pool cand hr.nodup hpn hpa (Nat.le_trans (paddingLabelDemand_le xs old R) hpd) hcand
  let f : α → Nat := fun i => natProduct (fresh i)
  let b : α → Nat := fun i => m i * f i
  have hfp : ∀ i ∈ xs, ∀ p ∈ fresh i, IsPrime p :=
    fun i hi p hm => ((hfresh i hi).2.2 p hm).1
  have hfa : ∀ i ∈ xs, ∀ j ∈ xs, ∀ p ∈ fresh i, ¬ p ∣ m j := by
    intro i hi j hj p hm hd
    have h1 := hmSupport j hj p (hfp i hi p hm) hd
    have h2 := ((hfresh i hi).2.2 p hm).2
    omega
  have hcop := prime_lists_cross_coprime xs m fresh hfp hfa hdis
  have hfgt : ∀ i ∈ xs, 1 < f i := by
    intro i hi
    apply product_gt_one
    · intro h
      have hl := (hfresh i hi).2.1
      rw [h, List.length_nil] at hl
      omega
    · exact fun p hm => (hfp i hi p hm).1
  have hbig : ∀ i ∈ xs, ∀ e, e ∣ f i → 1 < e → X < e :=
    fun i hi => product_large_divisors X (fresh i) (hfresh i hi).2.2
  have hs : ∀ d : Nat, 0 < d → d ≤ X →
      ∃ e : Nat, e ≤ 1 ∧ divisorCount xs m d = (Y+X)/d - Y/d + e := by
    intro d hd hdx
    obtain ⟨e,he,_,hc⟩ := hshort d hd hdx
    exact ⟨e,he,hc⟩
  obtain ⟨hinj,_,hall⟩ := final_assembly xs m f Y X (C+2*(A+J)) hr.nodup
    hcop hfgt hbig hs hlong
  have hmap : ∀ d, divisorCount (xs.map b) id d = divisorCount xs b d :=
    fun d => divisorCount_map xs b d
  have hsame : ∀ d : Nat, 0 < d → d ≤ X →
      divisorCount (xs.map b) id d = divisorCount xs m d := by
    intro d hd hdx
    exact (hmap d).trans (fresh_padding_short_counts xs m f X d hd hdx hbig)
  refine ⟨xs.map b, nodup_map_of_inj_on_list hr.nodup hinj, ?_, ?_, ?_, ?_⟩
  · simpa only [List.length_map] using hr.card
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
    have hfresh_i : ∀ p ∈ fresh i, IsPrime p ∧ ¬ p ∣ m i :=
      fun p hm => ⟨hfp i hi p hm, hfa i hi i hi p hm⟩
    have hrs_i : ∀ p ∈ rs i, IsPrime p ∧ ¬ p ∣ c i :=
      fun p hm => ⟨(hlower i hi p hm).1, ((hrp.local_tags i hi).2.2 p hm).2.2.2⟩
    have hbi : 0 < b i := Nat.mul_pos (hms i hi).1 (Nat.lt_trans Nat.zero_lt_one (hfgt i hi))
    refine ⟨(hsize i hi).1, (hsize i hi).2, ?_, ?_⟩
    · apply (manyPrimeFactors_iff_distinctPrimeCount hbi).2
      change R < distinctPrimeCount (m i * natProduct (fresh i))
      rw [distinctPrimeCount_append (hms i hi).1 (hfresh i hi).1 hfresh_i, (hfresh i hi).2.1]
      exact padding_length_budget R (distinctPrimeCount (m i))
    · intro p k hp hk hd
      have hm := (repeated_power_iff_append hp hk (hfresh i hi).1 hfresh_i).mp hd
      have hc := (repeated_power_iff_append hp hk (hrp.local_tags i hi).1 hrs_i).mp hm
      exact ((prime_pow_dvd_capRow_iff hp hX).mp hc).2
  · intro d hd
    rw [hmap d]
    exact hall d hd
  · let e : Nat → Nat := fun d => tally (repairAdds c rs d) xs
    have heq : ∀ d : Nat, divisorCount xs m d = divisorCount xs c d + e d :=
      fun d => repair_count_split xs c rs d
    refine ⟨e, ?_, ?_⟩
    · intro d hd hdx
      obtain ⟨e',he',hz',hh'⟩ := hshort d hd hdx
      have hh : divisorCount xs m d = (Y+X)/d - Y/d + e' := hh'
      have het : e d = e' := by
        rw [heq d, hcshort d hd hdx] at hh
        exact Nat.add_left_cancel hh
      rw [het, hsame d hd hdx]
      exact ⟨he',hz',hh⟩
    · obtain ⟨ms,hdist,hlen,hmem⟩ := repair_short_support_bound xs c rs T X hlower
      refine ⟨ms,hdist,hlen,?_⟩
      intro d
      have hiff : d ∈ ms ↔ 0 < d ∧ d ≤ X ∧ divisorCount xs c d < divisorCount xs m d :=
        hmem d
      rw [hiff, heq d]
      omega

#print axioms finiteR37_from_reconstruction

/-- All repair labels are now constructed, rather than assumed. The stock
of last-stage primes may work for *any* permitted repair labelling; later
real-variable estimates supply exactly this uniformity. -/
theorem finiteR37_from_pools (xs : List α) (a : α → Nat) (bad : α → Bool)
    (pool : List Nat) (Y X T U R A J C : Nat) (hX : 0 < X) (hXT : X ≤ T^2)
    (hr : RawTable xs a Y X A C) (hnp : pool.Nodup)
    (hp : ∀ p ∈ pool, IsPrime p ∧ T < p ∧ p ≤ X)
    (hs : (xs.filter bad).length * J + 2*A ≤ pool.length)
    (hsupply : ∀ rs : α → List Nat, RepairFor xs a rs X T J →
       (∀ i ∈ xs, (rs i).length = if bad i then J else 0) →
       (∀ i ∈ xs, rs i ⊆ pool) →
       TerminalSupply xs (fun i => repairedRow X (a i) (rs i)) X U R) :
    ∃ ys : List Nat, FiniteR37Data ys Y X T U R (max 2 (C+2*(A+J)+1))
      ((xs.filter bad).length * J) := by
  have hold : ∀ i ∈ xs, bad i = true → 0 < a i ∧ a i ≤ X^A :=
    fun i hi _ => ⟨hr.positive i hi, hr.size i hi⟩
  obtain ⟨rs,hrow,_,hsep,_,hlen,_⟩ :=
    repair_labels_from_polynomial_pool xs a bad pool T X J A hX hXT hr.nodup hnp hp hold hs
  have hrepair : RepairFor xs a rs X T J := by
    refine ⟨?_,hsep⟩
    intro i hi
    have hi' := hrow i hi
    refine ⟨hi'.1,?_,?_⟩
    · rw [hi'.2.1]
      split <;> omega
    · intro p hm
      obtain ⟨_,hprime,hgt,hle,hnot⟩ := hi'.2.2 p hm
      exact ⟨hprime,hgt,hle,fun h => hnot (Nat.dvd_trans h (capRow_dvd X (a i)))⟩
  have hsup := hsupply rs hrepair (fun i hi => (hrow i hi).2.1)
    (fun i hi _ hm => ((hrow i hi).2.2 _ hm).1)
  rw [← hlen]
  exact finiteR37_from_reconstruction xs a rs Y X T U R A J C hX hXT hr hrepair hsup

#print axioms finiteR37_from_pools

end GreavesFinite
