import CP20.ColumnAnalytic

/-!
# Analyticity of c² times the actual Berlekamp statistic on a whole family
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Roots CP20.Wild
variable {K T : Type} [NormedField K] {A : T → PowerSeries K} {R : UniformRing T K}
variable {d : ℕ} {c a : K} {η : ℝ}

theorem UniformRing.Series.twice_series (h : R.Series A) : R.Series (fun x => twice (A x)) := by
  intro n
  simp only [twice,coeff_expand]
  by_cases hn : 2 ∣ n
  · simp only [ite_eq_left hn];exact h _
  simp only [ite_eq_right hn];exact R.zero

theorem UniformRing.Series.wild_series (h : R.Series A) (hc : ‖c‖ ≤ 1) :
    R.Series (fun x => wild (A x) c) := by
  have hx : R.Series (fun _ => X) := by simpa only [pow_one] using R.X_series 1
  exact h.twice_series.add ((UniformRing.C_series (R.constant _ hc)).mul hx)

theorem UniformTail.wild_series (h : UniformTail A) (c : K) :
    UniformTail (fun x => wild (A x) c) := by
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨2*N+2,?_⟩
  intro x n hn
  change ‖coeff n (wild (A x) c)‖ ≤ ε
  rw [wild,map_add,linear_coeff,ite_eq_right (by omega),add_zero,twice,coeff_expand]
  split
  · exact hN _ _ (by omega)
  rw [norm_zero];exact hε.le

def wildList (A : PowerSeries K) (c : K) (d : ℕ) :=
  discRoots (wild A c) (2*d)

def wildSign (A : PowerSeries K) (c : K) (d : ℕ) :=
  orient (wildList A c d)^2 + orient (wildList A c d)

variable [IsUltrametricDist K] [CompleteSpace K] [CharP K 2] [IsAlgClosed K]

theorem UniformRing.Series.scaled_sign (ha : R.Series A) (hf : UniformTail A)
    (hp : ∀ x, Shape (A x) d η) (hd : 0 < d)
    (hc : 0 < ‖c‖) (hc' : ‖c‖ ≤ 1) (hu : ‖a‖ = 1)
    (ht : ∀ x, Near η (coeff d (A x)) a) (hη₀ : 0 ≤ η) (hη : η < 1) :
    R.Mem (fun x => c^2 * wildSign (A x) c d) := by
  let p := fun x => Classical.choice ((hp x).wild_shape hd hc').factor
  have ht' (x) : Near η (coeff (2*d) (wild (A x) c)) a := by
    rw [wild,map_add,linear_coeff,ite_eq_right (by omega),add_zero,twice,coeff_expand_mul]
    exact ht x
  have h1 := (ha.wild_series hc').prepared p (hf.wild_series c) hu ht' hη₀ hη
  have h2 := h1.rev (n:=2*d) (fun x => (p x).degree.le)
  let L := fun x => wildList (A x) c d
  have hl (x) : (↑(L x) : Multiset K) = (p x).poly.roots := (p x).disc_roots
  have he (x) : Wild.rev (2*d) (p x).poly = revProd (L x) := by
    have hh := rev_factor (F:=(p x).poly) (hl x)
    rwa [(p x).degree,(p x).monic.leadingCoeff,map_one,one_mul] at hh
  have hr : R.Series (fun x => revProd (L x)) := by simp only [← he];exact h2
  refine ha.scaled_lists hf (fun x => (hp x).bounded) hr (d:=2*d) ?_ ?_ ?_
  · intro x
    rw [← Multiset.coe_card,hl,IsAlgClosed.card_roots_eq_natDegree,(p x).degree]
  · intro x
    exact Multiset.coe_nodup.mp (by rw [hl];exact (p x).wild_nodup (norm_pos_iff.mp hc))
  intro x z hz
  exact ((p x).wild_roots z).mp (by rw [← hl];exact Multiset.mem_coe.mpr hz)

end CP20.Tate
