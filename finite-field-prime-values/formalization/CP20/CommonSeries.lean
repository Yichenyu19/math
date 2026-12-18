import CP20.TubeJetModel

/-!
# The common polynomial-in-a-quadratic family with bounded formal coefficient functions
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K]
variable {q : K} {B : K[X]} {m : ℕ} {D : ℕ → PowerSeries K}

def commonSeries (q : K) (D : ℕ → PowerSeries K) (B : K[X]) (m : ℕ) :=
  ∑ k ∈ range (m+1), rescale q (D k) * (B:PowerSeries K)^k

def commonBase (D : ℕ → PowerSeries K) (B : K[X]) (m : ℕ) :=
  ∑ k ∈ range (m+1), Polynomial.C (coeff 0 (D k)) * B^k

def commonFirst (q : K) (D : ℕ → PowerSeries K) (B : K[X]) (m : ℕ) :=
  ∑ k ∈ range (m+1), Polynomial.C (q*coeff 1 (D k)) * Polynomial.X * B^k

theorem poly_sum_coe {ι : Type} (H : Finset ι) (f : ι → K[X]) :
    ((∑ i ∈ H, f i : K[X]) : PowerSeries K) = ∑ i ∈ H, (f i : PowerSeries K) := by
  ext n;rw [Polynomial.coeff_coe,Polynomial.finsetSum_coeff,map_sum]
  simp only [Polynomial.coeff_coe]

theorem common_degree (D : ℕ → PowerSeries K) (hb : B.natDegree = 2) (m : ℕ) :
    (commonBase D B m).natDegree ≤ 2*m := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_pow,hb]
  rw [mem_range] at hk;omega

theorem common_top (D : ℕ → PowerSeries K) (hb : B.natDegree = 2) (hm : B.Monic) (m : ℕ) :
    (commonBase D B m).coeff (2*m) = coeff 0 (D m) := by
  rw [commonBase,sum_range_succ,Polynomial.coeff_add,Polynomial.finsetSum_coeff]
  have hf : (B^m).natDegree = 2*m := by rw [Polynomial.natDegree_pow,hb,mul_comm]
  rw [Polynomial.coeff_C_mul,← hf,(hm.pow m).coeff_natDegree,mul_one]
  suffices (∑ k ∈ range m, (Polynomial.C (coeff 0 (D k))*B^k).coeff (B^m).natDegree) = 0 by
    rw [this,zero_add]
  apply Finset.sum_eq_zero
  intro k hk
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
  rw [hf,Polynomial.natDegree_pow,hb]
  rw [mem_range] at hk;omega

theorem common_first_degree (q : K) (D : ℕ → PowerSeries K)
    (hb : B.natDegree = 2) (m : ℕ) :
    (commonFirst q D B m).natDegree ≤ 2*m+1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  rw [mul_assoc]
  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
  rw [Polynomial.natDegree_X,Polynomial.natDegree_pow,hb]
  rw [mem_range] at hk;omega

variable [IsUltrametricDist K]

theorem common_jet (hq : ‖q‖ < 1) (hD : ∀ k ≤ m, Cap (D k) 1)
    (hB : Cap (B:PowerSeries K) 1) :
    JetBound (commonSeries q D B m) (commonBase D B m : PowerSeries K)
      (commonFirst q D B m : PowerSeries K) ‖q‖ := by
  rw [commonSeries,commonBase,commonFirst,poly_sum_coe,poly_sum_coe]
  apply JetBound.sum (norm_nonneg _)
  intro k hk
  have h : Cap ((B:PowerSeries K)^k) 1 := by simpa only [one_pow] using hB.pow k
  have hf : Fades ((B:PowerSeries K)^k) := by rw [← Polynomial.coe_pow];exact fades_poly _
  rw [mem_range] at hk
  have hh := ((hD k (by omega)).rescale_jet hq).mul (JetBound.fixed h hf (norm_nonneg _))
  simpa only [Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,Polynomial.coe_pow,
    mul_zero,add_zero] using hh

theorem common_data (hq : ‖q‖ < 1) (hD : ∀ k ≤ m, Cap (D k) 1)
    (hB : Cap (B:PowerSeries K) 1) (hb : B.natDegree = 2) (hm : B.Monic)
    (hp : 0 < m) (ht : ‖coeff 0 (D m)‖ = 1) :
    PeakLevel (commonBase D B m) (2*m) ∧ Shape (commonSeries q D B m) (2*m) ‖q‖ := by
  have hj := common_jet hq hD hB
  have hc : ‖(commonBase D B m).coeff (2*m)‖ = 1 := by rw [common_top D hb hm m,ht]
  have he : PeakLevel (commonBase D B m) (2*m) :=
    ⟨by omega,le_antisymm (common_degree D hb m)
      (Polynomial.le_natDegree_of_ne_zero (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero))),
      hj.base,hc⟩
  refine ⟨he,?_⟩
  have h := he.shape.perturbed (hj.fades.sub (fades_poly _)) hj.nearby hq
  rw [add_sub_cancel,max_eq_right (norm_nonneg _)] at h
  exact h

end CP20.Tate
