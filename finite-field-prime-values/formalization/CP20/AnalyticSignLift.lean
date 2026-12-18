import CP20.MergedPosition

/-!
# Extracting an analytic small Artin–Schreier solution after division by a fixed scalar
-/
noncomputable section
open PowerSeries IsUltrametricDist Filter Topology
namespace CP20.Tate
variable {K T σ : Type} [NormedField K] [IsUltrametricDist K] [CharP K 2]
variable {R : UniformRing T K} {z : T → K} {r : ℝ}

def normalizeSign (y : K) := if ‖y‖ < 1 then y else y+1

omit [IsUltrametricDist K] in
theorem normalize_eq (y : K) : normalizeSign y^2+normalizeSign y = y^2+y := by
  rw [normalizeSign]
  split
  · rfl
  rw [CharTwo.add_sq,one_pow,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]

theorem normalize_norm {y : K} (hy : ‖y^2+y‖ < 1) : ‖normalizeSign y‖ = ‖y^2+y‖ := by
  have h : ‖normalizeSign y‖ < 1 := by
    rw [normalizeSign]
    split
    · assumption
    exact (Disc.preferred_split hy).mpr (by assumption)
  rw [← normalize_eq y]
  by_cases hz : normalizeSign y = 0
  · simp [hz]
  have hs : ‖normalizeSign y^2‖ < ‖normalizeSign y‖ := by
    rw [norm_pow,sq]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hz) h
  rw [norm_add_eq_max_of_norm_ne_norm hs.ne,max_eq_right hs.le]

theorem UniformRing.normalize (h : R.Mem (fun x => z x^2+z x))
    (hr : 0 ≤ r) (hr' : r < 1) (hb : ∀ x, ‖z x^2+z x‖ ≤ r) :
    R.Mem (fun x => normalizeSign (z x)) := by
  have approx (n : ℕ) : ∃ f, R.Mem f ∧ ∀ x, Near (r^(2^n)) (normalizeSign (z x)) (f x) := by
    induction n with
    | zero =>
      refine ⟨_,R.zero,?_⟩
      intro x
      rw [Near,sub_zero,pow_zero,pow_one,normalize_norm ((hb x).trans_lt hr')]
      exact hb x
    | succ n ih =>
      obtain ⟨f,hf,he⟩ := ih
      refine ⟨_,R.sub h (R.mul hf hf),?_⟩
      intro x
      rw [Near,← normalize_eq (z x),← sq,show normalizeSign (z x) -
          (normalizeSign (z x)^2 + normalizeSign (z x) - f x^2) =
          f x^2 - normalizeSign (z x)^2 by ring,pow_succ (2:ℕ) n,pow_mul]
      exact (he x).square.symm
  apply R.limit
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε hr'
  obtain ⟨f,hf,he⟩ := approx n
  exact ⟨f,hf,fun x => le_trans (he x) ((pow_le_pow_of_le_one hr hr'.le
    (Nat.lt_two_pow_self (n:=n)).le).trans hn.le)⟩

variable [CompleteSpace K] [IsAlgClosed K]
variable {f : (σ → integers K) → K} {c : K}

theorem PolyApprox.cancel_scalar (h : PolyApprox id (fun x => c*f x))
    (hc : c ≠ 0) (hf : ∀ x, ‖f x‖ ≤ 1) : PolyApprox id f := by
  obtain ⟨F,hF⟩ := h.analytic
  let G : MvPowerSeries σ K := fun m => c⁻¹*F m
  apply analytic_iff.mp
  refine ⟨G,?_,?_,?_⟩
  · intro m
    have hu := hF.gauss (b:=‖c‖) (fun x => by
      rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (hf _)) m
    change ‖c⁻¹*F m‖ ≤ 1
    rw [norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hc),mul_one];exact hu
  · apply (restricted_iff _).mpr
    simpa only [mul_zero] using ((restricted_iff _).mp hF.restricted).const_mul c⁻¹
  intro x
  have hh := (hF.values x).mul_left c⁻¹
  rw [inv_mul_cancel_left₀ hc] at hh
  apply hh.congr_fun
  intro m
  exact mul_assoc _ _ _

end CP20.Tate
