import CP20.DiscResponse

/-!
# Size and comparison of the disc trace and its linear response
-/
noncomputable section
open PowerSeries IsUltrametricDist
namespace CP20.Tate
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {A E : PowerSeries K} {b η : ℝ} {d : ℕ}

omit [CompleteSpace K] in
theorem list_bound {ι : Type} {f : ι → K} {l : List ι} (hb : 0 ≤ b)
    (h : ∀ i ∈ l, ‖f i‖ ≤ b) : ‖(l.map f).sum‖ ≤ b := by
  induction l with
  | nil => simpa using hb
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.map_cons,List.sum_cons]
    exact (norm_add_le_max _ _).trans (max_le h.1 (ih h.2))

theorem Factor.root_unit (p : Factor A d η) {x : K} (hx : x ∈ discRoots A d) : ‖x‖ ≤ 1 :=
  ((p.roots x).mp (by rw [← p.disc_roots];exact Multiset.mem_coe.mpr hx)).1

variable [IsAlgClosed K]

theorem Shape.trace_bound (ha : Shape A d η) (s : ℕ) :
    ‖traceList A s (discRoots A d)‖ ≤ 1 := by
  obtain ⟨p⟩ := ha.factor
  apply list_bound zero_le_one
  intro x hx
  have h := p.root_unit hx
  have h' := ha.vanish.deriv.value_bound ha.bounded.deriv h
  rw [derivTraceTerm,norm_mul,norm_pow,norm_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) h)).trans (pow_le_one₀ (norm_nonneg _) h')

theorem Shape.response_bound (ha : Shape A d η) (hf : Fades E) (h : Cap E b) :
    ‖discResponse A E d‖ ≤ b := by
  obtain ⟨p⟩ := ha.factor
  apply list_bound h.nonneg
  intro x hx
  have hu := p.root_unit hx
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (ha.vanish.deriv.value_bound ha.bounded.deriv hu)).trans (hf.value_bound h hu)

variable [CharP K 2]

theorem Shape.P_near (ha : Shape A d η) (hd : 0 < d) (he : 2 ∣ d)
    (hf : Fades E) (h : Cap E b) (hb : b < 1) : Near b (discP (A+E) d) (discP A d) := by
  have h1 := ha.variation hd he hf h hb
  have h2 := ha.response_bound hf h
  rw [Near,← sub_add_cancel (discP (A+E) d-discP A d) (discResponse A E d)]
  refine (norm_add_le_max _ _).trans (max_le (h1.trans ?_) h2)
  rw [sq]
  exact mul_le_of_le_one_left h.nonneg hb.le

end CP20.Tate
