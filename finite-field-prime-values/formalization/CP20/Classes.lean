import CP20.Arithmetic

/-!
# Polynomial progressions with prescribed leading coefficients (§1)

Given any representative F, a nonzero modulus S of degree b and a
nonnegative D, the class consists precisely of the polynomials congruent
to F modulo S and agreeing in all degrees ≥ b+D. It has q^D members.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Classes
variable {K : Type} [Field K] [Fintype K]

def short (K : Type) [Field K] [Fintype K] (D : ℕ) : Finset K[X] :=
  Finset.univ.image fun v => ((degreeLTEquiv K D).symm v).val

theorem mem_short {P : K[X]} {D : ℕ} :
    P ∈ short K D ↔ P.degree < (D : WithBot ℕ) := by
  rw [short,Finset.mem_image,← mem_degreeLT]
  constructor
  · rintro ⟨v,_,rfl⟩
    exact ((degreeLTEquiv K D).symm v).property
  · intro h
    exact ⟨degreeLTEquiv K D ⟨P,h⟩, Finset.mem_univ _, by simp⟩

theorem card_short (K : Type) [Field K] [Fintype K] (D : ℕ) :
    (short K D).card = Fintype.card K ^ D := by
  have hi : Function.Injective (fun v => ((degreeLTEquiv K D).symm v).val) :=
    fun _ _ he => (degreeLTEquiv K D).symm.injective (Subtype.ext he)
  rw [short,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fun,Fintype.card_fin]

theorem short_add {P Q : K[X]} {D : ℕ} (hp : P ∈ short K D) (hq : Q ∈ short K D) :
    P+Q ∈ short K D :=
  mem_short.mpr ((degree_add_le P Q).trans_lt (max_lt (mem_short.mp hp) (mem_short.mp hq)))

def progression (F S : K[X]) (D : ℕ) : Finset K[X] :=
  (short K D).image fun P => F + S * P

theorem card_progression (F : K[X]) {S : K[X]} (hS : S ≠ 0) (D : ℕ) :
    (progression F S D).card = Fintype.card K ^ D := by
  have hi : Function.Injective (fun P => F + S*P) :=
    fun _ _ he => mul_left_cancel₀ hS (add_left_cancel he)
  rw [progression,Finset.card_image_of_injective _ hi,card_short]

theorem mem_progression {F S Y : K[X]} {D : ℕ} (hS : S ≠ 0) :
    Y ∈ progression F S D ↔ S ∣ Y-F ∧ (Y-F).degree < ((S.natDegree+D:ℕ):WithBot ℕ) := by
  have hmul (P : K[X]) : (S*P).degree < ((S.natDegree+D:ℕ):WithBot ℕ) ↔
      P.degree < (D:WithBot ℕ) := by
    by_cases hp : P = 0
    · simp [hp]
    · rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hS hp),← natDegree_lt_iff_degree_lt hp,
        natDegree_mul hS hp]
      omega
  rw [progression,Finset.mem_image]
  constructor
  · rintro ⟨P,hp,rfl⟩
    rw [add_sub_cancel_left,hmul]
    exact ⟨dvd_mul_right _ _,mem_short.mp hp⟩
  · rintro ⟨⟨P,he⟩,hd⟩
    rw [he,hmul] at hd
    exact ⟨P,mem_short.mpr hd,by rw [← he,add_sub_cancel]⟩

theorem mem_class_iff {F S Y : K[X]} {D : ℕ} (hS : S ≠ 0) :
    Y ∈ progression F S D ↔ S ∣ Y-F ∧
      ∀ j, S.natDegree+D ≤ j → Y.coeff j = F.coeff j := by
  rw [mem_progression hS,degree_lt_iff_coeff_zero]
  simp only [coeff_sub,sub_eq_zero]

theorem degree_and_lead {F S Y : K[X]} {D : ℕ}
    (hF : F ≠ 0) (hS : S ≠ 0) (hw : S.natDegree+D ≤ F.natDegree) (hy : Y ∈ progression F S D) :
    Y.natDegree = F.natDegree ∧ Y.leadingCoeff = F.leadingCoeff := by
  have h := (mem_progression hS).mp hy |>.2
  have hd : (Y-F).degree < F.degree :=
    h.trans_le (by rw [degree_eq_natDegree hF]; exact_mod_cast hw)
  have he := leadingCoeff_add_of_degree_lt hd
  have hdeg := degree_add_eq_right_of_degree_lt hd
  rw [sub_add_cancel] at he hdeg
  exact ⟨natDegree_eq_of_degree_eq hdeg,he⟩

theorem progression_shift {F S Y u : K[X]} {D : ℕ} (hS : S ≠ 0)
    (hy : Y ∈ progression F S D) (hu : S ∣ u) (hd : u.natDegree < S.natDegree+D) :
    Y+u ∈ progression F S D := by
  obtain ⟨hm,he⟩ := (mem_progression hS).mp hy
  rw [mem_progression hS,add_sub_right_comm]
  refine ⟨dvd_add hm hu,(degree_add_le _ _).trans_lt (max_lt he ?_)⟩
  exact degree_le_natDegree.trans_lt (by exact_mod_cast hd)

end CP20.Classes
