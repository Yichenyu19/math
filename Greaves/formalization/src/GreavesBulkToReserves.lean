import GreavesWithhold

/-! End-to-end finite passage from the packet-law estimates of R37 through
actual reserve removal and single-shot joint bulk rounding, to the exact
integer bottom and free degree plans. -/

noncomputable section
namespace GreavesBulk

open Finset
open scoped BigOperators
open GreavesReserves GreavesRounding

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

def bottomErrConst (L Cπ : ℕ) (Cm Cp Ct Cw : ℝ) : ℝ :=
  max (L : ℝ) (Cm+Cp+(Cπ : ℝ)*Ct+Cw)

def freeErrConst (L Cπ : ℕ) (Cm Cp Ct : ℝ) : ℝ :=
  max (L : ℝ) (Cm+Cp+(Cπ : ℝ)*Ct)

/-- All the R37 bottom and free-label error estimates come from the same
integer bulk. In particular the long-mode bound is collective across classes,
and the top band vanishes exactly. The four strict room estimates needed to
instantiate the reserve plan may be obtained from fixed_smallness_gives_all_room. -/
theorem bulk_and_reserve_plans
    (C H S P free : Finset ℕ) (F : Finset (Finset ℕ))
    (Dst X L Cπ K : ℕ) (ρ ε Cm Cp Ct Cw : ℝ)
    (π : ℕ → ℝ) (w : Finset ℕ → ℝ) (T : γ → ℝ) (M : γ → ℕ → ℕ)
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hT : ∀ g, 0 ≤ T g)
    (hTsum : (∑ g, T g) ≤ 2*(X : ℝ)) (hDst : Dst ≤ X)
    (hpos : ∀ n ∈ C, 0 < n) (hdiv : ∀ n ∈ C, n.divisors.card ≤ L)
    (hπ : ∀ n ∈ C, 0 ≤ π n) (hw : ∀ s ∈ F, 0 ≤ w s)
    (hwSum : ∑ s ∈ F, w s = 1)
    (hS : ∀ l ∈ S, Squarefree l ∧ l ≤ Dst ∧ l.primeFactors ⊆ P \ free)
    (hF : ∀ s ∈ F, s ⊆ free)
    (hf : ∀ p ∈ free, Nat.Prime p ∧ p ∈ P ∧ p ≤ Dst)
    (hsep : ∀ p ∈ free, ∀ q ∈ P, p ≠ q → X < p*q)
    (hH : ∀ r ∈ H, Dst < r ∧ r ≤ X ∧ r ∉ free)
    (hC : ∀ l ∈ S, ∀ s ∈ F, packetColumn l s ∈ C)
    (hπpt : ∀ l ∈ S, ∀ s ∈ F, (ρ/(l : ℝ))*w s ≤ π (packetColumn l s))
    (hπhigh : ∀ d, 0 < d → moment C π d ≤ (Cπ : ℝ)/(d : ℝ))
    (hπlow : ∀ d ∈ S ∪ free, |moment C π d-1/(d : ℝ)| ≤ Cp*ε/(d : ℝ))
    (hband : ∀ d ∈ S ∪ free,
      (∑ r ∈ H, (1 : ℝ)/(Nat.lcm d r : ℝ)) ≤ Ct*ε/(d : ℝ))
    (hM : ∀ g d, d ∈ S ∪ free → |(M g d : ℝ) - T g/(d : ℝ)| ≤ Cm*(ε*T g)/(d : ℝ))
    (hWall : ∀ g d, d ∈ S →
      ((multiples H (M g) d : ℕ) : ℝ) ≤ Cw*(ε*T g)/(d : ℝ)) :
    ∃ u : γ → ↥(keep C H) → ℕ,
      (∀ r ∈ H, ∀ g, countIn u g r = 0) ∧
      (∀ d, X < d → (∑ g, countIn u g d) ≤ 2*Cπ+L) ∧
      (∀ g d, d ∈ S → |(bottomResidual H (M g) (countIn u g) d : ℝ) -
        multiples S (fun l => ρ*T g/(l : ℝ)) d| ≤
          bottomErrConst L Cπ Cm Cp Ct Cw*((ε*T g)/(d : ℝ)+1)) ∧
      (∀ g p, p ∈ free →
        |(((M g p : ℤ)-(countIn u g p : ℤ) : ℤ) : ℝ) -
            reserveMass S (ρ*T g)*incidenceMass F w p| ≤
          freeErrConst L Cπ Cm Cp Ct*((ε*T g)/(p : ℝ)+1)) ∧
      (∀ g (Cr Cf bmin : ℝ),
        DivisorClosed S → 1 ∈ S →
        (∀ l ∈ S, (∑ d ∈ S.filter (fun d => l ∣ d), (1 : ℝ)/(d : ℝ)) ≤ Cr/(l : ℝ)) →
        (∀ p ∈ free, bmin/(p : ℝ) ≤ incidenceMass F w p) →
        (∑ p ∈ free, (1 : ℝ)/(p : ℝ)) ≤ Cf →
        (∑ p ∈ free, incidenceMass F w p) = (K : ℝ)+1/2 →
        (let E := ε*T g
         let C₁ := bottomErrConst L Cπ Cm Cp Ct Cw
         let C₂ := freeErrConst L Cπ Cm Cp Ct
         let U₀ := reserveMass S (ρ*T g)
         C₁*(E*Cr+(Dst : ℝ)) < ρ*T g ∧
           C₂*(E+(Dst : ℝ)) < U₀*bmin ∧
           (K : ℝ)*(C₁*(E+1)+Cw*E)+C₂*(E*Cf+(Dst : ℝ)) < U₀/2 ∧
           ((K : ℝ)+1)*(C₁*(E+1))+C₂*(E*Cf+(Dst : ℝ)) < U₀/2) →
        ∃ ξ : ℕ → ℕ, ∃ m : ↥free → ℕ, ∃ k : NewRows S H ξ (M g) → ℕ,
          (∀ l ∈ S, 0 < ξ l) ∧
          (∀ p : ↥free, 0 < m p ∧ countIn u g p.val + m p = M g p.val) ∧
          (∀ d ∈ S, countIn u g d + GreavesLabels.divisorCountOn univ
            (baseValue S H ξ (M g)) d = M g d) ∧
          (∀ a : Copies S ξ, k (.inl a) = K ∨ k (.inl a) = K+1) ∧
          (∀ r : Copies H (M g), k (.inr r) = K) ∧
          (∑ i, k i) = ∑ p, m p) := by
  classical
  let reserve := reserveWeight S F ρ w
  have hfn : ∀ p ∈ free, p.Prime ∧ p ∈ P := fun p hp => ⟨(hf p hp).1,(hf p hp).2.1⟩
  have hfx : ∀ p ∈ free, p.Prime ∧ p ∈ P ∧ p ≤ X := fun p hp =>
      ⟨(hf p hp).1,(hf p hp).2.1,(hf p hp).2.2.trans hDst⟩
  obtain ⟨hres, hkeep⟩ := reserve_column_bounds C H S P free F Dst X ρ π w hρ hw hπ
    hS hF hfn hsep hH hπpt
  obtain ⟨hreserveLow, hreserveFree⟩ := reserve_short_moments C S P free F Dst X ρ w
    hS hF hfx hsep hDst hC hwSum
  obtain ⟨u, hTop0, hlocal, hlong⟩ := rounded_retained_bulk C H π reserve T X L Cπ
    hT hTsum hpos hdiv (fun n hn => (hres n hn).1)
    (fun n hn => (hres n (mem_filter.mp hn).1).2)
    (fun d hd => hπhigh d (by omega)) hπ
  have hloss (d : ℕ) (hd : 0 < d) (hdu : d ∈ S ∪ free) :
      0 ≤ moment (drop C H) π d ∧
        moment (drop C H) π d ≤ ((Cπ : ℝ)*Ct)*ε/(d : ℝ) :=
    top_loss_from_reciprocals C H π d ε Cπ Ct hπ (by positivity)
      (fun r hr => hπhigh _ (Nat.lcm_pos hd (by have h := (hH r hr).1; omega))) (hband d hdu)
  have hlow (g : γ) (d : ℕ) (hd : d ∈ S) :
      |(bottomResidual H (M g) (countIn u g) d : ℝ) - multiples S (fun l => ρ*T g/(l : ℝ)) d| ≤
        bottomErrConst L Cπ Cm Cp Ct Cw*((ε*T g)/(d : ℝ)+1) := by
    have hd0 := Nat.pos_of_ne_zero (hS d hd).1.ne_zero
    have hdu : d ∈ S ∪ free := mem_union_left _ hd
    have hF' := hloss d hd0 hdu
    exact bottom_error_from_bulk C H S π reserve (T g) ε Cm Cp ((Cπ : ℝ)*Ct) Cw L ρ
      (M g) (countIn u g) d hd0 (hT g) hε hkeep (hM g d hdu) (hπlow d hdu) hF'.1 hF'.2
      (hWall g d hd) (hlocal g d hd0 ((hS d hd).2.1.trans hDst)) (hreserveLow d hd)
  have hfree (g : γ) (p : ℕ) (hp : p ∈ free) :
      |(((M g p : ℤ)-(countIn u g p : ℤ) : ℤ) : ℝ)-reserveMass S (ρ*T g)*incidenceMass F w p| ≤
        freeErrConst L Cπ Cm Cp Ct*((ε*T g)/(p : ℝ)+1) := by
    have hp0 := (hf p hp).1.pos
    have hpu : p ∈ S ∪ free := mem_union_right _ hp
    have hF' := hloss p hp0 hpu
    exact free_error_from_bulk C H S π reserve (T g) ε Cm Cp ((Cπ : ℝ)*Ct) L ρ
      (incidenceMass F w p) (M g) (countIn u g) p hp0 (hT g) hε hkeep
      (hM g p hpu) (hπlow p hpu) hF'.1 hF'.2 (hlocal g p hp0 (hfx p hp).2.2)
      (hreserveFree p hp)
  refine ⟨u,hTop0,hlong,hlow,hfree,?_⟩
  intro g Cr Cf bmin hclosed h1 hrec hb hrecFree hbSum hrooms
  obtain ⟨hroom,hroomFree,hl,hu⟩ := hrooms
  let val : ↥free ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let P₀ : ℝ := ρ*T g
  let E : ℝ := ε*T g
  let C₁ : ℝ := bottomErrConst L Cπ Cm Cp Ct Cw
  let C₂ : ℝ := freeErrConst L Cπ Cm Cp Ct
  have hCr (p : ↥free) : 0 < val p ∧ val p ≤ Dst := ⟨(hf p p.property).1.pos,(hf p p.property).2.2⟩
  have htop : ((∑ r ∈ H, M g r : ℕ) : ℝ) ≤ Cw*E := by
    simpa [multiples, E] using hWall g 1 h1
  obtain ⟨ξ,m,k,hξ,hm,hB,hKS,hKH,he⟩ := one_class_reserve_plan S H (M g) (countIn u g)
    val (fun p : ↥free => incidenceMass F w p.val) Dst K P₀ Cr E C₁ C₂ Cf bmin (Cw*E)
    hclosed h1 (fun d hd => Nat.pos_of_ne_zero (hS d hd).1.ne_zero) (fun d hd => (hS d hd).2.1)
    hrec (mul_nonneg hε (hT g)) ((show (0 : ℝ) ≤ (L : ℝ) by positivity).trans (le_max_left _ _))
    ((show (0 : ℝ) ≤ (L : ℝ) by positivity).trans (le_max_left _ _))
    (mul_nonneg hρ (hT g)) (hlow g) hroom hCr (fun p => hb p p.property)
    (by
      change (∑ p : ↥free, (1 : ℝ)/(p.val : ℝ)) ≤ Cf
      rw [Finset.sum_coe_sort free (fun p => (1 : ℝ)/(p : ℝ))]
      exact hrecFree)
    (by rw [Finset.sum_coe_sort free (incidenceMass F w)]; exact hbSum)
    (fun p => hfree g p p.property) hroomFree htop hl hu
  exact ⟨ξ,m,k,fun l hl' => (hξ l hl').1,hm,hB,hKS,hKH,he⟩

#print axioms bulk_and_reserve_plans
end GreavesBulk
