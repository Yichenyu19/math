import CP20.ScaleJet

/-!
# Constructing the tube model from first-order jets of the common and sheet functions
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {G Y U : PowerSeries K} {F T : K[X]} {δ : ℝ} {d : ℕ} {u u' y y' : K}

theorem PeakLevel.scale (h : PeakLevel F d) (hu : ‖u‖ = 1) :
    PeakLevel (Polynomial.C u*F) d where
  positive := h.positive
  degree := (Polynomial.natDegree_C_mul (norm_ne_zero_iff.mp
    (hu.trans_ne one_ne_zero))).trans h.degree
  cap := by
    rw [Polynomial.coe_mul,Polynomial.coe_C]
    exact ((Cap.C _).mono hu.le).unit_mul h.cap
  top := by rw [Polynomial.coeff_C_mul,norm_mul,hu,h.top,mul_one]

theorem model_jet (hg : JetBound G (F:PowerSeries K) (T:PowerSeries K) δ)
    (hu : JetBound U (C u) (C u'*X) δ) (hy : JetBound Y (C y) (C y'*X) δ)
    (hn : ‖u‖ = 1) {x : K} (hx : ‖x‖ ≤ 1) :
    JetBound (G*U+C x*(-(Y*U))) (levelSeries (Polynomial.C u*F) (u*y) x)
      (correctionPoly (Polynomial.C u*F) (Polynomial.C u*T)
        (Polynomial.C (u'*u⁻¹)*Polynomial.X) (x*(u*y)) (x*(-(u*y'))):PowerSeries K) δ := by
  have hδ := hg.nearby.nonneg
  have hj := (hg.sub ((JetBound.scalar x hx hδ).mul hy)).mul hu
  have hi : C u⁻¹ * C u = (1:PowerSeries K) := by
    rw [← map_mul,inv_mul_cancel₀ (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)),map_one]
  have he1 : G*U+C x*(-(Y*U)) = (G-C x*Y)*U := by ring
  have he2 : levelSeries (Polynomial.C u*F) (u*y) x = ((F:PowerSeries K)-C x*C y)*C u := by
    simp only [levelSeries,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_C,map_mul]
    ring
  rw [he1,he2]
  have hk : (correctionPoly (Polynomial.C u*F) (Polynomial.C u*T)
        (Polynomial.C (u'*u⁻¹)*Polynomial.X) (x*(u*y)) (x*(-(u*y'))):PowerSeries K) =
      ((T:PowerSeries K) - (0*C y+C x*(C y'*X)))*C u +
      ((F:PowerSeries K)-C x*C y)*(C u'*X) := by
    simp only [correctionPoly,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_X,
      Polynomial.coe_sub,Polynomial.coe_C,Polynomial.coe_neg,map_mul,map_neg]
    rw [show C u*(F:PowerSeries K)-C x*(C u*C y) = C u*((F:PowerSeries K)-C x*C y) by ring]
    rw [show C u'*C u⁻¹*X*(C u*((F:PowerSeries K)-C x*C y)) =
      (C u⁻¹ * C u) * (C u'*X*((F:PowerSeries K)-C x*C y)) by ring,hi]
    ring
  rw [hk]
  exact hj

theorem model_of_jets (hg : JetBound G (F:PowerSeries K) (T:PowerSeries K) δ)
    (hu : JetBound U (C u) (C u'*X) δ) (hy : JetBound Y (C y) (C y'*X) δ)
    (hn : ‖u‖ = 1) (hy' : ‖y‖ ≤ 1) (hf : PeakLevel F d) (ht : T.natDegree ≤ d+1)
    (he : 2 ∣ d) (hδ : δ < 1) : Nonempty (TubeApprox (G*U) (-(Y*U)) d δ) := by
  have hd := (fades_zero K).sub (hy.fades.mul hu.fades)
  rw [zero_sub] at hd
  exact ⟨⟨Polynomial.C u*F,Polynomial.C u*T,fun _ => Polynomial.C (u'*u⁻¹)*Polynomial.X,
    u*y,-(u*y'),hf.scale hn,he,(Polynomial.natDegree_C_mul_le _ _).trans ht,
    by rw [norm_mul,hn,one_mul];exact hy',hδ,hg.fades.mul hu.fades,hd,
    fun _ hx => (model_jet hg hu hy hn hx).nearby,
    fun _ hx => (model_jet hg hu hy hn hx).next⟩⟩

end CP20.Tate
