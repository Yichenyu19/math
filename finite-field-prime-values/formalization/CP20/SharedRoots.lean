import CP20.DiscMultiplication

/-!
# A common multiset of roots for all the sheets at parameter zero
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
variable {K ι : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {G U A E : PowerSeries K} {d : ℕ} {η θ : ℝ} {x : K}

omit [CompleteSpace K] in
def Factor.times (p : Factor G d η) (ha : Shape A d θ) (hu : Fades U) (h : A = G*U) :
    Factor A d θ := by
  have he : A = (p.poly:PowerSeries K)*(p.unitSeries*U) := by rw [h,← mul_assoc,← p.equation]
  rw [he] at ha
  exact ⟨p.poly,p.unitSeries*U,he,p.monic,p.degree,
    prepare_from_factor ha p.prepared.monic (p.prepared.vanish.mul hu)⟩

theorem Factor.shared_deriv (p : Factor G d η) (ha : Shape A d θ) (hu : Fades U)
    (h : A = G*U) (hx : x ∈ discRoots G d) :
    value (derivative A) x = value (derivative G) x * value U x := by
  have hr : x ∈ p.poly.roots := by rw [← p.disc_roots];exact Multiset.mem_coe.mpr hx
  have h1 := (p.times ha hu h).at_root hr
  change value (derivative A) x = (Polynomial.derivative p.poly).eval x *
    value (p.unitSeries*U) x at h1
  rw [h1,p.at_root hr,p.prepared.vanish.mul_value hu (p.root_unit hx),mul_assoc]

omit [CompleteSpace K] in
theorem Factor.shared_sum (p : Factor G d η) (ha : Shape A d θ) (hu : Fades U)
    (h : A = G*U) {f g : K → K} (he : ∀ x ∈ discRoots G d, f x = g x) :
    ((discRoots A d).map f).sum = ((discRoots G d).map g).sum := by
  have hp : (discRoots A d).Perm (discRoots G d) := by
    apply Multiset.coe_eq_coe.mp
    rw [(p.times ha hu h).disc_roots,p.disc_roots]
    rfl
  rw [(hp.map f).sum_eq,List.map_congr_left he]

theorem Factor.shared_P (p : Factor G d η) (ha : Shape A d θ) (hu : Fades U)
    (h : A = G*U) : discP A d =
    ((discRoots G d).map fun x => x*(value (derivative G) x)^2*(value U x)^2).sum := by
  apply p.shared_sum ha hu h
  intro x hx
  rw [derivTraceTerm,pow_one,p.shared_deriv ha hu h hx,mul_pow,mul_assoc]

theorem Factor.shared_S (p : Factor G d η) (ha : Shape A d θ) (hu : Fades U)
    (h : A = G*U) : discS A d =
    ((discRoots G d).map fun x => value (derivative G) x * value U x).sum := by
  apply p.shared_sum ha hu h
  intro x hx
  rw [derivTraceTerm,pow_zero,one_mul,zero_add,pow_one,p.shared_deriv ha hu h hx]

theorem Factor.shared_L (p : Factor G d η) (ha : Shape A d θ) (hu : Fades U)
    (h : A = G*U) (E : PowerSeries K) : discResponse A E d =
    ((discRoots G d).map fun x => value (derivative G) x * (value E x * value U x)).sum := by
  apply p.shared_sum ha hu h
  intro x hx
  rw [p.shared_deriv ha hu h hx,mul_left_comm]

end CP20.Tate
