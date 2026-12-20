import CP20.SeparatedFirst

/-!
# The exact forbidden side at a separated endpoint, including equality
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {Y : ι → PowerSeries K} {H : Finset ι} {m i u : ℕ} {a : PowerSeries K} {g τ : K}

theorem jump_necessity (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1)
    (hy : ∀ a ∈ H, Cap (Y a) 1) (hc : ∀ a ∈ H, ‖coeff 1 (Y a)‖ = 1)
    (hm : 0 < m) (he : 4 ∣ m) (hu : 2^u ∣ m) (hs : 10^5*H.card^2 < 2^u)
    (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ < 1)
    (hv : Vseries Y H = 0) (hi : First (J Y 0) (J Y 1) H i)
    (hi' : ‖M (J Y 0) (J Y 1) H i‖ = 1)
    (h : ∀ A, LocalTest A a m → SeparatedSplits A Y H m g τ) :
    ‖τ‖^(expQ (jump m i)) < ‖g‖ := by
  by_contra! hb
  obtain ⟨F,p,hF,hB,hk,ho,hp⟩ := first_unit_line ht hm (by omega) hi hi' hi.lt hu hs
  have hA := weight_line ha hF hB
  obtain ⟨f,hf,hl⟩ := h _ hA
  let j := jump m i
  let Q := Polynomial.C (g⁻¹ * τ^(expQ j))*p
  have hq : ‖Q.coeff (weight m j i)‖ = ‖g‖⁻¹ * ‖τ‖^(expQ j) := by
    rw [Polynomial.coeff_C_mul,norm_mul,hk,mul_one,norm_mul,norm_inv,norm_pow]
  obtain ⟨h1,h2⟩ := jump_error_lt hg hg' hτ hb
  apply any_odd_test (Q:=Q) (n:=weight m j i) (fun n _ hn => by
    rw [Polynomial.coeff_C_mul,ho _ hn,mul_zero]) (h1.trans_eq hq.symm) (h2.trans_eq hq.symm)
  refine ⟨f,hf,?_⟩
  intro x hx
  obtain ⟨l,hr,hz⟩ := hl x hx
  have ht' : ‖coeff 0 (weightLine a F m x m)‖ = 1 := by rw [hA.leading,ht]
  have hn := separated_first (hA.bounded x hx) ht' hy hc hm he hg hg' hτ hv hi l hr
  dsimp only at hn
  rw [weight_head hF,hp] at hn
  unfold Q
  rw [hz,Polynomial.eval_mul,Polynomial.eval_C]
  exact hn

theorem separated_required (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1)
    (hy : ∀ a ∈ H, Cap (Y a) 1) (hc : ∀ a ∈ H, ‖coeff 1 (Y a)‖ = 1)
    (hin : Set.InjOn (J Y 0) H)
    (hm : 44 ≤ m) (he : 4 ∣ m) (hu : 2^u ∣ m) (hs : 10^5*H.card^2 < 2^u)
    (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ < 1)
    (hv : Vseries Y H ≠ 0 → ‖V (J Y 0) (J Y 1) H‖ = 1)
    (hi' : ∀ i, First (J Y 0) (J Y 1) H i → ‖M (J Y 0) (J Y 1) H i‖ = 1)
    (h : ∀ A, LocalTest A a m → SeparatedSplits A Y H m g τ) :
    SepPermitted Y H m g τ := by
  have hz := separated_necessity ha ht hy hc hm he hg hg' hτ hv h
  refine ⟨hz,?_⟩
  rcases H.eq_empty_or_nonempty with h0 | h0
  · exact Or.inl h0
  have hc' (a) (ha : a ∈ H) : J Y 1 a ≠ 0 :=
    norm_ne_zero_iff.mp ((hc a ha).trans_ne one_ne_zero)
  obtain ⟨i,hi,-⟩ := sheet_first hin hc' h0 hz
  exact Or.inr ⟨i,hi,jump_necessity ha ht hy hc (by omega) he hu hs hg hg' hτ hz hi (hi' _ hi) h⟩

end CP20.Tate
