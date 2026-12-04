import Init

namespace Latin62

universe u v
variable {R : Type u} {S : Type v}
abbrev Coloring (R : Type u) (S : Type v) := R → Nat → S → Prop

structure Valid (E : Coloring R S) (d : R → Nat) : Prop where
  palette : ∀ r c, (∃ z, E r c z) ↔ c < d r
  cell : ∀ {r c z w}, E r c z → E r c w → z = w
  row : ∀ {r c e z}, E r c z → E r e z → c = e
  col : ∀ {r s c z}, E r c z → E s c z → r = s

def Step (E : Coloring R S) (a b : Nat) (r s : R) : Prop :=
  ∃ z, E r b z ∧ E s a z

inductive Reach (E : Coloring R S) (a b : Nat) (i : R) : R → Prop
  | root : Reach E a b i i
  | next {r s} : Reach E a b i r → Step E a b r s → Reach E a b i s

theorem root_no_a {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {i : R} {a : Nat} (hi : d i = a) : ¬ ∃ z, E i a z := by
  intro hz
  have hh := (h.palette i a).mp hz
  omega

theorem reach_prev {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b : Nat} {i r s : R} (hi : d i = a)
    (hr : Reach E a b i s) (edge : Step E a b r s) :
    Reach E a b i r := by
  rcases edge with ⟨z, hz, hsz⟩
  cases hr with
  | root => exact False.elim (root_no_a h hi ⟨z, hsz⟩)
  | next hp he =>
    rcases he with ⟨w, hw, hsw⟩
    have eqz := h.cell hsz hsw
    subst w
    have eqr := h.col hz hw
    subst r
    exact hp

theorem reach_has_a {E : Coloring R S} {a b : Nat} {i r : R}
    (h : Reach E a b i r) (hne : r ≠ i) : ∃ z, E r a z := by
  cases h with
  | root => exact False.elim (hne rfl)
  | next _ he =>
    obtain ⟨z, _, hz⟩ := he
    exact ⟨z,hz⟩

theorem reach_has_b {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b : Nat} {i r : R} (hi : d i = a) (hab : b < a)
    (hr : Reach E a b i r) : ∃ z, E r b z := by
  by_cases he : r = i
  · subst r
    apply (h.palette i b).mpr
    omega
  · have ha := (h.palette r a).mp (reach_has_a hr he)
    apply (h.palette r b).mpr
    omega

theorem reach_avoids_symbol {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b : Nat} {i r : R} {x : S} (hi : d i = a)
    (hr : Reach E a b i r) (hx : ∀ j, ¬ E j b x) :
    ¬ E r a x := by
  intro ha
  cases hr with
  | root => exact root_no_a h hi ⟨x,ha⟩
  | next _ he =>
    obtain ⟨z,hz,ha'⟩ := he
    have eq := h.cell ha ha'
    subst z
    exact hx _ hz

def flip (a b c : Nat) : Nat := if c = a then b else if c = b then a else c

theorem flip_flip (a b c : Nat) : flip a b (flip a b c) = c := by
  by_cases h : a = b
  · subst b
    by_cases hc : c = a
    · subst c
      simp [flip]
    · simp [flip,hc]
  · by_cases ha : c = a
    · subst c
      simp [flip,Ne.symm h]
    · by_cases hb : c = b
      · subst c
        simp [flip,Ne.symm h]
      · simp [flip,ha,hb]

noncomputable def switch (E : Coloring R S) (a b : Nat) (i : R) : Coloring R S := by
  classical
  exact fun r c z => if Reach E a b i r then E r (flip a b c) z else E r c z

theorem switch_on {E : Coloring R S} {a b : Nat} {i r : R} {c : Nat} {z : S}
    (hr : Reach E a b i r) : switch E a b i r c z ↔ E r (flip a b c) z := by
  classical
  simp [switch,hr]

theorem switch_off {E : Coloring R S} {a b : Nat} {i r : R} {c : Nat} {z : S}
    (hr : ¬ Reach E a b i r) : switch E a b i r c z ↔ E r c z := by
  classical
  simp [switch,hr]

theorem switch_cell {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b : Nat} {i r : R} {c : Nat} {z w : S}
    (hz : switch E a b i r c z) (hw : switch E a b i r c w) : z = w := by
  classical
  by_cases hr : Reach E a b i r
  · exact h.cell ((switch_on hr).mp hz) ((switch_on hr).mp hw)
  · exact h.cell ((switch_off hr).mp hz) ((switch_off hr).mp hw)

theorem switch_row {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b : Nat} {i r : R} {c e : Nat} {z : S}
    (hc : switch E a b i r c z) (he : switch E a b i r e z) : c = e := by
  classical
  by_cases hr : Reach E a b i r
  · have hh := h.row ((switch_on hr).mp hc) ((switch_on hr).mp he)
    have eq := congrArg (flip a b) hh
    simpa only [flip_flip] using eq
  · exact h.row ((switch_off hr).mp hc) ((switch_off hr).mp he)

theorem switch_col {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b : Nat} {i r s : R} (hi : d i = a) (hab : b < a)
    {c : Nat} {z : S}
    (hrc : switch E a b i r c z) (hsc : switch E a b i s c z) : r = s := by
  classical
  have hne : a ≠ b := by omega
  by_cases hr : Reach E a b i r <;> by_cases hs : Reach E a b i s
  · exact h.col ((switch_on hr).mp hrc) ((switch_on hs).mp hsc)
  · have e1 := (switch_on hr).mp hrc
    have e2 := (switch_off hs).mp hsc
    by_cases ca : c = a
    · subst c
      have e1' : E r b z := by simpa [flip] using e1
      exact False.elim (hs (Reach.next hr ⟨z,e1',e2⟩))
    · by_cases cb : c = b
      · subst c
        have e1' : E r a z := by simpa [flip,hne,Ne.symm hne] using e1
        exact False.elim (hs (reach_prev h hi hr ⟨z,e2,e1'⟩))
      · exact h.col (by simpa [flip,ca,cb] using e1) e2
  · have e1 := (switch_off hr).mp hrc
    have e2 := (switch_on hs).mp hsc
    by_cases ca : c = a
    · subst c
      have e2' : E s b z := by simpa [flip] using e2
      exact False.elim (hr (Reach.next hs ⟨z,e2',e1⟩))
    · by_cases cb : c = b
      · subst c
        have e2' : E s a z := by simpa [flip,hne,Ne.symm hne] using e2
        exact False.elim (hr (reach_prev h hi hs ⟨z,e1,e2'⟩))
      · exact h.col e1 (by simpa [flip,ca,cb] using e2)
  · exact h.col ((switch_off hr).mp hrc) ((switch_off hs).mp hsc)

#print axioms reach_prev
#print axioms reach_avoids_symbol
#print axioms switch_cell
#print axioms switch_row
#print axioms switch_col
theorem flip_reverse (a b c : Nat) : flip a b (flip b a c) = c := by
  by_cases h : a = b
  · subst b
    exact flip_flip a a c
  · by_cases ha : c = a
    · subst c
      simp [flip,h,Ne.symm h]
    · by_cases hb : c = b
      · subst c
        simp [flip]
      · simp [flip,ha,hb]

theorem reach_after_switch {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b : Nat} {i r : R} (hab : b < a) :
    Reach (switch E a b i) b a i r ↔ Reach E a b i r := by
  classical
  have hne : a ≠ b := by omega
  constructor
  · intro hr
    induction hr with
    | root => exact .root
    | @next r s hp he ih =>
      rcases he with ⟨z, hz, hw⟩
      have hz' : E r b z := by
        simpa [flip] using (switch_on ih).mp hz
      by_cases hs : Reach E a b i s
      · exact hs
      · have hw' := (switch_off hs).mp hw
        have eq := h.col hz' hw'
        subst s
        exact ih
  · intro hr
    induction hr with
    | root => exact .root
    | @next r s hp he ih =>
      have hs : Reach E a b i s := .next hp he
      rcases he with ⟨z,hz,hw⟩
      apply Reach.next ih
      refine ⟨z,?_,?_⟩
      · exact (switch_on hp).mpr (by simpa [flip] using hz)
      · exact (switch_on hs).mpr (by simpa [flip,hne,Ne.symm hne] using hw)

theorem switch_reverse {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b : Nat} {i : R} (hab : b < a) :
    switch (switch E a b i) b a i = E := by
  classical
  funext r c z
  apply propext
  have hh := reach_after_switch (i := i) (r := r) h hab
  by_cases hr : Reach E a b i r
  · have hr' := hh.mpr hr
    simp only [switch_on hr',switch_on hr,flip_reverse]
  · have hr' : ¬ Reach (switch E a b i) b a i r := fun t => hr (hh.mp t)
    simp only [switch_off hr',switch_off hr]

theorem switch_symbols {E : Coloring R S} {a b : Nat} {i r : R} {z : S} :
    (∃ c, switch E a b i r c z) ↔ ∃ c, E r c z := by
  classical
  by_cases hr : Reach E a b i r
  · constructor
    · rintro ⟨c,hc⟩
      exact ⟨flip a b c,(switch_on hr).mp hc⟩
    · rintro ⟨c,hc⟩
      refine ⟨flip a b c,(switch_on hr).mpr ?_⟩
      simpa only [flip_flip] using hc
  · simp only [switch_off hr]

theorem switch_palette_root {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b c : Nat} {i : R} (hi : d i = a) (hab : b < a) :
    (∃ z, switch E a b i i c z) ↔ c < a+1 ∧ c ≠ b := by
  classical
  have hr : Reach E a b i i := .root
  have hne : a ≠ b := by omega
  simp only [switch_on hr,h.palette,hi]
  by_cases ca : c = a
  · subst c
    simp [flip,hne] <;> omega
  · by_cases cb : c = b
    · subst c
      simp [flip,Ne.symm hne]
    · simp [flip,ca,cb] <;> omega

theorem switch_palette_other {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b c : Nat} {i r : R} (hab : b < a) (hri : r ≠ i) :
    (∃ z, switch E a b i r c z) ↔ c < d r := by
  classical
  by_cases hr : Reach E a b i r
  · have ha := (h.palette r a).mp (reach_has_a hr hri)
    have hne : a ≠ b := by omega
    simp only [switch_on hr,h.palette]
    by_cases ca : c = a
    · subst c
      simp [flip] <;> omega
    · by_cases cb : c = b
      · subst c
        simp [flip,Ne.symm hne] <;> omega
      · simp [flip,ca,cb]
  · simp only [switch_off hr,h.palette]

theorem switch_missing_b {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b : Nat} {i : R} {x : S} (hi : d i = a) (hab : b < a)
    (hx : ∀ r, ¬ E r b x) : ∀ r, ¬ switch E a b i r b x := by
  classical
  intro r hr
  by_cases hh : Reach E a b i r
  · apply reach_avoids_symbol h hi hh hx
    have hne : b ≠ a := by omega
    simpa [flip,hne] using (switch_on hh).mp hr
  · exact hx r ((switch_off hh).mp hr)

#print axioms switch_reverse
#print axioms switch_palette_root
#print axioms switch_palette_other
#print axioms switch_missing_b
noncomputable def base (E : Coloring R S) (a b : Nat) (i : R) : Coloring R S :=
  if b = a then E else switch E a b i

noncomputable def bump (d : R → Nat) (i : R) : R → Nat := by
  classical
  exact fun r => if r = i then d r + 1 else d r

noncomputable def insert (E : Coloring R S) (a b : Nat) (i : R) (x : S) : Coloring R S :=
  fun r c z => base E a b i r c z ∨ (r = i ∧ c = b ∧ z = x)

theorem base_symbols {E : Coloring R S} {a b : Nat} {i r : R} {z : S} :
    (∃ c, base E a b i r c z) ↔ ∃ c, E r c z := by
  by_cases hb : b = a
  · simp [base,hb]
  · simpa only [base,ite_eq_right hb] using
      (switch_symbols (E := E) (a := a) (b := b) (i := i) (r := r) (z := z))

theorem base_cell {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b c : Nat} {i r : R} {z w : S}
    (hz : base E a b i r c z) (hw : base E a b i r c w) : z = w := by
  by_cases hb : b = a
  · exact h.cell (by simpa [base,hb] using hz) (by simpa [base,hb] using hw)
  · exact switch_cell h (by simpa [base,hb] using hz) (by simpa [base,hb] using hw)

theorem base_row {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b c e : Nat} {i r : R} {z : S}
    (hc : base E a b i r c z) (he : base E a b i r e z) : c = e := by
  by_cases hb : b = a
  · exact h.row (by simpa [base,hb] using hc) (by simpa [base,hb] using he)
  · exact switch_row h (by simpa [base,hb] using hc) (by simpa [base,hb] using he)

theorem base_col {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b c : Nat} {i r s : R} {z : S} (hi : d i = a) (hab : b ≤ a)
    (hr : base E a b i r c z) (hs : base E a b i s c z) : r = s := by
  by_cases hb : b = a
  · exact h.col (by simpa [base,hb] using hr) (by simpa [base,hb] using hs)
  · exact switch_col (a := a) (b := b) (i := i) h hi (by omega) (by simpa [base,hb] using hr) (by simpa [base,hb] using hs)

theorem base_palette_root {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b c : Nat} {i : R} (hi : d i = a) (hab : b ≤ a) :
    (∃ z, base E a b i i c z) ↔ c < a+1 ∧ c ≠ b := by
  by_cases hb : b = a
  · subst b
    simp [base,h.palette,hi] <;> omega
  · simpa only [base,ite_eq_right hb] using
      (switch_palette_root (c := c) h hi (by omega : b < a))

theorem base_palette_other {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b c : Nat} {i r : R} (hab : b ≤ a) (hri : r ≠ i) :
    (∃ z, base E a b i r c z) ↔ c < d r := by
  by_cases hb : b = a
  · simp [base,hb,h.palette]
  · simpa only [base,ite_eq_right hb] using
      (switch_palette_other (c := c) h (by omega : b < a) hri)

theorem base_missing_col {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b : Nat} {i : R} {x : S} (hi : d i = a) (hab : b ≤ a)
    (hx : ∀ r, ¬ E r b x) : ∀ r, ¬ base E a b i r b x := by
  by_cases hb : b = a
  · simpa [base,hb] using hx
  · simpa only [base,ite_eq_right hb] using (switch_missing_b h hi (by omega : b < a) hx)

theorem insert_valid {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b : Nat} {i : R} {x : S} (hi : d i = a) (hab : b ≤ a)
    (hx : ∀ r, ¬ E r b x) (hix : ∀ c, ¬ E i c x) :
    Valid (insert E a b i x) (bump d i) := by
  classical
  have hcell : ¬ ∃ z, base E a b i i b z := by
    rw [base_palette_root h hi hab]
    simp
  have hrow : ¬ ∃ c, base E a b i i c x := by
    rw [base_symbols]
    exact fun ⟨c,hc⟩ => hix c hc
  have hcol := base_missing_col h hi hab hx
  constructor
  · intro r c
    by_cases hr : r = i
    · subst r
      rw [show bump d i i = a+1 by simp [bump,hi]]
      simp only [insert,eq_self,true_and]
      constructor
      · rintro ⟨z,hz|⟨hc,_⟩⟩
        · exact ((base_palette_root h hi hab).mp ⟨z,hz⟩).1
        · omega
      · intro hc
        by_cases hb : c = b
        · exact ⟨x,Or.inr ⟨hb,rfl⟩⟩
        · obtain ⟨z,hz⟩ := (base_palette_root h hi hab).mpr ⟨hc,hb⟩
          exact ⟨z,Or.inl hz⟩
    · simp only [insert,bump,hr,false_and,or_false]
      exact base_palette_other h hab hr
  · intro r c z w hz hw
    rcases hz with hz|⟨hr,hb,hz⟩ <;> rcases hw with hw|⟨hr',hb',hw⟩
    · exact base_cell h hz hw
    · subst r; subst c
      exact False.elim (hcell ⟨z,hz⟩)
    · subst r; subst c
      exact False.elim (hcell ⟨w,hw⟩)
    · exact hz.trans hw.symm
  · intro r c e z hc he
    rcases hc with hc|⟨hr,hb,hz⟩ <;> rcases he with he|⟨hr',hb',hz'⟩
    · exact base_row h hc he
    · subst r; subst z
      exact False.elim (hrow ⟨c,hc⟩)
    · subst r; subst z
      exact False.elim (hrow ⟨e,he⟩)
    · exact hb.trans hb'.symm
  · intro r s c z hr hs
    rcases hr with hr|⟨hri,hb,hz⟩ <;> rcases hs with hs|⟨hsi,hb',hz'⟩
    · exact base_col h hi hab hr hs
    · subst c; subst z
      exact False.elim (hcol r hr)
    · subst c; subst z
      exact False.elim (hcol s hs)
    · exact hri.trans hsi.symm

theorem insert_symbols {E : Coloring R S} {a b : Nat} {i r : R} {x z : S} :
    (∃ c, insert E a b i x r c z) ↔ (∃ c, E r c z) ∨ (r = i ∧ z = x) := by
  constructor
  · rintro ⟨c,hc|⟨hr,_,hz⟩⟩
    · exact Or.inl (base_symbols.mp ⟨c,hc⟩)
    · exact Or.inr ⟨hr,hz⟩
  · rintro (hc|⟨hr,hz⟩)
    · obtain ⟨c,hc⟩ := base_symbols.mpr hc
      exact ⟨c,Or.inl hc⟩
    · exact ⟨b,Or.inr ⟨hr,rfl,hz⟩⟩

def erase (E : Coloring R S) (i : R) (x : S) : Coloring R S :=
  fun r c z => E r c z ∧ ¬ (r = i ∧ z = x)

theorem erase_insert {E : Coloring R S} {a b : Nat} {i : R} {x : S}
    (hix : ∀ c, ¬ E i c x) :
    erase (insert E a b i x) i x = base E a b i := by
  funext r c z
  apply propext
  constructor
  · rintro ⟨hc,hn⟩
    rcases hc with hc|⟨hr,_,hz⟩
    · exact hc
    · exact False.elim (hn ⟨hr,hz⟩)
  · intro hc
    refine ⟨Or.inl hc,?_⟩
    rintro ⟨hr,hz⟩
    subst r; subst z
    obtain ⟨e,he⟩ := base_symbols.mp ⟨c,hc⟩
    exact hix e he

noncomputable def undo (W : Coloring R S) (a b : Nat) (i : R) (x : S) : Coloring R S :=
  if b = a then erase W i x else switch (erase W i x) b a i

theorem undo_insert {E : Coloring R S} {d : R → Nat} (h : Valid E d)
    {a b : Nat} {i : R} {x : S} (hab : b ≤ a) (hix : ∀ c, ¬ E i c x) :
    undo (insert E a b i x) a b i x = E := by
  unfold undo
  rw [erase_insert hix]
  by_cases hb : b = a
  · simp [base,hb]
  · simp only [base,ite_eq_right hb]
    exact switch_reverse h (by omega)

theorem insert_injective {E F : Coloring R S} {d : R → Nat}
    (hE : Valid E d) (hF : Valid F d)
    {a b e : Nat} {i : R} {x : S} (hi : d i = a) (hb : b ≤ a) (he : e ≤ a)
    (hx : ∀ r, ¬ E r b x) (hix : ∀ c, ¬ E i c x) (hFx : ∀ c, ¬ F i c x)
    (eq : insert E a b i x = insert F a e i x) : E = F ∧ b = e := by
  have hW := insert_valid hE hi hb hx hix
  have h1 : insert E a b i x i b x := Or.inr ⟨rfl,rfl,rfl⟩
  have h2 : insert E a b i x i e x := by
    rw [eq]
    exact Or.inr ⟨rfl,rfl,rfl⟩
  have hbe := hW.row h1 h2
  subst e
  refine ⟨?_,rfl⟩
  calc
    E = undo (insert E a b i x) a b i x := (undo_insert hE hb hix).symm
    _ = undo (insert F a b i x) a b i x := congrArg (fun W => undo W a b i x) eq
    _ = F := undo_insert hF he hFx

#print axioms insert_valid
#print axioms insert_symbols
#print axioms undo_insert
#print axioms insert_injective
def lengthsAt {n : Nat} (m : Fin n → Nat) (t : Nat) (r : Fin n) : Nat :=
  m r + if r.val < t then 1 else 0

def IsStage {n : Nat} (m : Fin n → Nat) (P : Fin n → S → Prop)
    (x : S) (t : Nat) (E : Coloring (Fin n) S) : Prop :=
  Valid E (lengthsAt m t) ∧
    ∀ r z, (∃ c, E r c z) ↔ P r z ∨ (r.val < t ∧ z = x)

abbrev Stage {n : Nat} (m : Fin n → Nat) (P : Fin n → S → Prop)
    (x : S) (t : Nat) := { E : Coloring (Fin n) S // IsStage m P x t E }

theorem missing_colour {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (T : Stage m P x t) (ht : t < n)
    (hm : t ≤ m ⟨t,ht⟩) (hx : ∀ r, ¬ P r x) :
    ∃ b, b ≤ m ⟨t,ht⟩ ∧ ∀ r, ¬ T.val r b x := by
  classical
  let a := m ⟨t,ht⟩
  by_cases h : ∃ b, b ≤ a ∧ ∀ r, ¬ T.val r b x
  · exact h
  · exfalso
    have hall : ∀ c, c < a+1 → ∃ r, T.val r c x := by
      intro c hc
      by_cases hh : ∃ r, T.val r c x
      · exact hh
      · exact False.elim (h ⟨c,by omega,fun r hr => hh ⟨r,hr⟩⟩)
    let f : Nat → Nat := fun c => if hc : c < a+1 then
      (Classical.choose (hall c hc)).val else 0
    have hf : ∀ c, c < a+1 → ∃ r, r.val = f c ∧ T.val r c x := by
      intro c hc
      refine ⟨Classical.choose (hall c hc),?_,Classical.choose_spec (hall c hc)⟩
      simp [f,hc]
    have hsmall : ∀ c, c < a+1 → f c < t := by
      intro c hc
      obtain ⟨r,hr,hE⟩ := hf c hc
      have hh := (T.property.2 r x).mp ⟨c,hE⟩
      rcases hh with hp|⟨hlt,_⟩
      · exact False.elim (hx r hp)
      · omega
    have hinj : ∀ c e, c < a+1 → e < a+1 → f c = f e → c = e := by
      intro c e hc he heq
      obtain ⟨r,hr,hc'⟩ := hf c hc
      obtain ⟨s,hs,he'⟩ := hf e he
      have hrs : r = s := Fin.ext (by omega)
      subst s
      exact T.property.1.row hc' he'
    have hn : ((List.range (a+1)).map f).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_map]
      apply List.Pairwise.imp_mem.mpr
      apply List.Pairwise.imp (S := fun c e => c ∈ List.range (a+1) →
        e ∈ List.range (a+1) → f c ≠ f e) ?_ List.nodup_range
      intro c e hne hc he hfe
      exact hne (hinj c e (List.mem_range.mp hc) (List.mem_range.mp he) hfe)
    have hsub : (List.range (a+1)).map f ⊆ List.range t := by
      intro y hy
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
      exact List.mem_range.mpr (hsmall c (List.mem_range.mp hc))
    have hlen := hn.length_le_of_subset hsub
    simp only [List.length_map,List.length_range] at hlen
    change t ≤ a at hm
    omega

theorem lengthsAt_bump {n t : Nat} (m : Fin n → Nat) (ht : t < n) :
    bump (lengthsAt m t) (⟨t,ht⟩ : Fin n) = lengthsAt m (t+1) := by
  classical
  funext r
  by_cases he : r.val = t
  · have hr : r = (⟨t,ht⟩ : Fin n) := Fin.ext he
    subst r
    simp [bump,lengthsAt]
  · have hr : r ≠ (⟨t,ht⟩ : Fin n) := fun h => he (congrArg Fin.val h)
    have hiff : r.val < t+1 ↔ r.val < t := by omega
    simp [bump,lengthsAt,hr,hiff]

theorem stage_insert {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (T : Stage m P x t) (ht : t < n) (hx : ∀ r, ¬ P r x)
    {b : Nat} (hb : b ≤ m ⟨t,ht⟩) (hmiss : ∀ r, ¬ T.val r b x) :
    IsStage m P x (t+1) (insert T.val (m ⟨t,ht⟩) b ⟨t,ht⟩ x) := by
  let i : Fin n := ⟨t,ht⟩
  have hi : lengthsAt m t i = m i := by simp [lengthsAt,i]
  have hix : ∀ c, ¬ T.val i c x := by
    intro c hc
    have h := (T.property.2 i x).mp ⟨c,hc⟩
    rcases h with hp|⟨hh,_⟩
    · exact hx i hp
    · simp [i] at hh
  constructor
  · rw [← lengthsAt_bump m ht]
    exact insert_valid T.property.1 hi hb hmiss hix
  · intro r z
    rw [insert_symbols,T.property.2]
    constructor
    · rintro ((hp|⟨hlt,he⟩)|⟨hr,he⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨by omega,he⟩
      · subst r
        exact Or.inr ⟨by simp,he⟩
    · rintro (hp|⟨hlt,he⟩)
      · exact Or.inl (Or.inl hp)
      · by_cases hh : r.val < t
        · exact Or.inl (Or.inr ⟨hh,he⟩)
        · exact Or.inr ⟨Fin.ext (by change r.val = t; omega),he⟩

noncomputable def stepMap {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (ht : t < n) (hm : t ≤ m ⟨t,ht⟩) (hx : ∀ r, ¬ P r x)
    (T : Stage m P x t) : Stage m P x (t+1) :=
  let h := missing_colour T ht hm hx
  ⟨insert T.val (m ⟨t,ht⟩) (Classical.choose h) ⟨t,ht⟩ x,
    stage_insert T ht hx (Classical.choose_spec h).1 (Classical.choose_spec h).2⟩

theorem stepMap_injective {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (ht : t < n) (hm : t ≤ m ⟨t,ht⟩) (hx : ∀ r, ¬ P r x) :
    Function.Injective (stepMap (m := m) (P := P) (x := x) ht hm hx) := by
  intro T U he
  let i : Fin n := ⟨t,ht⟩
  let hT := missing_colour T ht hm hx
  let hU := missing_colour U ht hm hx
  have hi : lengthsAt m t i = m i := by simp [lengthsAt,i]
  have ha (V : Stage m P x t) : ∀ c, ¬ V.val i c x := by
    intro c hc
    have h := (V.property.2 i x).mp ⟨c,hc⟩
    rcases h with hp|⟨hh,_⟩
    · exact hx i hp
    · simp [i] at hh
  have eq := congrArg Subtype.val he
  change insert T.val (m i) (Classical.choose hT) i x =
    insert U.val (m i) (Classical.choose hU) i x at eq
  have h := insert_injective T.property.1 U.property.1 hi
    (Classical.choose_spec hT).1 (Classical.choose_spec hU).1
    (Classical.choose_spec hT).2 (ha T) (ha U) eq
  exact Subtype.ext h.1

theorem stage_injection {n : Nat} (m : Fin n → Nat) (P : Fin n → S → Prop)
    (x : S) (hm : ∀ r, r.val ≤ m r) (hx : ∀ r, ¬ P r x) :
    ∀ t, t ≤ n → ∃ f : Stage m P x 0 → Stage m P x t, Function.Injective f := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨id,fun _ _ h => h⟩
  | succ t ih =>
    intro ht
    have hlt : t < n := by omega
    obtain ⟨f,hf⟩ := ih (by omega)
    exact ⟨stepMap hlt (hm ⟨t,hlt⟩) hx ∘ f,
      Function.Injective.comp (stepMap_injective hlt (hm ⟨t,hlt⟩) hx) hf⟩

#print axioms missing_colour
#print axioms stage_insert
#print axioms stepMap_injective
#print axioms stage_injection
-- A labeled ordinary Latin tableau: columns numbered from zero,
-- symbols from one; each row uses exactly 1,...,m(r).
def IsTableau {n : Nat} (m : Fin n → Nat) (E : Coloring (Fin n) Nat) : Prop :=
  Valid E m ∧ ∀ r z, (∃ c, E r c z) ↔ 0 < z ∧ z ≤ m r

abbrev Tableau {n : Nat} (m : Fin n → Nat) :=
  { E : Coloring (Fin n) Nat // IsTableau m E }

def positivePalette {n : Nat} (m : Fin n → Nat) (r : Fin n) (z : Nat) : Prop :=
  0 < z ∧ z ≤ m r

theorem tableau_stage0 {n : Nat} {m : Fin n → Nat} (T : Tableau m) :
    IsStage m (positivePalette m) 0 0 T.val := by
  constructor
  · have h : lengthsAt m 0 = m := by
      funext r
      simp [lengthsAt]
    rw [h]
    exact T.property.1
  · intro r z
    simpa [positivePalette] using T.property.2 r z

def shiftSymbols {R : Type u} (E : Coloring R Nat) : Coloring R Nat :=
  fun r c z => ∃ y, E r c y ∧ y+1=z

theorem shift_valid {R : Type u} {E : Coloring R Nat} {d : R → Nat}
    (h : Valid E d) : Valid (shiftSymbols E) d := by
  constructor
  · intro r c
    constructor
    · rintro ⟨z,y,hy,_⟩
      exact (h.palette r c).mp ⟨y,hy⟩
    · intro hc
      obtain ⟨y,hy⟩ := (h.palette r c).mpr hc
      exact ⟨y+1,y,hy,rfl⟩
  · intro r c z w hz hw
    obtain ⟨y,hy,he⟩ := hz
    obtain ⟨v,hv,hf⟩ := hw
    have eq := h.cell hy hv
    omega
  · intro r c e z hc he
    obtain ⟨y,hy,hyz⟩ := hc
    obtain ⟨v,hv,hvz⟩ := he
    have eq : y=v := by omega
    subst v
    exact h.row hy hv
  · intro r s c z hr hs
    obtain ⟨y,hy,hyz⟩ := hr
    obtain ⟨v,hv,hvz⟩ := hs
    have eq : y=v := by omega
    subst v
    exact h.col hy hv

theorem shift_injective {R : Type u} :
    Function.Injective (shiftSymbols (R := R)) := by
  intro E F he
  funext r c z
  apply propext
  constructor
  · intro hz
    have h : shiftSymbols E r c (z+1) := ⟨z,hz,rfl⟩
    rw [he] at h
    obtain ⟨v,hv,hvz⟩ := h
    have eq : v=z := by omega
    subst v
    exact hv
  · intro hz
    have h : shiftSymbols F r c (z+1) := ⟨z,hz,rfl⟩
    rw [←he] at h
    obtain ⟨v,hv,hvz⟩ := h
    have eq : v=z := by omega
    subst v
    exact hv

theorem final_tableau {n : Nat} {m : Fin n → Nat}
    (T : Stage m (positivePalette m) 0 n) :
    IsTableau (fun r => m r+1) (shiftSymbols T.val) := by
  constructor
  · have he : lengthsAt m n = fun r => m r+1 := by
      funext r
      simp [lengthsAt,r.isLt]
    rw [←he]
    exact shift_valid T.property.1
  · intro r z
    change (∃ c, shiftSymbols T.val r c z) ↔ 0 < z ∧ z ≤ m r+1
    constructor
    · rintro ⟨c,y,hy,he⟩
      have hh := (T.property.2 r y).mp ⟨c,hy⟩
      rcases hh with hp|⟨_,hz⟩
      · unfold positivePalette at hp
        omega
      · omega
    · rintro ⟨hpos,hbound⟩
      let y := z-1
      have hh : positivePalette m r y ∨ (r.val < n ∧ y=0) := by
        unfold positivePalette
        by_cases hy : y=0
        · exact Or.inr ⟨r.isLt,hy⟩
        · exact Or.inl ⟨by omega,by omega⟩
      obtain ⟨c,hc⟩ := (T.property.2 r y).mpr hh
      exact ⟨c,y,hc,by omega⟩

theorem tableau_injection {n : Nat} (m : Fin n → Nat)
    (hm : ∀ r, r.val ≤ m r) :
    ∃ f : Tableau m → Tableau (fun r => m r+1), Function.Injective f := by
  have hx : ∀ r, ¬ positivePalette m r 0 := by
    intro r
    simp [positivePalette]
  obtain ⟨f,hf⟩ := stage_injection m (positivePalette m) 0 hm hx n (Nat.le_refl n)
  let g : Tableau m → Stage m (positivePalette m) 0 0 := fun T =>
    ⟨T.val,tableau_stage0 T⟩
  let k : Stage m (positivePalette m) 0 n → Tableau (fun r => m r+1) :=
    fun T => ⟨shiftSymbols T.val,final_tableau T⟩
  have hg : Function.Injective g := by
    intro T U he
    exact Subtype.ext (congrArg (fun V : Stage m (positivePalette m) 0 0 => V.val) he)
  have hk : Function.Injective k := by
    intro T U he
    apply Subtype.ext
    exact shift_injective (congrArg Subtype.val he)
  exact ⟨k ∘ f ∘ g,Function.Injective.comp hk (Function.Injective.comp hf hg)⟩

-- Derive the staircase lower bound from a real tableau, not a conjecture.
theorem tableau_row_bound {n : Nat} {m : Fin n → Nat}
    (T : Tableau m) (hpos : ∀ r, 0 < m r)
    (hmono : ∀ r s, r.val ≤ s.val → m r ≤ m s) (r : Fin n) :
    r.val+1 ≤ m r := by
  classical
  have hrn := r.isLt
  have hrow : ∀ (j : Nat) (hj : j < r.val+1), ∃ z, T.val ⟨j,by omega⟩ 0 z := by
    intro j hj
    exact (T.property.1.palette ⟨j,by omega⟩ 0).mpr (hpos _)
  let f : Nat → Nat := fun j => if hj : j < r.val+1 then
    Classical.choose (hrow j hj)-1 else 0
  have hf : ∀ j (hj : j < r.val+1), ∃ z, T.val ⟨j,by omega⟩ 0 z ∧ f j=z-1 := by
    intro j hj
    refine ⟨Classical.choose (hrow j hj),Classical.choose_spec (hrow j hj),?_⟩
    simp [f,hj]
  have hsmall : ∀ j, j < r.val+1 → f j < m r := by
    intro j hj
    obtain ⟨z,hz,he⟩ := hf j hj
    have hp := (T.property.2 ⟨j,by omega⟩ z).mp ⟨0,hz⟩
    have hle := hmono ⟨j,by omega⟩ r (by simp; omega)
    omega
  have hinj : ∀ j k, j < r.val+1 → k < r.val+1 → f j=f k → j=k := by
    intro j k hj hk he
    obtain ⟨z,hz,hfz⟩ := hf j hj
    obtain ⟨w,hw,hfw⟩ := hf k hk
    have hp := (T.property.2 ⟨j,by omega⟩ z).mp ⟨0,hz⟩
    have hq := (T.property.2 ⟨k,by omega⟩ w).mp ⟨0,hw⟩
    have eq : z=w := by omega
    subst w
    exact congrArg Fin.val (T.property.1.col hz hw)
  have hn : ((List.range (r.val+1)).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_mem.mpr
    apply List.Pairwise.imp (S := fun j k => j ∈ List.range (r.val+1) →
      k ∈ List.range (r.val+1) → f j ≠ f k) ?_ List.nodup_range
    intro j k hne hj hk hfe
    exact hne (hinj j k (List.mem_range.mp hj) (List.mem_range.mp hk) hfe)
  have hs : (List.range (r.val+1)).map f ⊆ List.range (m r) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (hsmall j (List.mem_range.mp hj))
  have hlen := hn.length_le_of_subset hs
  simpa only [List.length_map,List.length_range] using hlen

#print axioms tableau_injection
#print axioms tableau_row_bound
-- A zero-length bottom row represents the extra singleton after growth.
def padLen {n : Nat} (m : Fin n → Nat) : Fin (n+1) → Nat :=
  Fin.cases 0 m

def padColor {n : Nat} (E : Coloring (Fin n) Nat) : Coloring (Fin (n+1)) Nat :=
  Fin.cases (fun _ _ => False) E

theorem pad_tableau {n : Nat} {m : Fin n → Nat} (T : Tableau m) :
    IsTableau (padLen m) (padColor T.val) := by
  constructor
  · constructor
    · intro r c
      refine Fin.cases ?_ (fun i => ?_) r
      · simp [padColor,padLen]
      · simpa [padColor,padLen] using T.property.1.palette i c
    · intro r c z w hz hw
      cases r using Fin.cases with
      | zero => simp [padColor] at hz
      | succ i =>
        exact T.property.1.cell (by simpa [padColor] using hz) (by simpa [padColor] using hw)
    · intro r c e z hc he
      cases r using Fin.cases with
      | zero => simp [padColor] at hc
      | succ i =>
        exact T.property.1.row (by simpa [padColor] using hc) (by simpa [padColor] using he)
    · intro r s c z hr hs
      cases r using Fin.cases with
      | zero => simp [padColor] at hr
      | succ i =>
        cases s using Fin.cases with
        | zero => simp [padColor] at hs
        | succ j =>
          exact congrArg Fin.succ (T.property.1.col
            (by simpa [padColor] using hr) (by simpa [padColor] using hs))
  · intro r z
    refine Fin.cases ?_ (fun i => ?_) r
    · simp [padColor,padLen]
      omega
    · simpa [padColor,padLen] using T.property.2 i z

def padTableau {n : Nat} {m : Fin n → Nat} (T : Tableau m) : Tableau (padLen m) :=
  ⟨padColor T.val,pad_tableau T⟩

theorem pad_injective {n : Nat} {m : Fin n → Nat} :
    Function.Injective (padTableau (m := m)) := by
  intro T U he
  apply Subtype.ext
  funext r c z
  have hh := congrArg (fun V : Tableau (padLen m) => V.val r.succ c z) he
  simpa [padTableau,padColor] using hh

theorem conjecture62_injections {n : Nat} (m : Fin n → Nat)
    (hpos : ∀ r, 0 < m r) (hmono : ∀ r s, r.val ≤ s.val → m r ≤ m s) :
    (∃ f : Tableau m → Tableau (fun r => m r+1), Function.Injective f) ∧
    (∃ f : Tableau m → Tableau (fun r => padLen m r+1), Function.Injective f) := by
  classical
  by_cases he : Nonempty (Tableau m)
  · obtain ⟨T⟩ := he
    have hm (r : Fin n) : r.val ≤ m r := by
      have h := tableau_row_bound T hpos hmono r
      omega
    have hp (r : Fin (n+1)) : r.val ≤ padLen m r := by
      refine Fin.cases ?_ (fun i => ?_) r
      · simp [padLen]
      · simpa [padLen] using tableau_row_bound T hpos hmono i
    obtain ⟨f,hf⟩ := tableau_injection m hm
    obtain ⟨g,hg⟩ := tableau_injection (padLen m) hp
    exact ⟨⟨f,hf⟩,⟨g ∘ padTableau,Function.Injective.comp hg pad_injective⟩⟩
  · constructor
    · exact ⟨fun T => False.elim (he ⟨T⟩),fun T _ _ => False.elim (he ⟨T⟩)⟩
    · exact ⟨fun T => False.elim (he ⟨T⟩),fun T _ _ => False.elim (he ⟨T⟩)⟩

#print axioms pad_injective
#print axioms conjecture62_injections
-- Explicit finite enumeration, including a proof of coverage and uniqueness.
def allSubsets {A : Type u} : List A → List (List A)
  | [] => [[]]
  | a :: l => allSubsets l ++ (allSubsets l).map (fun s => a :: s)

theorem subset_repr {A : Type u} (P : A → Prop) (l : List A) :
    ∃ s, s ∈ allSubsets l ∧ ∀ x, x ∈ s ↔ x ∈ l ∧ P x := by
  classical
  induction l with
  | nil => exact ⟨[],by simp [allSubsets],by simp⟩
  | cons a l ih =>
    obtain ⟨s,hs,he⟩ := ih
    by_cases ha : P a
    · refine ⟨a::s,?_,?_⟩
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨s,hs,rfl⟩))
      · intro x
        simp only [List.mem_cons,he]
        constructor
        · rintro (rfl|⟨hm,hp⟩)
          · exact ⟨Or.inl rfl,ha⟩
          · exact ⟨Or.inr hm,hp⟩
        · rintro ⟨(rfl|hm),hp⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hm,hp⟩
    · refine ⟨s,?_,?_⟩
      · exact List.mem_append.mpr (Or.inl hs)
      · intro x
        rw [he]
        simp only [List.mem_cons]
        constructor
        · rintro ⟨hm,hp⟩
          exact ⟨Or.inr hm,hp⟩
        · rintro ⟨(rfl|hm),hp⟩
          · exact False.elim (ha hp)
          · exact ⟨hm,hp⟩

noncomputable def uniqueList {A : Type u} : List A → List A
  | [] => []
  | a :: l => by
    classical
    exact if a ∈ uniqueList l then uniqueList l else a :: uniqueList l

theorem unique_mem {A : Type u} (l : List A) (x : A) :
    x ∈ uniqueList l ↔ x ∈ l := by
  classical
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a ∈ uniqueList l
    · have ha' := (ih a).mp ha
      rw [uniqueList,ite_eq_left ha,ih,List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl|hh)
        · exact ha'
        · exact hh
    · rw [uniqueList,ite_eq_right ha]
      simp only [List.mem_cons,ih]

theorem unique_nodup {A : Type u} (l : List A) : (uniqueList l).Nodup := by
  classical
  induction l with
  | nil => simp [uniqueList]
  | cons a l ih =>
    by_cases ha : a ∈ uniqueList l
    · simpa only [uniqueList,ite_eq_left ha] using ih
    · simp only [uniqueList,ite_eq_right ha,List.nodup_cons]
      exact ⟨ha,ih⟩

theorem le_sum_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl|hm
    · simp [List.sum_cons]
    · have hh := ih hm
      simp only [List.sum_cons]
      omega

def widthBound {n : Nat} (m : Fin n → Nat) : Nat := (List.ofFn m).sum

theorem width_le {n : Nat} (m : Fin n → Nat) (r : Fin n) : m r ≤ widthBound m := by
  exact le_sum_mem (List.mem_ofFn.mpr ⟨r,rfl⟩)

def grid (n w : Nat) : List (Fin n × Nat × Nat) :=
  (List.finRange n).flatMap (fun r =>
    (List.range w).flatMap (fun c =>
      (List.range (w+1)).map (fun z => (r,c,z))))

theorem grid_mem {n w : Nat} {r : Fin n} {c z : Nat} (hc : c < w) (hz : z ≤ w) :
    (r,c,z) ∈ grid n w := by
  exact List.mem_flatMap.mpr ⟨r,List.mem_finRange r,
    List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,
      List.mem_map.mpr ⟨z,List.mem_range.mpr (by omega),rfl⟩⟩⟩

def ofCells {n : Nat} (l : List (Fin n × Nat × Nat)) : Coloring (Fin n) Nat :=
  fun r c z => (r,c,z) ∈ l

noncomputable def tableauCandidates {n : Nat} (m : Fin n → Nat) : List (Tableau m) := by
  classical
  exact (allSubsets (grid n (widthBound m))).filterMap (fun l =>
    if h : IsTableau m (ofCells l) then some ⟨ofCells l,h⟩ else none)

theorem candidate_complete {n : Nat} {m : Fin n → Nat} (T : Tableau m) :
    T ∈ tableauCandidates m := by
  classical
  obtain ⟨s,hs,he⟩ := subset_repr (fun p : Fin n × Nat × Nat =>
    T.val p.1 p.2.1 p.2.2) (grid n (widthBound m))
  have eq : ofCells s = T.val := by
    funext r c z
    apply propext
    change (r,c,z) ∈ s ↔ T.val r c z
    rw [he]
    constructor
    · exact And.right
    · intro h
      have hc := (T.property.1.palette r c).mp ⟨z,h⟩
      have hz := ((T.property.2 r z).mp ⟨c,h⟩).2
      have hw := width_le m r
      exact ⟨grid_mem (by omega) (by omega),h⟩
  have hT : IsTableau m (ofCells s) := by rw [eq]; exact T.property
  unfold tableauCandidates
  apply List.mem_filterMap.mpr
  refine ⟨s,hs,?_⟩
  simp only [dite_eq_left hT,Option.some.injEq]
  exact Subtype.ext eq

noncomputable def enumerateTableaux {n : Nat} (m : Fin n → Nat) : List (Tableau m) :=
  uniqueList (tableauCandidates m)

theorem enumerate_nodup {n : Nat} (m : Fin n → Nat) : (enumerateTableaux m).Nodup :=
  unique_nodup _

theorem enumerate_complete {n : Nat} {m : Fin n → Nat} (T : Tableau m) :
    T ∈ enumerateTableaux m :=
  (unique_mem _ _).mpr (candidate_complete T)

noncomputable def LT {n : Nat} (m : Fin n → Nat) : Nat :=
  (enumerateTableaux m).length

theorem LT_le_of_injection {n k : Nat} {m : Fin n → Nat} {p : Fin k → Nat}
    (f : Tableau m → Tableau p) (hf : Function.Injective f) :
    LT m ≤ LT p := by
  have hn : ((enumerateTableaux m).map f).Nodup := by
    exact List.Pairwise.map f (fun a b h he => h (hf he)) (enumerate_nodup m)
  have hs : (enumerateTableaux m).map f ⊆ enumerateTableaux p := by
    intro T _
    exact enumerate_complete T
  have hl := hn.length_le_of_subset hs
  simpa only [LT,List.length_map] using hl

-- The two original inequalities, for every partition in increasing row order.
theorem conjecture62 {n : Nat} (m : Fin n → Nat)
    (hpos : ∀ r, 0 < m r) (hmono : ∀ r s, r.val ≤ s.val → m r ≤ m s) :
    LT m ≤ LT (fun r => m r+1) ∧
    LT m ≤ LT (fun r => padLen m r+1) := by
  obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := conjecture62_injections m hpos hmono
  exact ⟨LT_le_of_injection f hf, LT_le_of_injection g hg⟩

#print axioms candidate_complete
#print axioms enumerate_nodup
#print axioms enumerate_complete
#print axioms LT_le_of_injection
#print axioms conjecture62
-- The paper's type condition counts occurrences of each positive symbol.
-- Valid.row guarantees at most one such occurrence per physical row.
noncomputable def symbolRows {n : Nat} (E : Coloring (Fin n) Nat) (z : Nat) :
    List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun r => decide (∃ c, E r c z))

def conjugateRows {n : Nat} (m : Fin n → Nat) (z : Nat) : List (Fin n) :=
  (List.finRange n).filter (fun r => decide (z ≤ m r))

def IsTypeTableau {n : Nat} (m : Fin n → Nat) (E : Coloring (Fin n) Nat) : Prop :=
  Valid E m ∧ (∀ r c, ¬ E r c 0) ∧
    ∀ z, 0 < z → (symbolRows E z).length = (conjugateRows m z).length

theorem mem_symbolRows {n : Nat} {E : Coloring (Fin n) Nat} {z : Nat} {r : Fin n} :
    r ∈ symbolRows E z ↔ ∃ c, E r c z := by
  classical
  simp [symbolRows,List.mem_filter,List.mem_finRange]

theorem mem_conjugateRows {n : Nat} {m : Fin n → Nat} {z : Nat} {r : Fin n} :
    r ∈ conjugateRows m z ↔ z ≤ m r := by
  simp [conjugateRows,List.mem_filter,List.mem_finRange]

theorem nodup_symbolRows {n : Nat} (E : Coloring (Fin n) Nat) (z : Nat) :
    (symbolRows E z).Nodup := by
  classical
  unfold symbolRows
  exact List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)

theorem nodup_conjugateRows {n : Nat} (m : Fin n → Nat) (z : Nat) :
    (conjugateRows m z).Nodup := by
  unfold conjugateRows
  exact List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)

theorem map_nodup_on {A B : Type} {l : List A} {f : A → B}
    (hn : l.Nodup)
    (hi : ∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) :
    (l.map f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  apply List.Pairwise.imp_mem.mpr
  apply List.Pairwise.imp (S := fun a b => a ∈ l → b ∈ l → f a ≠ f b) ?_ hn
  intro a b hne ha hb he
  exact hne (hi a b ha hb he)

-- Each list of distinct symbols in a real row occupies distinct columns.
theorem row_capacity {n : Nat} {m : Fin n → Nat} {E : Coloring (Fin n) Nat}
    (h : Valid E m) (r : Fin n) (l : List Nat) (hn : l.Nodup)
    (hp : ∀ z, z ∈ l → ∃ c, E r c z) : l.length ≤ m r := by
  classical
  let f : Nat → Nat := fun z => if hz : z ∈ l then Classical.choose (hp z hz) else 0
  have hf (z : Nat) (hz : z ∈ l) : E r (f z) z := by
    simp only [f,dite_eq_left hz]
    exact Classical.choose_spec (hp z hz)
  have hmap := map_nodup_on (f := f) hn
    (fun a b ha hb he => h.cell (hf a ha) (he.symm ▸ hf b hb))
  have hsub : l.map f ⊆ List.range (m r) := by
    intro c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    exact List.mem_range.mpr ((h.palette r (f z)).mp ⟨z,hf z hz⟩)
  simpa only [List.length_map,List.length_range] using hmap.length_le_of_subset hsub

theorem full_row_excludes {n : Nat} {m : Fin n → Nat} {E : Coloring (Fin n) Nat}
    (h : Valid E m) (r : Fin n) (z : Nat) (hz : m r < z)
    (hp : ∀ y, 0 < y → y ≤ m r → ∃ c, E r c y) :
    ¬ ∃ c, E r c z := by
  intro he
  let l := (List.range (m r)).map Nat.succ
  have hl : ∀ y, y ∈ l ↔ 0 < y ∧ y ≤ m r := by
    intro y
    simp only [l,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨k,hk,rfl⟩
      omega
    · intro hy
      exact ⟨y-1,by omega,by omega⟩
  have hn : l.Nodup := map_nodup_on List.nodup_range (fun a b _ _ he => Nat.succ.inj he)
  have hzn : z ∉ l := fun hm => by have hh := (hl z).mp hm; omega
  have hcap := row_capacity h r (z::l) (List.nodup_cons.mpr ⟨hzn,hn⟩)
    (fun y hy => by
      rcases List.mem_cons.mp hy with rfl|hy
      · exact he
      · exact hp y ((hl y).mp hy).1 ((hl y).mp hy).2)
  simp [l] at hcap
  omega

theorem subset_equal_length_mem {A : Type} [BEq A] [LawfulBEq A]
    {l k : List A} (hn : l.Nodup) (hs : l ⊆ k) (he : l.length = k.length)
    {x : A} (hx : x ∈ k) : x ∈ l := by
  classical
  by_cases h : x ∈ l
  · exact h
  · exfalso
    have hh : l ⊆ k.erase x := by
      intro y hy
      have hyx : y ≠ x := by
        intro eq
        subst y
        exact h hy
      exact (List.mem_erase_of_ne hyx).mpr (hs hy)
    have hl := hn.length_le_of_subset hh
    rw [List.length_erase_of_mem hx] at hl
    have hp : 0 < k.length := List.length_pos_of_mem hx
    omega

theorem type_palette {n : Nat} {m : Fin n → Nat} {E : Coloring (Fin n) Nat}
    (h : IsTypeTableau m E) (z : Nat) (hz : 0 < z) :
    ∀ r, (∃ c, E r c z) ↔ z ≤ m r := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    have hs : symbolRows E z ⊆ conjugateRows m z := by
      intro r hr
      apply mem_conjugateRows.mpr
      by_cases hn : z ≤ m r
      · exact hn
      · exfalso
        have hlt : m r < z := by omega
        exact full_row_excludes h.1 r z hlt
          (fun y hy hym => (ih y (by omega) hy r).mpr hym) (mem_symbolRows.mp hr)
    intro r
    constructor
    · intro hr
      exact mem_conjugateRows.mp (hs (mem_symbolRows.mpr hr))
    · intro hr
      exact mem_symbolRows.mp (subset_equal_length_mem (nodup_symbolRows E z) hs
        (h.2.2 z hz) (mem_conjugateRows.mpr hr))

theorem type_iff_tableau {n : Nat} {m : Fin n → Nat} {E : Coloring (Fin n) Nat} :
    IsTypeTableau m E ↔ IsTableau m E := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro r z
    by_cases hz : z = 0
    · subst z
      simp only [Nat.lt_irrefl,false_and,iff_false]
      exact fun ⟨c,hc⟩ => h.2.1 r c hc
    · have hp : 0 < z := by omega
      simpa [hp] using type_palette h z hp r
  · intro h
    refine ⟨h.1,?_,?_⟩
    · intro r c hc
      have hp := ((h.2 r 0).mp ⟨c,hc⟩).1
      omega
    · intro z hz
      have he : symbolRows E z = conjugateRows m z := by
        classical
        unfold symbolRows conjugateRows
        congr 1
        funext r
        have hh := h.2 r z
        simp only [hz,true_and] at hh
        simp [hh]
      rw [he]

-- Count directly under the original type definition, by the same finite grid.
abbrev TypeTableau {n : Nat} (m : Fin n → Nat) :=
  { E : Coloring (Fin n) Nat // IsTypeTableau m E }

noncomputable def enumerateType {n : Nat} (m : Fin n → Nat) : List (TypeTableau m) :=
  (enumerateTableaux m).map (fun T => ⟨T.val,type_iff_tableau.mpr T.property⟩)

theorem enumerateType_complete {n : Nat} {m : Fin n → Nat} (T : TypeTableau m) :
    T ∈ enumerateType m := by
  apply List.mem_map.mpr
  exact ⟨⟨T.val,type_iff_tableau.mp T.property⟩,enumerate_complete _,Subtype.ext rfl⟩

theorem enumerateType_nodup {n : Nat} (m : Fin n → Nat) : (enumerateType m).Nodup := by
  unfold enumerateType
  exact List.Pairwise.map _ (fun a b h he => h (Subtype.ext (congrArg (fun T : TypeTableau m => T.val) he)))
    (enumerate_nodup m)

noncomputable def LTtype {n : Nat} (m : Fin n → Nat) : Nat := (enumerateType m).length

theorem LTtype_eq_LT {n : Nat} (m : Fin n → Nat) : LTtype m = LT m := by
  simp [LTtype,enumerateType,LT]

theorem conjecture62_original_type {n : Nat} (m : Fin n → Nat)
    (hpos : ∀ r, 0 < m r) (hmono : ∀ r s, r.val ≤ s.val → m r ≤ m s) :
    LTtype m ≤ LTtype (fun r => m r+1) ∧
    LTtype m ≤ LTtype (fun r => padLen m r+1) := by
  simpa only [LTtype_eq_LT] using conjecture62 m hpos hmono

#print axioms type_palette
#print axioms type_iff_tableau
#print axioms enumerateType_complete
#print axioms enumerateType_nodup
#print axioms conjecture62_original_type
-- Quantitative extension: count all free columns at a stage.
noncomputable def busyList {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (T : Stage m P x t) (ht : t < n) : List Nat := by
  classical
  exact (List.range (m ⟨t,ht⟩+1)).filter (fun b => decide (∃ r, T.val r b x))

noncomputable def freeList {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (T : Stage m P x t) (ht : t < n) : List Nat := by
  classical
  exact (List.range (m ⟨t,ht⟩+1)).filter (fun b => decide (¬ ∃ r, T.val r b x))

theorem busy_mem {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} {T : Stage m P x t} {ht : t < n} {b : Nat} :
    b ∈ busyList T ht ↔ b < m ⟨t,ht⟩+1 ∧ ∃ r, T.val r b x := by
  classical
  simp [busyList,List.mem_filter,List.mem_range]

theorem free_mem {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} {T : Stage m P x t} {ht : t < n} {b : Nat} :
    b ∈ freeList T ht ↔ b < m ⟨t,ht⟩+1 ∧ ¬ ∃ r, T.val r b x := by
  classical
  simp [freeList,List.mem_filter,List.mem_range]

theorem busy_nodup {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (T : Stage m P x t) (ht : t < n) : (busyList T ht).Nodup := by
  classical
  unfold busyList
  exact List.Nodup.sublist List.filter_sublist List.nodup_range

theorem free_nodup {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (T : Stage m P x t) (ht : t < n) : (freeList T ht).Nodup := by
  classical
  unfold freeList
  exact List.Nodup.sublist List.filter_sublist List.nodup_range

theorem filter_complement_length {A : Type} (p : A → Bool) (l : List A) :
    (l.filter p).length + (l.filter (fun a => !p a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases he : p a <;> simp [he] <;> omega

theorem free_busy_length {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (T : Stage m P x t) (ht : t < n) :
    (busyList T ht).length + (freeList T ht).length = m ⟨t,ht⟩+1 := by
  classical
  have he : (fun b => decide (¬ ∃ r, T.val r b x)) =
      (fun b : Nat => !(decide (∃ r, T.val r b x))) := by
    funext b
    by_cases h : ∃ r, T.val r b x <;> simp [h]
  unfold busyList freeList
  rw [he,filter_complement_length,List.length_range]

theorem busy_bound {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (T : Stage m P x t) (ht : t < n) (hx : ∀ r, ¬ P r x) :
    (busyList T ht).length ≤ t := by
  classical
  let l := busyList T ht
  let f : Nat → Nat := fun b => if hb : b ∈ l then
    (Classical.choose (busy_mem.mp hb).2).val else 0
  have hf : ∀ b (hb : b ∈ l), ∃ r, r.val = f b ∧ T.val r b x := by
    intro b hb
    refine ⟨Classical.choose (busy_mem.mp hb).2,?_,Classical.choose_spec (busy_mem.mp hb).2⟩
    simp [f,hb]
  have hi : ∀ b e, b ∈ l → e ∈ l → f b = f e → b = e := by
    intro b e hb he heq
    obtain ⟨r,hr,hb'⟩ := hf b hb
    obtain ⟨s,hs,he'⟩ := hf e he
    have hrs : r = s := Fin.ext (by omega)
    subst s
    exact T.property.1.row hb' he'
  have hsub : l.map f ⊆ List.range t := by
    intro k hk
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hk
    obtain ⟨r,hr,hE⟩ := hf b hb
    apply List.mem_range.mpr
    rcases (T.property.2 r x).mp ⟨b,hE⟩ with hp|⟨hlt,_⟩
    · exact False.elim (hx r hp)
    · omega
  have hn := map_nodup_on (f := f) (busy_nodup T ht) hi
  simpa only [List.length_map,List.length_range] using hn.length_le_of_subset hsub

theorem free_bound {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (T : Stage m P x t) (ht : t < n) (hx : ∀ r, ¬ P r x) :
    m ⟨t,ht⟩+1-t ≤ (freeList T ht).length := by
  have h := busy_bound T ht hx
  have he := free_busy_length T ht
  omega

noncomputable def freeColour {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (T : Stage m P x t) (ht : t < n) (hx : ∀ r, ¬ P r x)
    (j : Fin (m ⟨t,ht⟩+1-t)) : Nat :=
  (freeList T ht)[j.val]'(Nat.lt_of_lt_of_le j.isLt (free_bound T ht hx))

theorem freeColour_mem {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (T : Stage m P x t) (ht : t < n) (hx : ∀ r, ¬ P r x)
    (j : Fin (m ⟨t,ht⟩+1-t)) :
    freeColour T ht hx j ∈ freeList T ht := by
  exact List.getElem_mem _

theorem freeColour_injective {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (T : Stage m P x t) (ht : t < n) (hx : ∀ r, ¬ P r x) :
    Function.Injective (freeColour T ht hx) := by
  intro j k he
  apply Fin.ext
  exact (List.Nodup.getElem_inj (free_nodup T ht)).mp he

noncomputable def stepChoice {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (ht : t < n) (hx : ∀ r, ¬ P r x)
    (p : Stage m P x t × Fin (m ⟨t,ht⟩+1-t)) : Stage m P x (t+1) := by
  let T := p.1
  let b := freeColour T ht hx p.2
  have hb := free_mem.mp (freeColour_mem T ht hx p.2)
  exact ⟨insert T.val (m ⟨t,ht⟩) b ⟨t,ht⟩ x,
    stage_insert T ht hx (by omega) (fun r hr => hb.2 ⟨r,hr⟩)⟩

theorem stepChoice_injective {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (ht : t < n) (hx : ∀ r, ¬ P r x) :
    Function.Injective (stepChoice (m := m) (P := P) (x := x) ht hx) := by
  intro p q he
  let i : Fin n := ⟨t,ht⟩
  have hi : lengthsAt m t i = m i := by simp [lengthsAt,i]
  have ha (T : Stage m P x t) : ∀ c, ¬ T.val i c x := by
    intro c hc
    rcases (T.property.2 i x).mp ⟨c,hc⟩ with hp|⟨hlt,_⟩
    · exact hx i hp
    · simp [i] at hlt
  have hp := free_mem.mp (freeColour_mem p.1 ht hx p.2)
  have hq := free_mem.mp (freeColour_mem q.1 ht hx q.2)
  have eq := congrArg Subtype.val he
  change insert p.1.val (m i) (freeColour p.1 ht hx p.2) i x =
    insert q.1.val (m i) (freeColour q.1 ht hx q.2) i x at eq
  have h := insert_injective p.1.property.1 q.1.property.1 hi
    (by change freeColour p.1 ht hx p.2 ≤ m ⟨t,ht⟩; omega)
    (by change freeColour q.1 ht hx q.2 ≤ m ⟨t,ht⟩; omega)
    (fun r hr => hp.2 ⟨r,hr⟩) (ha p.1) (ha q.1) eq
  have hT : p.1 = q.1 := Subtype.ext h.1
  have hc : freeColour p.1 ht hx p.2 = freeColour p.1 ht hx q.2 := by
    rw [hT]
    simpa only [hT] using h.2
  exact Prod.ext hT (freeColour_injective p.1 ht hx hc)

#print axioms free_bound
#print axioms stepChoice_injective
-- Multiply the independently recoverable choices through every stage.
def factorAt {n : Nat} (m : Fin n → Nat) (i : Nat) : Nat :=
  if hi : i < n then m ⟨i,hi⟩+1-i else 1

def growthFactor {n : Nat} (m : Fin n → Nat) (t : Nat) : Nat :=
  ((List.range t).map (factorAt m)).prod

theorem growthFactor_succ {n t : Nat} (m : Fin n → Nat) (ht : t < n) :
    growthFactor m (t+1) = growthFactor m t * (m ⟨t,ht⟩+1-t) := by
  simp only [growthFactor,List.range_succ,List.map_append,List.prod_append,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one,factorAt,dite_eq_left ht]

noncomputable def expandStage {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (ht : t < n) (hx : ∀ r, ¬ P r x) (l : List (Stage m P x t)) :
    List (Stage m P x (t+1)) :=
  l.flatMap (fun T => (List.finRange (m ⟨t,ht⟩+1-t)).map
    (fun j => stepChoice ht hx (T,j)))

theorem expandStage_length {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (ht : t < n) (hx : ∀ r, ¬ P r x) (l : List (Stage m P x t)) :
    (expandStage ht hx l).length = l.length * (m ⟨t,ht⟩+1-t) := by
  induction l with
  | nil => simp [expandStage]
  | cons a l ih =>
    simp only [expandStage,List.flatMap_cons,List.length_append,List.length_map,
      List.length_finRange,List.length_cons]
    change (m ⟨t,ht⟩+1-t) + (expandStage ht hx l).length = (l.length+1)*(m ⟨t,ht⟩+1-t)
    rw [ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem expandStage_nodup {n t : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (ht : t < n) (hx : ∀ r, ¬ P r x) {l : List (Stage m P x t)}
    (hn : l.Nodup) : (expandStage ht hx l).Nodup := by
  unfold expandStage List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro T hT
    exact List.Pairwise.map _ (fun a b hne he =>
      hne (congrArg Prod.snd (stepChoice_injective ht hx he))) (List.nodup_finRange _)
  · apply List.Pairwise.imp _ hn
    intro a b hne u hu v hv he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    exact hne (congrArg Prod.fst (stepChoice_injective ht hx he))

theorem stage_many {n : Nat} {m : Fin n → Nat} {P : Fin n → S → Prop}
    {x : S} (hx : ∀ r, ¬ P r x) (l : List (Stage m P x 0)) (hn : l.Nodup) :
    ∀ t, t ≤ n → ∃ L : List (Stage m P x t),
      L.Nodup ∧ L.length = l.length * growthFactor m t := by
  intro t
  induction t with
  | zero =>
    intro ht
    exact ⟨l,hn,by simp [growthFactor]⟩
  | succ t ih =>
    intro ht
    have hlt : t < n := by omega
    obtain ⟨L,hL,he⟩ := ih (by omega)
    refine ⟨expandStage hlt hx L,expandStage_nodup hlt hx hL,?_⟩
    rw [expandStage_length,he,growthFactor_succ m hlt,Nat.mul_assoc]

theorem tableau_product {n : Nat} (m : Fin n → Nat) :
    LT m * growthFactor m n ≤ LT (fun r => m r+1) := by
  have hx : ∀ r, ¬ positivePalette m r 0 := by intro r; simp [positivePalette]
  let g : Tableau m → Stage m (positivePalette m) 0 0 :=
    fun T => ⟨T.val,tableau_stage0 T⟩
  let k : Stage m (positivePalette m) 0 n → Tableau (fun r => m r+1) :=
    fun T => ⟨shiftSymbols T.val,final_tableau T⟩
  have hg : Function.Injective g := by
    intro T U he
    exact Subtype.ext (congrArg (fun V : Stage m (positivePalette m) 0 0 => V.val) he)
  have hk : Function.Injective k := by
    intro T U he
    apply Subtype.ext
    exact shift_injective (congrArg Subtype.val he)
  let l := (enumerateTableaux m).map g
  have hn : l.Nodup := List.Pairwise.map _ (fun a b h he => h (hg he)) (enumerate_nodup m)
  obtain ⟨L,hL,he⟩ := stage_many hx l hn n (Nat.le_refl n)
  have hmap : (L.map k).Nodup :=
    List.Pairwise.map _ (fun a b h he => h (hk he)) hL
  have hsub : L.map k ⊆ enumerateTableaux (fun r => m r+1) := by
    intro T _
    exact enumerate_complete T
  have hh := hmap.length_le_of_subset hsub
  simpa only [List.length_map,he,l,LT] using hh

theorem tableau_product_padded {n : Nat} (m : Fin n → Nat) :
    LT m * growthFactor (padLen m) (n+1) ≤ LT (fun r => padLen m r+1) := by
  have h := LT_le_of_injection (padTableau (m := m)) pad_injective
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) (tableau_product (padLen m))

theorem conjecture62_product_original_type {n : Nat} (m : Fin n → Nat) :
    LTtype m * growthFactor m n ≤ LTtype (fun r => m r+1) ∧
    LTtype m * growthFactor (padLen m) (n+1) ≤ LTtype (fun r => padLen m r+1) := by
  simpa only [LTtype_eq_LT] using And.intro (tableau_product m) (tableau_product_padded m)

#print axioms expandStage_nodup
#print axioms stage_many
#print axioms tableau_product
#print axioms conjecture62_product_original_type
end Latin62
