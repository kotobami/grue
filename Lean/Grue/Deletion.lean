import Grue.DNF
/-!
# Part 2(c): Two Readings of Deletion and a Criterion for Deletion-Minimality

The condition "deleting anything further fails to preserve Γ-equivalence with the formula under
analysis" admits two readings:

* one-at-a-time: deleting a single disjunct or a single literal;
* simultaneous: deleting several disjuncts and/or literals at once.

Since deleting a literal weakens (broadens) a formula whereas deleting a disjunct strengthens
(narrows) it, one might suspect that breaking Γ-equivalence under every single-step deletion
could still allow a simultaneous deletion to preserve it. Here we prove that this **never
happens**: both readings define the same notion.
-/

namespace Grue
variable {A : Type}

/-- Case `c` with literal `l` deleted. -/
def Case.drop (c : Case A) (l : Lit A) : Case A := fun x => x ∈ c ∧ x ≠ l

/-- Formula `D` with disjunct `c` deleted. -/
def DNF.dropCase (D : DNF A) (c : Case A) : DNF A := fun d => d ∈ D ∧ d ≠ c

/-- Formula `D` with literal `l` deleted from disjunct `c`. -/
def DNF.dropLit (D : DNF A) (c : Case A) (l : Lit A) : DNF A :=
  fun d => (d ∈ D ∧ d ≠ c) ∨ d = c.drop l

/-- Single-step deletion (one disjunct or one literal). -/
inductive DeletesOne : DNF A → DNF A → Prop
  | case {S : DNF A} {c : Case A} : c ∈ S → DeletesOne (S.dropCase c) S
  | lit {S : DNF A} {c : Case A} {l : Lit A} : c ∈ S → l ∈ c → DeletesOne (S.dropLit c l) S

/-- Zero or more single-step deletions. -/
inductive DeletesSteps : DNF A → DNF A → Prop
  | refl (S) : DeletesSteps S S
  | step {P Q S} : DeletesOne Q S → DeletesSteps P Q → DeletesSteps P S

theorem Case.drop_subset (c : Case A) (l : Lit A) : c.drop l ⊆ c := fun _ h => h.1

theorem Case.drop_ne {c : Case A} {l : Lit A} (h : l ∈ c) : c.drop l ≠ c := fun e => by
  have : l ∈ c.drop l := by rw [e]; exact h
  exact this.2 rfl

open Classical in
/-- A single-step deletion is a strict deletion. -/
theorem DeletesOne.deletes {P S : DNF A} (h : DeletesOne P S) : Deletes P S := by
  cases h with
  | @case _ c hc =>
    refine ⟨⟨fun d => if d = c then none else some d, ?_, ?_⟩, fun e => ?_⟩
    · intro a b hab
      dsimp only at hab
      split at hab
      · cases hab
      · cases hab; exact fun _ h => h
    · intro d
      constructor
      · rintro ⟨hd, hne⟩; exact ⟨d, hd, by simp [hne]⟩
      · rintro ⟨a, ha, h⟩
        dsimp only at h
        split at h
        · cases h
        · next hne => cases h; exact ⟨ha, hne⟩
    · have : c ∈ S.dropCase c := by rw [e]; exact hc
      exact this.2 rfl
  | @lit _ c l hc hl =>
    refine ⟨⟨fun d => if d = c then some (c.drop l) else some d, ?_, ?_⟩, fun e => ?_⟩
    · intro a b hab
      dsimp only at hab
      split at hab
      · next he => cases hab; cases he; exact c.drop_subset l
      · cases hab; exact fun _ h => h
    · intro d
      constructor
      · rintro (⟨hd, hne⟩ | rfl)
        · exact ⟨d, hd, by simp [hne]⟩
        · exact ⟨c, hc, by simp⟩
      · rintro ⟨a, ha, h⟩
        dsimp only at h
        split at h
        · cases h; exact .inr rfl
        · next hne => cases h; exact .inl ⟨ha, hne⟩
    · have : c ∈ S.dropLit c l := by rw [e]; exact hc
      rcases this with h | h
      · exact h.2 rfl
      · exact c.drop_ne hl h.symm

/-! ## Equivalence of one-at-a-time and simultaneous deletion -/

open Classical in
/-- Any simultaneous strict deletion factors through a first single-step deletion followed by a further deletion. -/
theorem Deletes.exists_one {P S : DNF A} (hS : S.Finite) (h : Deletes P S) :
    ∃ Q, DeletesOne Q S ∧ DeletesEq P Q := by
  by_cases h1 : ∃ c, c ∈ S ∧ DeletesEq P (S.dropCase c)
  · obtain ⟨c, hc, hP⟩ := h1
    exact ⟨_, .case hc, hP⟩
  -- Remaining case: no disjunct can be deleted wholesale
  obtain ⟨⟨f, hf, hP⟩, hne⟩ := h
  -- Every valid deletion map keeps all disjuncts and sends distinct disjuncts to distinct cases
  have total : ∀ g : Case A → Option (Case A), (∀ c d, g c = some d → d ⊆ c) →
      (∀ d, d ∈ P ↔ ∃ c, c ∈ S ∧ g c = some d) → ∀ c, c ∈ S → ∃ d, g c = some d := by
    intro g hg hgP c hc
    refine Classical.byContradiction fun hn => h1 ⟨c, hc, g, hg, fun d => ?_⟩
    rw [hgP d]
    constructor
    · rintro ⟨x, hx, e⟩
      exact ⟨x, ⟨hx, fun h => hn ⟨d, h ▸ e⟩⟩, e⟩
    · rintro ⟨x, hx, e⟩; exact ⟨x, hx.1, e⟩
  have inj : ∀ g : Case A → Option (Case A), (∀ c d, g c = some d → d ⊆ c) →
      (∀ d, d ∈ P ↔ ∃ c, c ∈ S ∧ g c = some d) →
      ∀ c₁ c₂, c₁ ∈ S → c₂ ∈ S → g c₁ = g c₂ → c₁ = c₂ := by
    intro g hg hgP c₁ c₂ h₁ h₂ e
    refine Classical.byContradiction fun hn => h1 ⟨c₁, h₁, g, hg, fun d => ?_⟩
    rw [hgP d]
    constructor
    · rintro ⟨x, hx, ex⟩
      by_cases hxc : x = c₁
      · exact ⟨c₂, ⟨h₂, fun h => hn h.symm⟩, by rw [← e, ← hxc]; exact ex⟩
      · exact ⟨x, ⟨hx, hxc⟩, ex⟩
    · rintro ⟨x, hx, ex⟩; exact ⟨x, hx.1, ex⟩
  -- Induction on the size of cases
  have main : ∀ n (g : Case A → Option (Case A)), (∀ c d, g c = some d → d ⊆ c) →
      (∀ d, d ∈ P ↔ ∃ c, c ∈ S ∧ g c = some d) → ∀ c, c ∈ S →
      (∃ L : List (Lit A), L.length ≤ n ∧ ∀ x, x ∈ c → x ∈ L) → g c ≠ some c →
      ∃ Q, DeletesOne Q S ∧ DeletesEq P Q := by
    intro n
    induction n with
    | zero =>
      rintro g hg hgP c hc ⟨L, hL, hcL⟩ hgc
      obtain ⟨d, hd⟩ := total g hg hgP c hc
      refine absurd ?_ hgc
      rw [hd]; congr 1
      have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hL)
      subst hnil
      exact Case.ext fun x => ⟨hg c d hd x, fun hx => nomatch hcL x hx⟩
    | succ n ih =>
      rintro g hg hgP c hc ⟨L, hL, hcL⟩ hgc
      obtain ⟨d, hd⟩ := total g hg hgP c hc
      have hsub := hg c d hd
      have : ∃ l, l ∈ c ∧ ¬ l ∈ d := Classical.byContradiction fun hn => hgc <| by
        rw [hd]; congr 1
        exact Case.ext fun x => ⟨hsub x, fun hx => Classical.byContradiction fun hxd => hn ⟨x, hx, hxd⟩⟩
      obtain ⟨l, hl, hld⟩ := this
      have hde : d ⊆ c.drop l := fun x hx => ⟨hsub x hx, fun e => hld (e ▸ hx)⟩
      have hce : c.drop l ≠ c := c.drop_ne hl
      by_cases heS : c.drop l ∈ S
      · -- Case where deleting `l` from `c` collides with another existing case `e`
        have hsize : ∃ L' : List (Lit A), L'.length ≤ n ∧ ∀ x, x ∈ c.drop l → x ∈ L' := by
          refine ⟨L.filter fun x => decide (x ≠ l), ?_, fun x hx => ?_⟩
          · have := filter_length_lt (fun x => decide (x ≠ l)) L l (hcL l hl) (by simp)
            omega
          · simpa using ⟨hcL x hx.1, hx.2⟩
        obtain ⟨d₂, hd₂⟩ := total g hg hgP _ heS
        by_cases hde₂ : d₂ = c.drop l
        · -- If `e` stays unchanged, swap the targets
          subst hde₂
          have hdne : d ≠ c.drop l := fun e =>
            hce (inj g hg hgP _ _ heS hc (by rw [hd₂, hd, e]))
          let g' : Case A → Option (Case A) := fun x =>
            if x = c.drop l then some d else if x = c then some (c.drop l) else g x
          have g'e : g' (c.drop l) = some d := by simp [g']
          have g'c : g' c = some (c.drop l) := by simp [g', Ne.symm hce]
          have g'x : ∀ x, x ≠ c.drop l → x ≠ c → g' x = g x := fun x h₁ h₂ => by simp [g', h₁, h₂]
          refine ih g' ?_ ?_ (c.drop l) heS hsize ?_
          · intro a b hab
            by_cases h₁ : a = c.drop l
            · subst h₁; rw [g'e] at hab; cases hab; exact hde
            · by_cases h₂ : a = c
              · subst h₂; rw [g'c] at hab; cases hab; exact a.drop_subset l
              · rw [g'x a h₁ h₂] at hab; exact hg a b hab
          · intro b
            rw [hgP b]
            constructor
            · rintro ⟨x, hx, ex⟩
              by_cases h₁ : x = c.drop l
              · subst h₁; rw [hd₂] at ex; exact ⟨c, hc, by rw [g'c]; exact ex⟩
              · by_cases h₂ : x = c
                · subst h₂; rw [hd] at ex; exact ⟨_, heS, by rw [g'e]; exact ex⟩
                · exact ⟨x, hx, by rw [g'x x h₁ h₂]; exact ex⟩
            · rintro ⟨x, hx, ex⟩
              by_cases h₁ : x = c.drop l
              · subst h₁; rw [g'e] at ex; exact ⟨c, hc, by rw [hd]; exact ex⟩
              · by_cases h₂ : x = c
                · subst h₂; rw [g'c] at ex; exact ⟨_, heS, by rw [hd₂]; exact ex⟩
                · exact ⟨x, hx, by rw [← g'x x h₁ h₂]; exact ex⟩
          · rw [g'e]; exact fun e => hdne (Option.some.inj e)
        · exact ih g hg hgP _ heS hsize fun e => hde₂ (Option.some.inj (hd₂.symm.trans e))
      · -- Non-colliding case: simply delete `l` from `c`
        refine ⟨S.dropLit c l, .lit hc hl,
          fun x => if x = c.drop l then some d else g x, ?_, ?_⟩
        · intro a b hab
          dsimp only at hab
          split at hab
          · next h => cases hab; subst h; exact hde
          · exact hg a b hab
        · intro b
          rw [hgP b]
          constructor
          · rintro ⟨x, hx, ex⟩
            by_cases h₂ : x = c
            · subst h₂; rw [hd] at ex
              exact ⟨x.drop l, .inr rfl, by simpa using ex⟩
            · have h₁ : x ≠ c.drop l := fun e => heS (e ▸ hx)
              exact ⟨x, .inl ⟨hx, h₂⟩, by simpa [h₁] using ex⟩
          · rintro ⟨x, hx, ex⟩
            dsimp only at ex
            split at ex
            · exact ⟨c, hc, by rw [hd]; exact ex⟩
            · next h =>
              rcases hx with hx | hx
              · exact ⟨x, hx.1, ex⟩
              · exact absurd hx h
  -- Since `P ≠ S`, some disjunct genuinely shrinks
  have : ∃ c, c ∈ S ∧ f c ≠ some c := Classical.byContradiction fun hn => hne <| DNF.ext fun d => by
    have key : ∀ c, c ∈ S → f c = some c := fun c hc =>
      Classical.byContradiction fun h => hn ⟨c, hc, h⟩
    rw [hP d]
    exact ⟨fun ⟨c, hc, e⟩ => by have := (key c hc).symm.trans e; cases this; exact hc,
      fun hd => ⟨d, hd, key d hd⟩⟩
  obtain ⟨c, hc, hfc⟩ := this
  obtain ⟨L, hL⟩ := hS
  obtain ⟨l, _, hl⟩ := hL c hc
  exact main l.length f hf hP c hc ⟨l, Nat.le_refl _, fun x hx => (hl x).mp hx⟩ hfc

/-- **Agreement of the two readings**: for finite formulas, simultaneous deletion coincides
with iterated single-step deletion. -/
theorem deletesEq_iff_steps {P S : DNF A} (hS : S.Finite) :
    DeletesEq P S ↔ DeletesSteps P S := by
  constructor
  · intro h
    have main : ∀ S : Formula A, DeletesEq P S.1 → DeletesSteps P S.1 := by
      intro S
      induction S using (deletes_wf (A := A)).induction with
      | _ S ih =>
        intro h
        by_cases e : P = S.1
        · rw [e]; exact .refl _
        · obtain ⟨Q, hQ, hPQ⟩ := Deletes.exists_one S.2 ⟨h, e⟩
          exact .step hQ (ih ⟨Q, hQ.deletes.1.finite S.2⟩ hQ.deletes hPQ)
    exact main ⟨S, hS⟩ h
  · intro h
    clear hS
    induction h with
    | refl => exact DeletesEq.refl _
    | step h _ ih => exact ih.trans h.deletes.1

/-! ## Criterion for deletion-minimality -/

/-- Witness of irredundancy:
* every disjunct has an admissible valuation under which it alone holds (so it cannot be deleted wholesale);
* every literal has an admissible valuation under which dropping it strictly widens the formula (so it cannot be dropped). -/
structure Irredundant (Γ : Ctx A) (D : DNF A) : Prop where
  case : ∀ c, c ∈ D → ∃ v, Γ v ∧ c.holds v ∧ ∀ c', c' ∈ D → c'.holds v → c' = c
  lit : ∀ c, c ∈ D → ∀ l, l ∈ c → ∃ v, Γ v ∧ (c.drop l).holds v ∧ ¬ D.holds v

/-- If a formula is irredundant, any strict deletion—even simultaneous—breaks Γ-equivalence. -/
theorem Irredundant.eq_of_equiv {Γ : Ctx A} {D P : DNF A} (h : Irredundant Γ D)
    (hd : DeletesEq P D) (he : GEquiv Γ P D) : P = D := by
  have sub : ∀ d, d ∈ P → d ∈ D := fun d hdP => by
    obtain ⟨c, hc, hdc⟩ := hd.sub hdP
    have : d = c := Case.Subset.antisymm hdc fun l hl => Classical.byContradiction fun hn => by
      obtain ⟨v, hv, hcv, hDv⟩ := h.lit c hc l hl
      exact hDv ((he v hv).mp ⟨d, hdP, fun x hx => hcv x ⟨hdc x hx, fun e => hn (e ▸ hx)⟩⟩)
    exact this ▸ hc
  refine DNF.ext fun c => ⟨sub c, fun hc => ?_⟩
  obtain ⟨v, hv, hcv, hu⟩ := h.case c hc
  obtain ⟨d, hdP, hdv⟩ := (he v hv).mpr ⟨c, hc, hcv⟩
  exact hu d (sub d hdP) hdv ▸ hdP

/-- If deleting disjunct `c` breaks Γ-equivalence, some admissible valuation satisfies `c` alone. -/
theorem private_of_dropCase {Γ : Ctx A} {D : DNF A} {c : Case A} (hc : c ∈ D)
    (h : ¬ GEquiv Γ (D.dropCase c) D) :
    ∃ v, Γ v ∧ c.holds v ∧ ∀ c', c' ∈ D → c'.holds v → c' = c := by
  refine Classical.byContradiction fun hn => h fun v hv => ?_
  constructor
  · rintro ⟨d, hd, hdv⟩; exact ⟨d, hd.1, hdv⟩
  · rintro ⟨d, hd, hdv⟩
    by_cases e : d = c
    · subst e
      refine Classical.byContradiction fun hn' => hn ⟨v, hv, hdv, fun c' hc' hv' => ?_⟩
      exact Classical.byContradiction fun hne => hn' ⟨c', ⟨hc', hne⟩, hv'⟩
    · exact ⟨d, ⟨hd, e⟩, hdv⟩

/-- If dropping literal `l` from disjunct `c` breaks Γ-equivalence, some admissible valuation witnesses that dropping `l` widens the formula. -/
theorem wider_of_dropLit {Γ : Ctx A} {D : DNF A} {c : Case A} {l : Lit A} (hc : c ∈ D)
    (h : ¬ GEquiv Γ (D.dropLit c l) D) : ∃ v, Γ v ∧ (c.drop l).holds v ∧ ¬ D.holds v := by
  refine Classical.byContradiction fun hn => h fun v hv => ?_
  constructor
  · rintro ⟨d, hd | rfl, hdv⟩
    · exact ⟨d, hd.1, hdv⟩
    · exact Classical.byContradiction fun hD => hn ⟨v, hv, hdv, hD⟩
  · rintro ⟨d, hd, hdv⟩
    by_cases e : d = c
    · subst e; exact ⟨d.drop l, .inr rfl, Case.holds_of_subset (d.drop_subset l) hdv⟩
    · exact ⟨d, .inl ⟨hd, e⟩, hdv⟩

/-- Conversely, if no single-step deletion preserves Γ-equivalence, the formula is irredundant. -/
theorem irredundant_of_one {Γ : Ctx A} {D : DNF A}
    (h : ∀ P, DeletesOne P D → ¬ GEquiv Γ P D) : Irredundant Γ D where
  case _ hc := private_of_dropCase hc (h _ (.case hc))
  lit _ hc _ hl := wider_of_dropLit hc (h _ (.lit hc hl))

/-- **Single-step testing suffices**: if every single-step deletion breaks Γ-equivalence, so does every simultaneous deletion. -/
theorem one_at_a_time_suffices {Γ : Ctx A} {D : DNF A} :
    (∀ P, DeletesOne P D → ¬ GEquiv Γ P D) ↔ (∀ P, Deletes P D → ¬ GEquiv Γ P D) :=
  ⟨fun h _ hP he => hP.2 ((irredundant_of_one h).eq_of_equiv hP.1 he),
   fun h _ hP => h _ hP.deletes⟩

/-- A formula is deletion-minimal for itself iff it is irredundant. -/
theorem minimal_self_iff {Γ : Ctx A} (D : Formula A) :
    PruningFrame.DeletionMinimal (𝔽 := dnfFrame Γ) D D ↔ Irredundant Γ D.1 := by
  constructor
  · intro h
    refine irredundant_of_one fun P hP he => ?_
    exact h.least ⟨P, hP.deletes.1.finite D.2⟩ hP.deletes he
  · intro h
    exact ⟨.inl rfl, GEquiv.refl Γ D.1, fun N hN he => hN.2 (h.eq_of_equiv hN.1 he)⟩

end Grue
