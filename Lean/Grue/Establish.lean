import Grue.Deletion
/-!
# Part 3: Establishment (`⁺`), Positive-Instance Situation (`Σ⁺`), and the Third Pruning Phase (§3.3.3)

Formalises the context `Γ = 𝒜 ∪ Σ⁺ ∪ {∀X(X → X⁺)}`.

1. Unmarked `X` is read as "`X` is adopted as positive-instance content" (following the paper's
   convention), written `Adopt`. The principle `∀X(X → X⁺)` becomes the one-way condition `bridge`:
   whatever is adopted is established.
2. For `⁺`, the only law assumed is the one stated explicitly in the paper: no inconsistent
   positive-instance situation exists (3.1 below). This alone suffices to prune cell pair 2 in §4
   (`pair₂_not_adopted` in Part 4).
3. The third pruning phase requires no special rule: plugging `Γ₃` into the general framework
   (I)–(III) yields exactly the deletion of cell pairs inconsistent with Γ (`thirdPhase_is_pruning`).
-/

namespace Grue
variable {A : Type}

/-! ## 3.1 Laws for `⁺` -/

/-- "Established as possessed by the positive instances" (`X⁺`). The only law assumed is the
one explicitly stated in the paper: no inconsistent positive-instance situation exists, i.e. any
collection of established propositions is consistent under `𝒜`. -/
structure Plus (𝒜 : Ctx A) where
  Est : (Val A → Prop) → Prop
  consistent : ∀ L : List (Val A → Prop), (∀ X, X ∈ L → Est X) → ∃ v, 𝒜 v ∧ ∀ X, X ∈ L → X v

/-- The paper's example `X⁺ ∧ (¬X)⁺` is a special case of this law. -/
theorem Plus.not_both {𝒜 : Ctx A} (P : Plus 𝒜) (X : Val A → Prop) :
    ¬ (P.Est X ∧ P.Est fun v => ¬ X v) := fun ⟨h₁, h₂⟩ =>
  let ⟨_, _, h⟩ := P.consistent [X, fun v => ¬ X v] (by simp [h₁, h₂])
  h _ (.tail _ (.head _)) (h _ (.head _))

/-- The projector's report: `Adopt c` means "`c` is adopted as positive-instance content",
and `bridge` is the one-way principle `∀X(X → X⁺)` of §3.3.3. -/
structure Report (𝒜 : Ctx A) extends Plus 𝒜 where
  Adopt : Case A → Prop
  bridge : ∀ c, Adopt c → Est fun v => c.holds v

/-- Contrapositive of §3.3.3, `∀X(¬(X⁺) → ¬(X))`: a property not established as possessed
is not adopted. Here `¬(X)` means "`X` is not adopted", not "`¬X` is adopted". -/
theorem Report.contrapositive {𝒜 : Ctx A} (R : Report 𝒜) (c : Case A)
    (h : ¬ R.Est fun v => c.holds v) : ¬ R.Adopt c := fun ha => h (R.bridge c ha)

/-- **Any cell pair inconsistent with an established `X` cannot be adopted**: if adopted,
its content would also be established, contradicting `X`. This substantiates "Since `Σ⁺={Tx⁺}` (Goodman [1954] 1983, 73–74),
cell pair 2 is inconsistent with Γ" in §4. -/
theorem Report.not_adopt_of_est {𝒜 : Ctx A} (R : Report 𝒜) {X : Val A → Prop} {c : Case A}
    (hX : R.Est X) (hc : ∀ v, 𝒜 v → c.holds v → ¬ X v) : ¬ R.Adopt c := fun ha =>
  let ⟨v, h𝒜, h⟩ := R.consistent [X, fun v => c.holds v] (by simp [hX, R.bridge c ha])
  hc v h𝒜 (h _ (.tail _ (.head _))) (h _ (.head _))

/-- **Pruning on the ground of non-establishment** (the "spaceship part" example in §3.3.3).
Only here is the additional step `part` ("if `P ∧ X` is established, then `X` is established")
required, since concluding that "spaceship part" is established from "apple ∧ spaceship part"
is what collides with the non-establishment of "spaceship part". -/
theorem Report.not_adopt_of_not_est {𝒜 : Ctx A} (R : Report 𝒜)
    (part : ∀ P X : Val A → Prop, R.Est (fun v => P v ∧ X v) → R.Est X)
    {P X : Val A → Prop} {c : Case A} (hc : (fun v => c.holds v) = fun v => P v ∧ X v)
    (hX : ¬ R.Est X) : ¬ R.Adopt c := fun ha => hX (part P X (hc ▸ R.bridge c ha))

/-! ## 3.2 Representing a positive-instance situation as a set of open possibilities -/

/-- The set of possibilities left open by what has been established about the positive
instances: non-empty and respecting `𝒜`. For instance, seeing something in the dark and
establishing only "dog or cat" leaves both the dog possibility and the cat possibility open. -/
structure Situation (𝒜 : Ctx A) where
  isOpen : Val A → Prop
  nonempty : ∃ v, isOpen v
  analytic : ∀ v, isOpen v → 𝒜 v

/-- `X⁺`: `X` holds in every remaining possibility. In the example above, "animal" and
"dog or cat" are established, whereas "dog" is not (the cat possibility remains open), and
"not dog" is not established either. -/
def Situation.Est {𝒜 : Ctx A} (s : Situation 𝒜) (X : Val A → Prop) : Prop :=
  ∀ v, s.isOpen v → X v

/-- This representation satisfies the law of 3.1 and is closed under entailment.
The computable decision procedure matches this representation (3.4); how it compares with
relying solely on the law of 3.1 is examined in 3.5. -/
def Situation.toPlus {𝒜 : Ctx A} (s : Situation 𝒜) : Plus 𝒜 where
  Est := s.Est
  consistent _ h := let ⟨v, hv⟩ := s.nonempty; ⟨v, s.analytic v hv, fun X hX => h X hX v hv⟩

/-- A row of `Σ⁺`: either `X⁺` or `¬(X⁺)`. -/
inductive Row (A : Type) where
  | est (X : Val A → Prop)
  | notEst (X : Val A → Prop)

/-- A positive-instance situation satisfies every row of `Σ⁺`. -/
def Situation.Satisfies {𝒜 : Ctx A} (s : Situation 𝒜) (Sig : List (Row A)) : Prop :=
  ∀ r, r ∈ Sig → match r with
    | .est X => s.Est X
    | .notEst X => ¬ s.Est X

/-- §3.3.3: Neither `X` nor `¬X` need be established; `¬(X⁺)` and `¬((¬X)⁺)` can both hold. -/
theorem both_unestablished_possible :
    ∃ (s : Situation (fun _ : Val Unit => True)) (X : Val Unit → Prop),
      ¬ s.Est X ∧ ¬ s.Est fun v => ¬ X v :=
  ⟨⟨fun _ => True, ⟨fun _ => true, trivial⟩, fun _ _ => trivial⟩, fun v => v () = true,
    fun h => by simpa using h (fun _ => false) trivial,
    fun h => h (fun _ => true) trivial rfl⟩

/-! ## 3.3 Models of `Γ₃` and the third pruning phase -/

/-- Model of `Γ₃ = 𝒜 ∪ Σ⁺ ∪ {∀X(X → X⁺)}`: a positive-instance situation satisfying `Σ⁺`
together with an adoption relation respecting it. Adoption (`Adopt`) is decided per cell pair and
constrained only by `bridge` ("if adopted, then established"). For example, adopting "person"
does not entail adopting the equivalent "male ∨ female" (§3.4). Tautological additions (such as
`A ∧ ⊤`) require no assumption here, because they are already normalised by the definition of
hollow schemas and pruning in the first and second phases (Part 8, 8.3). -/
structure Model₃ (𝒜 : Ctx A) (Sig : List (Row A)) where
  sit : Situation 𝒜
  rows : sit.Satisfies Sig
  Adopt : Case A → Prop
  bridge : ∀ c, Adopt c → sit.Est fun v => c.holds v

/-- A cell pair inconsistent with Γ: cannot be adopted in any model of `Γ₃`. -/
def Clash (𝒜 : Ctx A) (Sig : List (Row A)) (c : Case A) : Prop :=
  ∀ m : Model₃ 𝒜 Sig, ¬ m.Adopt c

/-- Reading of the formula under analysis in the third pruning phase: a disjunction of cell
pairs is read as "at least one cell pair is **adopted**" (§3.3.3: in every pruning phase, the
formula under analysis bears the ascription of observedness). -/
def Equiv₃ (𝒜 : Ctx A) (Sig : List (Row A)) (P S : DNF A) : Prop :=
  ∀ m : Model₃ 𝒜 Sig, (∃ c, c ∈ P ∧ m.Adopt c) ↔ (∃ c, c ∈ S ∧ m.Adopt c)

/-- Direct instantiation of the general framework (§3.1) to the third pruning phase (using `Γ₃`-equivalence). -/
def frame₃ (𝒜 : Ctx A) (Sig : List (Row A)) : PruningFrame where
  F := Formula A
  del P S := Deletes P.1 S.1
  del_trans h₁ h₂ := (dnfFrame 𝒜).del_trans h₁ h₂
  del_wf := deletes_wf
  eqv P S := Equiv₃ 𝒜 Sig P.1 S.1
  eqv_refl _ _ := Iff.rfl
  eqv_symm h m := (h m).symm
  eqv_trans h₁ h₂ m := (h₁ m).trans (h₂ m)

/-- The work of the third pruning phase: deleting cell pairs inconsistent with Γ and nothing else (§3.3.3). -/
def thirdPhase (𝒜 : Ctx A) (Sig : List (Row A)) (D : DNF A) : DNF A :=
  fun c => c ∈ D ∧ ¬ Clash 𝒜 Sig c

/-- A model adopting `c` alone; valid because `Adopt` is constrained only by `bridge`. -/
def Model₃.only {𝒜 : Ctx A} {Sig : List (Row A)} (m : Model₃ 𝒜 Sig) (c : Case A)
    (h : m.sit.Est fun v => c.holds v) : Model₃ 𝒜 Sig where
  sit := m.sit
  rows := m.rows
  Adopt d := d = c
  bridge d e := by subst e; exact h

theorem exists_only_of_not_clash {𝒜 : Ctx A} {Sig : List (Row A)} {c : Case A}
    (h : ¬ Clash 𝒜 Sig c) : ∃ m : Model₃ 𝒜 Sig, ∀ d, m.Adopt d ↔ d = c := by
  simp only [Clash, Classical.not_forall, Classical.not_not] at h
  obtain ⟨m, hm⟩ := h
  exact ⟨m.only c (m.bridge c hm), fun _ => Iff.rfl⟩

theorem DeletesEq.of_subset {P S : DNF A} (h : ∀ c, c ∈ P → c ∈ S) : DeletesEq P S := by
  classical
  refine ⟨fun c => if c ∈ P then some c else none, ?_, ?_⟩
  · intro c d e
    dsimp only at e
    split at e
    · cases e; exact fun _ h => h
    · cases e
  · intro d
    constructor
    · exact fun hd => ⟨d, h d hd, by simp [hd]⟩
    · rintro ⟨c, _, e⟩
      dsimp only at e
      split at e
      · next hc => cases e; exact hc
      · cases e

theorem thirdPhase_deletesEq (𝒜 : Ctx A) (Sig : List (Row A)) (D : DNF A) :
    DeletesEq (thirdPhase 𝒜 Sig D) D := DeletesEq.of_subset fun _ h => h.1

theorem thirdPhase_equiv (𝒜 : Ctx A) (Sig : List (Row A)) (D : DNF A) :
    Equiv₃ 𝒜 Sig (thirdPhase 𝒜 Sig D) D := fun m =>
  ⟨fun ⟨c, hc, ha⟩ => ⟨c, hc.1, ha⟩, fun ⟨c, hc, ha⟩ => ⟨c, ⟨hc, fun hcl => hcl m ha⟩, ha⟩⟩

/-- Any formula `Γ₃`-equivalent to `D` contains all surviving cell pairs and, beyond them, at most cell pairs inconsistent with Γ. -/
theorem equiv₃_shape {𝒜 : Ctx A} {Sig : List (Row A)} {P D : DNF A} (h : Equiv₃ 𝒜 Sig P D) :
    (∀ c, c ∈ thirdPhase 𝒜 Sig D → c ∈ P) ∧
    (∀ c, c ∈ P → c ∉ thirdPhase 𝒜 Sig D → Clash 𝒜 Sig c) := by
  constructor
  · rintro c ⟨hc, hcl⟩
    obtain ⟨m, hm⟩ := exists_only_of_not_clash hcl
    obtain ⟨d, hd, ha⟩ := (h m).mpr ⟨c, hc, (hm c).mpr rfl⟩
    exact (hm d).mp ha ▸ hd
  · intro c hc hn
    refine Classical.byContradiction fun hcl => ?_
    obtain ⟨m, hm⟩ := exists_only_of_not_clash hcl
    obtain ⟨d, hd, ha⟩ := (h m).mp ⟨c, hc, (hm c).mpr rfl⟩
    exact hn ⟨(hm d).mp ha ▸ hd, hcl⟩

/-- **The third pruning phase is not a special rule**: instantiating the general definition
(I)–(III) of hollow schemas with `Γ₃` yields as the unique deletion-minimal formula the result
of deleting all cell pairs inconsistent with Γ. It also follows that literals *inside* surviving cell
pairs are never deleted (so `Tx` in grue is preserved). -/
theorem thirdPhase_is_pruning (𝒜 : Ctx A) (Sig : List (Row A)) (D M : Formula A) :
    PruningFrame.DeletionMinimal (𝔽 := frame₃ 𝒜 Sig) D M ↔ M.1 = thirdPhase 𝒜 Sig D.1 := by
  have hfin : (thirdPhase 𝒜 Sig D.1).Finite := (thirdPhase_deletesEq 𝒜 Sig D.1).finite D.2
  constructor
  · intro hM
    obtain ⟨h₁, h₂⟩ := equiv₃_shape hM.eqv
    refine Classical.byContradiction fun hne => ?_
    have hlt : Deletes (thirdPhase 𝒜 Sig D.1) M.1 :=
      ⟨DeletesEq.of_subset h₁, fun e => hne e.symm⟩
    exact hM.least ⟨_, hfin⟩ hlt (thirdPhase_equiv 𝒜 Sig D.1)
  · intro e
    have hM : M = ⟨thirdPhase 𝒜 Sig D.1, hfin⟩ := Subtype.ext e
    subst hM
    refine ⟨?_, thirdPhase_equiv 𝒜 Sig D.1, fun N hN he => hN.2 ?_⟩
    · by_cases h : thirdPhase 𝒜 Sig D.1 = D.1
      · exact .inl (Subtype.ext h)
      · exact .inr ⟨thirdPhase_deletesEq 𝒜 Sig D.1, h⟩
    · obtain ⟨h₁, h₂⟩ := equiv₃_shape he
      refine DNF.ext fun c => ⟨fun hc => ?_, h₁ c⟩
      refine Classical.byContradiction fun hn => ?_
      obtain ⟨d, hd, hcd⟩ := hN.1.sub hc
      obtain ⟨m, hm⟩ := exists_only_of_not_clash hd.2
      have hEst : m.sit.Est fun v => c.holds v := fun v hv =>
        Case.holds_of_subset hcd (m.bridge d ((hm d).mpr rfl) v hv)
      exact h₂ c hc hn (m.only c hEst) rfl

/-- Consequently, pruning under (I)–(III) alone in any order halts at the third-phase output. -/
theorem thirdPhase_by_hollow_schemas (𝒜 : Ctx A) (Sig : List (Row A)) {D H : Formula A}
    (h : PruningFrame.Prunes (𝔽 := frame₃ 𝒜 Sig) D H)
    (hH : PruningFrame.Halted (𝔽 := frame₃ 𝒜 Sig) H) : H.1 = thirdPhase 𝒜 Sig D.1 := by
  have shape := fun M => (thirdPhase_is_pruning 𝒜 Sig D M).mp
  have hc : ¬ PruningFrame.CoDescribed (𝔽 := frame₃ 𝒜 Sig) D := fun ⟨M₁, M₂, h₁, h₂, hne⟩ =>
    hne (Subtype.ext ((shape M₁ h₁).trans (shape M₂ h₂).symm))
  obtain ⟨M, hM⟩ := PruningFrame.exists_minimal (𝔽 := frame₃ 𝒜 Sig) D
  exact PruningFrame.halted_eq_minimal hc h hH hM ▸ shape M hM

/-! ## 3.4 Decision criterion for inconsistency with Γ -/

/-- Possibilities still open when cell pair `c` is adopted. -/
def Remaining (𝒜 : Ctx A) (Sig : List (Row A)) (c : Case A) (v : Val A) : Prop :=
  𝒜 v ∧ c.holds v ∧ ∀ X, Row.est X ∈ Sig → X v

/-- Agreement of the computational decision criterion with the semantic definition of
inconsistency with Γ: `c` is inconsistent with Γ iff either
* no possibility satisfies `𝒜`, `c`, and all established rows of `Σ⁺`, or
* for some `X` whose non-establishment `¬(X⁺)` is in `Σ⁺`, every remaining possibility satisfies `X`. -/
theorem clash_iff (𝒜 : Ctx A) (Sig : List (Row A)) (c : Case A) :
    Clash 𝒜 Sig c ↔ (¬ ∃ v, Remaining 𝒜 Sig c v) ∨
      (∃ X, Row.notEst X ∈ Sig ∧ ∀ v, Remaining 𝒜 Sig c v → X v) := by
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    rw [not_or, Classical.not_not] at hn
    obtain ⟨hne, hN⟩ := hn
    let s : Situation 𝒜 := ⟨Remaining 𝒜 Sig c, hne, fun _ hv => hv.1⟩
    refine h ⟨s, ?_, fun d => d = c, fun d e v hv => by subst e; exact hv.2.1⟩ rfl
    intro r hr
    cases r with
    | est X => exact fun v hv => hv.2.2 X hr
    | notEst X => exact fun hX => hN ⟨X, hr, hX⟩
  · rintro h m ha
    have hsub : ∀ v, m.sit.isOpen v → Remaining 𝒜 Sig c v := fun v hv =>
      ⟨m.sit.analytic v hv, m.bridge c ha v hv, fun X hX => m.rows _ hX v hv⟩
    rcases h with h | ⟨X, hX, hall⟩
    · obtain ⟨v, hv⟩ := m.sit.nonempty
      exact h ⟨v, hsub v hv⟩
    · exact m.rows _ hX fun v hv => hall v (hsub v hv)

/-! ## 3.5 How far the verdict depends on the representation of `⁺` -/

/-- A report `R` satisfies every row of `Σ⁺`. -/
def Report.Satisfies {𝒜 : Ctx A} (R : Report 𝒜) (Sig : List (Row A)) : Prop :=
  ∀ r, r ∈ Sig → match r with
    | .est X => R.Est X
    | .notEst X => ¬ R.Est X

/-- **When `Σ⁺` contains only established rows (`X⁺`), the verdict does not depend on how
`⁺` is represented**: the law of 3.1 alone prunes the same cell pairs. Grue in §4
(`Σ⁺ = {Tx⁺}`) falls under this case. -/
theorem clash_from_consistency {𝒜 : Ctx A} {Sig : List (Row A)} (only : ∀ r, r ∈ Sig → ∃ X, r = .est X)
    (c : Case A) : (∀ R : Report 𝒜, R.Satisfies Sig → ¬ R.Adopt c) ↔ Clash 𝒜 Sig c := by
  rw [clash_iff]
  constructor
  · intro h
    refine .inl fun ⟨v, h𝒜, hc, hr⟩ => ?_
    refine h ⟨⟨fun X => X v, fun L hL => ⟨v, h𝒜, hL⟩⟩, fun d => d = c, by rintro _ rfl; exact hc⟩ ?_ rfl
    intro r hr'
    obtain ⟨X, rfl⟩ := only r hr'
    exact hr X hr'
  · rintro (h | ⟨X, hX, _⟩) R hR ha
    · let L : List (Val A → Prop) := (fun v => c.holds v) ::
        Sig.filterMap fun r => match r with | .est X => some X | .notEst _ => none
      obtain ⟨v, h𝒜, hv⟩ := R.consistent L (by
        intro X hX
        rcases List.mem_cons.mp hX with rfl | hX
        · exact R.bridge c ha
        · obtain ⟨r, hr, e⟩ := List.mem_filterMap.mp hX
          cases r with
          | est Y => cases e; exact hR _ hr
          | notEst Y => cases e)
      exact h ⟨v, h𝒜, hv _ (.head _),
        fun X hX => hv X (.tail _ (List.mem_filterMap.mpr ⟨_, hX, rfl⟩))⟩
    · obtain ⟨Y, e⟩ := only _ hX; cases e

/-- Conversely, when `Σ⁺` contains only non-established rows (`¬(X⁺)`), the law of 3.1
alone cannot prune any cell pair distinct from `X` itself; hence `part` in
`Report.not_adopt_of_not_est` is indispensable. -/
theorem unconfirmed_needs_part {𝒜 : Ctx A} {Sig : List (Row A)} (only : ∀ r, r ∈ Sig → ∃ X, r = .notEst X)
    {c : Case A} (can : ∃ v, 𝒜 v ∧ c.holds v) (diff : ∀ X, Row.notEst X ∈ Sig → X ≠ fun v => c.holds v) :
    ∃ R : Report 𝒜, R.Satisfies Sig ∧ R.Adopt c := by
  obtain ⟨w, h𝒜, hw⟩ := can
  refine ⟨⟨⟨fun X => X = fun v => c.holds v, fun L h => ⟨w, h𝒜, fun X hX => by rw [h X hX]; exact hw⟩⟩,
    fun d => d = c, by rintro _ rfl; rfl⟩, ?_, rfl⟩
  intro r hr
  obtain ⟨X, rfl⟩ := only r hr
  exact diff X hr

end Grue
