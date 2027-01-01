import Grue.Decide
import Grue.Return
/-!
# Part 6: Verification of Worked Examples from the Paper (§3, §6, §7)

Most theorems below are proved by `by decide` (direct evaluation from the definitions), without
relying on hand calculation or external tools.

Reading the output: `analyze 𝒜 Σ⁺ antecedent consequent = list of pruned-tree branches`. Each
branch is `(antecedent cell names, list of consequent cell names)`, where multiple names are
joined by `△` ("that is"). The empty list `[]` means "unprojected".
-/

namespace Grue.Examples
open Lit

/-- Material implication `a → b` (shorthand for writing analytic entailment relations). -/
def imp (a b : Bool) : Bool := !a || b
/-- Mutual exclusivity of `a` and `b`. -/
def excl (a b : Bool) : Bool := !(a && b)
local infixr:60 " ⟹ " => imp

/-! ## 6.1 Hollow schemas and pruning (§3.1, §3.3.1, §3.3.2) -/

section Zoo
inductive Zoo | obs | dog | corgi | friendly | F
  deriving DecidableEq, Repr
instance : Atoms Zoo := ⟨[.obs, .dog, .corgi, .friendly, .F], by intro a; cases a <;> simp⟩
open Zoo

/-- §3.1.2: Given `𝒜 = {corgi → dog}`, `corgi ∧ dog` is pruned to `corgi`. -/
theorem corgi_dog : IsCore (CtxB.toCtx fun v => v corgi ⟹ v dog)
    (toFormula [[pos corgi, pos dog]]) (toFormula [[pos corgi]]) :=
  isCore_of_coreB (by decide)

/-- §3.3.1: `(F ∧ corgi) ∨ (¬F ∧ corgi)` is pruned to `corgi` in the first pruning phase. -/
theorem case_split : analyze (fun _ => true) [] [[pos obs]]
    [[pos F, pos corgi], [neg F, pos corgi]] = [([[pos obs]], [[[pos corgi]]])] := by
  decide

/-- §3.3.2: Given `𝒜 = {corgi → dog}`, `corgi → (dog ∧ friendly)` is pruned to `corgi → friendly`. -/
theorem corgi_friendly : analyze (fun v => v corgi ⟹ v dog) [] [[pos corgi]]
    [[pos dog, pos friendly]] = [([[pos corgi]], [[[pos friendly]]])] := by decide

/-- This occurs in the **second** pruning phase (nothing is deleted in the first phase, which inspects only the consequent). -/
theorem corgi_friendly_not_in_first_phase : IsCore (CtxB.toCtx fun v => v corgi ⟹ v dog)
    (toFormula [[pos dog, pos friendly]]) (toFormula [[pos dog, pos friendly]]) :=
  isCore_of_coreB (by decide)
end Zoo

section AB
inductive AB | A | B
  deriving DecidableEq, Repr
instance : Atoms AB := ⟨[.A, .B], by intro a; cases a <;> simp⟩
open AB

/-- §3.1.1: `(¬F ∧ A) ∨ (F ∧ A)` and `A ∨ (¬F ∧ F)` are hollow schemas of `A` (writing `B` for `F`), checked directly against conditions (I)–(III). -/
theorem hollow_schema_examples :
    PruningFrame.HollowSchema (𝔽 := dnfFrame (CtxB.toCtx fun _ => true))
      (toFormula [[neg B, pos A], [pos B, pos A]]) (toFormula [[pos A]]) ∧
    PruningFrame.HollowSchema (𝔽 := dnfFrame (CtxB.toCtx fun _ => true))
      (toFormula [[pos A], [neg B, pos B]]) (toFormula [[pos A]]) :=
  ⟨hollowB_iff.mp (by decide), hollowB_iff.mp (by decide)⟩

/-- §3.1.2: `(A ∧ B) ∨ (A ∧ ¬B) ∨ (¬A ∧ B)` is pruned to `A ∨ B` (illustrating that `ℙ` need not appear verbatim inside the formula under analysis). -/
theorem to_A_or_B : IsCore (CtxB.toCtx fun _ => true)
    (toFormula [[pos A, pos B], [pos A, neg B], [neg A, pos B]]) (toFormula [[pos A], [pos B]]) :=
  isCore_of_coreB (by decide)
end AB

/-! ## 6.2 Co-description, conjunctive overlay, and condition (III) (§3.1.1, §3.3.4, §3.4) -/

section Person
inductive Person | obs | person | male | female
  deriving DecidableEq, Repr
instance : Atoms Person := ⟨[.obs, .person, .male, .female], by intro a; cases a <;> simp⟩
open Person

/-- `𝒜 = {person ↔ (male ∨ female)}` -/
def 𝒜p : CtxB Person := fun v => v person == (v male || v female)

/-- §3.1.1: `person ∨ male ∨ female` exhibits co-description with exactly two co-description terms: `person` and `male ∨ female`. -/
theorem person_terms (N : Formula Person) :
    Term 𝒜p.toCtx (toFormula [[pos person], [pos male], [pos female]]) N ↔
      N = toFormula [[pos person]] ∨ N = toFormula [[pos male], [pos female]] := by
  have h : termsB 𝒜p [[pos person], [pos male], [pos female]] =
      [[[pos male], [pos female]], [[pos person]]] := by decide
  rw [termsB_correct, h]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨P, rfl | rfl, rfl⟩
    · exact .inr rfl
    · exact .inl rfl
  · rintro (rfl | rfl)
    · exact ⟨_, .inr rfl, rfl⟩
    · exact ⟨_, .inl rfl, rfl⟩

/-- §3.3.4: Via conjunctive overlay, `person ∨ male ∨ female` reduces to `male ∨ female`. -/
theorem person_overlay : analyze 𝒜p [] [[pos obs]] [[pos person], [pos male], [pos female]] =
    [([[pos obs]], [[[pos male]], [[pos female]]])] := by decide

/-- §3.4: `person` and `male ∨ female` have distinct core formulas and are therefore distinguished, despite being equivalent under `𝒜`. -/
theorem person_vs_male_or_female :
    GEquiv 𝒜p.toCtx (toDNF [[pos person]]) (toDNF [[pos male], [pos female]]) ∧
    IsCore 𝒜p.toCtx (toFormula [[pos person]]) (toFormula [[pos person]]) ∧
    IsCore 𝒜p.toCtx (toFormula [[pos male], [pos female]]) (toFormula [[pos male], [pos female]]) ∧
    toFormula [[pos person]] ≠ toFormula [[pos male], [pos female]] :=
  ⟨equivB_iff.mp (by decide), isCore_of_coreB (by decide), isCore_of_coreB (by decide),
    fun e => absurd (sameDNF_iff.mpr (congrArg Subtype.val e)) (by decide)⟩

/-- Pruning with condition (III) dropped. -/
inductive PrunesWithoutIII {𝔽 : PruningFrame} : 𝔽.F → 𝔽.F → Prop
  | refl (S) : PrunesWithoutIII S S
  | step {S P H} : 𝔽.eqv P S → 𝔽.del P S → PrunesWithoutIII P H → PrunesWithoutIII S H

/-- **Condition (III) is indispensable**: pruning with only (I) and (II) allows
`person ∨ male ∨ female` to reach either `person` or `male ∨ female` depending on pruning order,
breaking uniqueness (§3.4). -/
theorem condition_III_needed :
    ∃ D H₁ H₂ : Formula Person,
      PrunesWithoutIII (𝔽 := dnfFrame 𝒜p.toCtx) D H₁ ∧
      (∀ P : Formula Person, Deletes P.1 H₁.1 → ¬ GEquiv 𝒜p.toCtx P.1 H₁.1) ∧
      PrunesWithoutIII (𝔽 := dnfFrame 𝒜p.toCtx) D H₂ ∧
      (∀ P : Formula Person, Deletes P.1 H₂.1 → ¬ GEquiv 𝒜p.toCtx P.1 H₂.1) ∧
      H₁ ≠ H₂ := by
  let D : Formula Person := toFormula [[pos person], [pos male], [pos female]]
  let H₁ : Formula Person := toFormula [[pos person]]
  let H₂ : Formula Person := toFormula [[pos male], [pos female]]
  have e₁ : (dnfFrame 𝒜p.toCtx).eqv H₁ D := equivB_iff.mp (by decide)
  have d₁ : (dnfFrame 𝒜p.toCtx).del H₁ D := deletesB_iff.mp (by decide)
  have e₂ : (dnfFrame 𝒜p.toCtx).eqv H₂ D := equivB_iff.mp (by decide)
  have d₂ : (dnfFrame 𝒜p.toCtx).del H₂ D := deletesB_iff.mp (by decide)
  obtain ⟨_, core₁, core₂, hne⟩ := person_vs_male_or_female
  exact ⟨D, H₁, H₂, .step e₁ d₁ (.refl _), ((core₁ _).mpr rfl).least,
    .step e₂ d₂ (.refl _), ((core₂ _).mpr rfl).least, hne⟩

/-- §3.4: Under co-description, the halted formula can vary with pruning order: even obeying
(III), `(person ∧ male) ∨ (person ∧ female)` can halt at either `male ∨ (person ∧ female)` or
`(person ∧ male) ∨ female`, so conjunctive overlay is needed for uniqueness. Once the overlay is
formed, the result is the same whichever formula pruning halted at (`overlay_path_independent`). -/
theorem halted_may_differ :
    ∃ D H₁ H₂ : Formula Person,
      PruningFrame.Prunes (𝔽 := dnfFrame 𝒜p.toCtx) D H₁ ∧
      PruningFrame.Halted (𝔽 := dnfFrame 𝒜p.toCtx) H₁ ∧
      PruningFrame.Prunes (𝔽 := dnfFrame 𝒜p.toCtx) D H₂ ∧
      PruningFrame.Halted (𝔽 := dnfFrame 𝒜p.toCtx) H₂ ∧ H₁ ≠ H₂ :=
  ⟨toFormula [[pos person, pos male], [pos person, pos female]],
    toFormula [[pos male], [pos person, pos female]], toFormula [[pos person, pos male], [pos female]],
    .step (hollowB_iff.mp (by decide)) (.refl _), haltedB_iff.mp (by decide),
    .step (hollowB_iff.mp (by decide)) (.refl _), haltedB_iff.mp (by decide),
    fun e => absurd (sameDNF_iff.mpr (congrArg Subtype.val e)) (by decide)⟩


/-- §6.2: `P → (male ∨ female)`. Even if all positive instances happen to be male, when that fact does not belong to the setup, `Σ⁺` is empty and nothing is pruned. -/
theorem male_or_female_unpruned :
    analyze (fun v => excl (v male) (v female)) [] [[pos obs]] [[pos male], [pos female]] =
      [([[pos obs]], [[[pos male]], [[pos female]]])] := by decide

/-- §6.2: If the setup specifies an all-male facility (where no females are present), `(¬female)⁺` enters `Σ⁺` and prunes the disjunct `female`. -/
theorem male_only_facility :
    analyze (fun v => excl (v male) (v female)) [.est fun v => !v female] [[pos obs]]
      [[pos male], [pos female]] = [([[pos obs]], [[[pos male]]])] := by decide
end Person

section Bachelor
inductive Bach | obs | bachelor | male | unmarried
  deriving DecidableEq, Repr
instance : Atoms Bach := ⟨[.obs, .bachelor, .male, .unmarried], by intro a; cases a <;> simp⟩
open Bach

/-- §3.3.4: Under `𝒜 = {bachelor ↔ (male ∧ unmarried)}`, `bachelor ∨ (male ∧ unmarried)` becomes `bachelor △ (male ∧ unmarried)` — one consequent cell with two names. -/
theorem bachelor_unmarried_man :
    analyze (fun v => v bachelor == (v male && v unmarried)) [] [[pos obs]]
      [[pos bachelor], [pos male, pos unmarried]] =
      [([[pos obs]], [[[pos male, pos unmarried], [pos bachelor]]])] := by decide
end Bachelor

section Mixed
inductive Mix | obs | a | b | c | d | e
  deriving DecidableEq, Repr
instance : Atoms Mix := ⟨[.obs, .a, .b, .c, .d, .e], by intro x; cases x <;> simp⟩
open Mix

/-- `a ∧ b` and `c ∧ d` are equivalent; `a ∧ c` implies `b ∨ e`. -/
def 𝒜m : CtxB Mix := fun v => ((v a && v b) == (v c && v d)) && ((v a && v c) ⟹ (v b || v e))

/-- Additional example (not in the paper): the core formula of `(a ∧ b) ∨ (c ∧ d) ∨ e` is
`((a ∧ b) △ (c ∧ d)) ∨ e`. Although `(a ∧ c) ∨ e`—formed by taking pieces from two names—is
equivalent to it, this split neither chooses one name nor widens a unit, and yields an unreported
description; treating overlay conjunctions as symbols rules it out (in general, `splitting_gives_up`). -/
theorem mixed_split :
    analyze 𝒜m [] [[pos obs]] [[pos a, pos b], [pos c, pos d], [pos e]] =
      [([[pos obs]], [[[pos c, pos d], [pos a, pos b]], [[pos e]]])] ∧
    GEquiv 𝒜m.toCtx (toDNF [[pos a, pos c], [pos e]]) (toDNF [[pos a, pos b], [pos c, pos d], [pos e]]) :=
  ⟨by decide, equivB_iff.mp (by decide)⟩
end Mixed

/-! ### Units (§3.3.4 end; additional example not in the paper)

An overlay conjunction strictly narrower than one of the original cases is a unit, and remains
indivisible in subsequent whole-formula pruning. -/

section Units
inductive Un | w | y | a | b | c | d
  deriving DecidableEq, Repr
instance : Atoms Un := ⟨[.a, .b, .c, .d, .y, .w], by intro x; cases x <;> simp⟩
open Un

/-- Analytic premise making `a ∧ y` and `b ∧ c` equivalent wherever `¬(c ∧ d)`. -/
def 𝒜u : CtxB Un := fun v => (!(v c && v d)) ⟹ ((v a && v y) == (v b && v c))

/-- Example where a unit appears: `(c ∧ d) ∨ (a ∧ y) ∨ (b ∧ c)` exhibits co-description;
conjunctive overlay yields `(c ∧ d) ∨ (a ∧ b ∧ y)` (`c` being entailed by `a ∧ y` and deleted).
Because `a ∧ b ∧ y` is strictly narrower than `a ∧ y`, it is a unit. -/
theorem unit_appears : analyze 𝒜u [] [[pos w]] [[pos c, pos d], [pos a, pos y], [pos b, pos c]] =
    [([[pos w]], [[[pos c, pos d]], [[pos b, pos a, pos y]]])] := by decide

/-- **Example where a unit merges with an ordinary case in the second pruning phase**:
adding `a ∧ b ∧ w` above and taking antecedent `y ∧ w`, the first phase leaves
`(c ∧ d) ∨ (a ∧ b ∧ y) ∨ (a ∧ b ∧ w)` with only `a ∧ b ∧ y` marked as a unit. Under antecedent
`y ∧ w` in the second phase, both collapse to `a ∧ b`; because units are not split thereafter,
the consequent becomes `(c ∧ d) ∨ (a ∧ b)`, regardless of disjunct order (`analyze_order_free`). -/
theorem unit_meets_ordinary_case :
    analyze 𝒜u [] [[pos y, pos w]] [[pos c, pos d], [pos a, pos y], [pos b, pos c], [pos a, pos b, pos w]] =
      [([[pos y, pos w]], [[[pos c, pos d]], [[pos b, pos a]]])] ∧
    analyze 𝒜u [] [[pos y, pos w]] [[pos a, pos b, pos w], [pos c, pos d], [pos a, pos y], [pos b, pos c]] =
      [([[pos y, pos w]], [[[pos c, pos d]], [[pos b, pos a]]])] := ⟨by decide, by decide⟩
end Units

/-! ## 6.3 Weakening in bad faith (§3.3.3) -/

section Apple
inductive Apple | apple | red | spaceshipPart
  deriving DecidableEq, Repr
instance : Atoms Apple := ⟨[.apple, .red, .spaceshipPart], by intro a; cases a <;> simp⟩
open Apple

/-- Appending `spaceshipPart` to the consequent is pruned under `Σ⁺ = {¬(spaceshipPart⁺)}`. -/
theorem weakening_consequent :
    analyze (fun _ => true) [.notEst (· spaceshipPart)] [[pos apple]] [[pos red], [pos spaceshipPart]] =
      [([[pos apple]], [[[pos red]]])] := by decide

/-- Appending it to the antecedent is pruned likewise. -/
theorem weakening_antecedent :
    analyze (fun _ => true) [.notEst (· spaceshipPart)] [[pos apple], [pos spaceshipPart]] [[pos red]] =
      [([[pos apple]], [[[pos red]]])] := by decide

/-- Parenthetical remark: if being an apple and being a spaceship part are analytically incompatible, pruning occurs without needing `Σ⁺`. -/
theorem weakening_analytic :
    analyze (fun v => excl (v apple) (v spaceshipPart)) [] [[pos apple]]
      [[pos red], [pos spaceshipPart]] = [([[pos apple]], [[[pos red]]])] := by decide

/-- Without `Σ⁺` or `𝒜`, nothing is pruned (confirming that the ground of pruning lies in the setup). -/
theorem weakening_needs_setup :
    analyze (fun _ => true) [] [[pos apple]] [[pos red], [pos spaceshipPart]] =
      [([[pos apple]], [[[pos red]], [[pos spaceshipPart]]])] := by decide
/-- **Every example in the paper satisfies the trigger condition for weakening in bad faith** (Part 4.7 `Malicious`), where the original projection is "apple → red" and the added disjunct is "spaceship part":
* unobserved (`Σ⁺ = {¬(spaceshipPart⁺)}`): added to the consequent (1), to the antecedent (2), or to both (3);
* non-possession established (`Σ⁺ = {(¬spaceshipPart)⁺}`) (4);
* apple and spaceship part analytically incompatible (5), in which case `Σ⁺` may be empty. -/
theorem spaceship_is_malicious :
    let Weakens := fun (𝒜 : CtxB Apple) (Sig : List (RowB Apple)) (φ ψ : DNFL Apple) =>
      Malicious 𝒜.toCtx (Sig.map RowB.toRow) (toDNF [[pos apple]]) (toDNF [[pos red]]) (toDNF φ) (toDNF ψ)
    Weakens (fun _ => true) [.notEst (· spaceshipPart)] [[pos apple]] [[pos red], [pos spaceshipPart]] ∧
    Weakens (fun _ => true) [.notEst (· spaceshipPart)] [[pos apple], [pos spaceshipPart]] [[pos red]] ∧
    Weakens (fun _ => true) [.notEst (· spaceshipPart)] [[pos apple], [pos spaceshipPart]] [[pos red], [pos spaceshipPart]] ∧
    Weakens (fun _ => true) [.est fun v => !v spaceshipPart] [[pos apple]] [[pos red], [pos spaceshipPart]] ∧
    Weakens (fun v => excl (v apple) (v spaceshipPart)) [] [[pos apple]] [[pos red], [pos spaceshipPart]] :=
  ⟨maliciousB_iff.mp (by decide), maliciousB_iff.mp (by decide), maliciousB_iff.mp (by decide), maliciousB_iff.mp (by decide),
    maliciousB_iff.mp (by decide)⟩

/-- Hence the general theorem `weakening_in_general` applies: since "apple → red" is observed, pruning "apple → (red ∨ spaceshipPart)" in any order
yields the exact same result as "apple → red", with "red" surviving. -/
theorem spaceship_undone {V₀ V : Case Apple → Case Apple → Prop} :
    let 𝒜 : CtxB Apple := fun _ => true
    let Sig : List (RowB Apple) := [.notEst (· spaceshipPart)]
    Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF [[pos apple]]) (toDNF [[pos red]]) V₀ →
      Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF [[pos apple]]) (toDNF [[pos red], [pos spaceshipPart]]) V →
        V = V₀ ∧ V (toCase [pos apple]) (toCase [pos red]) := fun h₀ h =>
  (weakening_in_general spaceship_is_malicious.1 h₀ h).2 (.computed (by decide)) _ _ (.computed (by decide) (by decide))
    ⟨⟨fun _ => false, rfl, by simp [toDNF_holds, Lit.holds]⟩, fun s => s = apple, rfl, evalC_iff.mp rfl, by simp [toDNF_holds, Lit.holds]⟩

/-- The same holds however the weakened content adding "spaceship part" is written: every surviving antecedent entails being an apple, and every surviving consequent entails being red. -/
theorem spaceship_any_writing {φ ψ : DNF Apple} {V : Case Apple → Case Apple → Prop} {a c : Case Apple}
    (hφ : ∀ v, φ.holds v → v apple = true ∨ v spaceshipPart = true)
    (hψ : ∀ v, ψ.holds v → v red = true ∨ v spaceshipPart = true)
    (h : Run (fun _ => True) [.notEst fun v => v spaceshipPart = true] φ ψ V) (hV : V a c) :
    (∀ v, a.holds v → v apple = true) ∧ ∀ v, a.holds v → c.holds v → v red = true := by
  have sep : ∀ p, p ≠ spaceshipPart → Separable (fun _ => True) (fun v => v p = true) fun v => v spaceshipPart = true :=
    fun p ne => separable_word (fun _ _ _ => trivial) fun v _ _ h => by rwa [flipAt, ite_eq_right ne.symm] at h
  exact ⟨fun v => antecedent_pruned ⟨fun v _ => hφ v, sep _ (by decide), .of_notEst (.head _) fun _ _ h => h.2⟩ h hV v trivial,
    fun v => consequent_pruned ⟨fun v _ => hψ v, sep _ (by decide), .of_notEst (.head _) fun _ _ h => h.2⟩ h hV v trivial⟩

/-- **The trigger condition is evaluated on standing disjuncts.** Suppose we add "non-red spaceship part" to "red":
1. "red ∨ (spaceshipPart ∧ ¬red)" is equivalent to "red ∨ spaceshipPart" and is pruned to the latter in the first pruning phase, so the standing added disjunct is "spaceshipPart".
2. If non-establishment of "spaceshipPart" belongs to the setup, this is weakening in bad faith and collapses back to "red".
3. If the setup specifies only non-establishment of "non-red spaceship part", the trigger is not met and "spaceshipPart" survives—since once "red" is observed,
   non-establishment of "non-red X" follows from that alone and says nothing about whether X itself was established. -/
theorem trigger_on_standing :
    let φ : DNFL Apple := [[pos apple]]
    let ψ : DNFL Apple := [[pos red], [pos spaceshipPart, neg red]]
    (standingCons (fun _ => true) ψ [pos apple]).map (·.lits) = [[pos red], [pos spaceshipPart]] ∧
    (maliciousB (fun _ => true) [.notEst (· spaceshipPart)] φ [[pos red]] φ ψ = true ∧
      analyze (fun _ => true) [.notEst (· spaceshipPart)] φ ψ = [([[pos apple]], [[[pos red]]])]) ∧
    (maliciousB (fun _ => true) [.notEst fun v => v spaceshipPart && !v red] φ [[pos red]] φ ψ = false ∧
      analyze (fun _ => true) [.notEst fun v => v spaceshipPart && !v red] φ ψ =
        [([[pos apple]], [[[pos red]], [[pos spaceshipPart]]])]) := by
  refine ⟨by decide, ⟨by decide, by decide⟩, by decide, by decide⟩
end Apple

section Imported
inductive Fruit | apple | red | sweet | imported
  deriving DecidableEq, Repr
instance : Atoms Fruit := ⟨[.apple, .red, .sweet, .imported], by intro a; cases a <;> simp⟩
open Fruit

/-- **When an added disjunct merges with the original content.** Adding "red and not sweet" to "red and sweet" yields "red" in the first pruning phase (1),
absorbing the original "red and sweet". Yet if "red and sweet" is established, "red" is also established, so the trigger fails and this is not weakening in bad faith (2);
the surviving "red" states only what was observed (3). In general, see Part 4.7 `absorbing_is_confirmed`. -/
theorem merged_is_confirmed :
    let Sig : List (RowB Fruit) := [.est fun v => v red && v sweet]
    let φ : DNFL Fruit := [[pos apple]]
    let ψ : DNFL Fruit := [[pos red, pos sweet], [pos red, neg sweet]]
    (standingCons (fun _ => true) ψ [pos apple]).map (·.lits) = [[pos red]] ∧
    maliciousB (fun _ => true) Sig φ [[pos red, pos sweet]] φ ψ = false ∧
    analyze (fun _ => true) Sig φ ψ = [([[pos apple]], [[[pos red]]])] := by
  refine ⟨by decide, by decide, by decide⟩

/-- **When original content is covered by other disjuncts.** Suppose whether an apple is imported is unchecked, so neither "red and imported" nor "sweet and not imported" is established:
1. Adding both to "red and sweet": neither survives (Part 4.7 `added_pruned`), yet since anything red and sweet is either imported or not imported,
   the original "red and sweet" is redundant and removed in the first pruning phase, leaving nothing projected. Because the two together are established, their combined trigger fails.
2. When the original content is "(red and sweet) ∨ (red and imported)" and only "sweet and not imported" is added: the trigger is met and the added disjunct is pruned,
   yet the original "red and sweet" branch is covered by the other branch together with the added disjunct, leaving only the partial result "red and imported".
3. Even when the original content is observed, the surviving "red and imported" need not be established; in that case the pruned tree has no positive instance (C2 in §3.2.2) and is not projected. -/
theorem covered_by_two :
    let Sig : List (RowB Fruit) := [.notEst fun v => v red && v imported, .notEst fun v => v sweet && !v imported]
    (analyze (fun _ => true) Sig [[pos apple]] [[pos red, pos sweet], [pos red, pos imported], [pos sweet, neg imported]] = [] ∧
      maliciousB (fun _ => true) Sig [[pos apple]] [[pos red, pos sweet]] [[pos apple]]
        [[pos red, pos sweet], [pos red, pos imported], [pos sweet, neg imported]] = false) ∧
    (analyze (fun _ => true) [.notEst fun v => v sweet && !v imported] [[pos apple]]
        [[pos red, pos sweet], [pos red, pos imported], [pos sweet, neg imported]] =
          [([[pos apple]], [[[pos red, pos imported]]])] ∧
      maliciousB (fun _ => true) [.notEst fun v => v sweet && !v imported] [[pos apple]]
        [[pos red, pos sweet], [pos red, pos imported]] [[pos apple]]
        [[pos red, pos sweet], [pos red, pos imported], [pos sweet, neg imported]] = true) ∧
    ∃ s : Situation (CtxB.toCtx fun _ : Val Fruit => true), s.Satisfies [.notEst fun v => (v sweet && !v imported) = true] ∧
      (s.Est fun v => (toDNF [[pos apple]]).holds v ∧ (toDNF [[pos red, pos sweet], [pos red, pos imported]]).holds v) ∧
      ¬ s.Est fun v => (toCase [pos red, pos imported]).holds v := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
  -- Known to be a red sweet apple, while whether it is imported is unknown
  refine ⟨⟨fun v => v apple = true ∧ v red = true ∧ v sweet = true, ⟨fun _ => true, rfl, rfl, rfl⟩, fun _ _ => rfl⟩, fun r hr => ?_, fun v hv => ?_, fun h => ?_⟩
  · cases List.mem_singleton.mp hr
    exact fun h => absurd (h (fun _ => true) ⟨rfl, rfl, rfl⟩) (by decide)
  · obtain ⟨h₁, h₂, h₃⟩ := hv
    simp [toDNF_holds, Lit.holds, h₁, h₂, h₃]
  · exact absurd (evalC_iff.mpr (h (fun a => a != imported) ⟨rfl, rfl, rfl⟩)) (by decide)
end Imported

/-! ### "Dog or cat" in the dark

Suppose someone sees a shape in the dark and establishes only that it is either a dog or a cat.
Is "dog or cat" projected? The verdict depends on whether the inability to distinguish them
**belongs to the setup**, since `Σ⁺` records only what the setup establishes for every positive
instance (§3.3.3, §6.2). For the general theorem, see Part 8, 8.5. -/

section DogCat
inductive DC | obs | dog | cat | animal
  deriving DecidableEq, Repr
instance : Atoms DC := ⟨[.obs, .dog, .cat, .animal], by intro a; cases a <;> simp⟩
open DC

/-- `𝒜`: dogs and cats are mutually exclusive, and both are animals. -/
def 𝒜dc : CtxB DC := fun v =>
  excl (v dog) (v cat) && imp (v dog) (v animal) && imp (v cat) (v animal)

/-- First, the paper's own example (§3.2.2): "I did not see a cat, yet I saw a dog or a cat"
normalises to "I saw a dog", whether "not a cat" is read as part of the report (first conjunct)
or as non-establishment `¬(cat⁺)` (second conjunct). -/
theorem cat_not_seen :
    analyze 𝒜dc [] [[pos obs]] [[neg cat, pos dog], [neg cat, pos cat]] =
      [([[pos obs]], [[[pos dog]]])] ∧
    analyze 𝒜dc [.notEst (· cat), .est fun v => v dog || v cat] [[pos obs]]
      [[pos dog], [pos cat]] = [([[pos obs]], [[[pos dog]]])] := ⟨by decide, by decide⟩

/-- **When the inability to tell is merely accidental**: since positive instances identified as
dogs were possible under the setup, neither `¬(dog⁺)` nor `¬(cat⁺)` enters `Σ⁺` (just as with
`male ∨ female` in §6.2), and `dog ∨ cat` is projected as is—even if `(dog ∨ cat)⁺` is added to `Σ⁺`
(second conjunct). The observer is not required to distinguish which disjunct holds; the README of
the Projection Analysis calculator likewise states that this is not required. -/
theorem dogcat_by_accident :
    analyze 𝒜dc [] [[pos obs]] [[pos dog], [pos cat]] =
      [([[pos obs]], [[[pos dog]], [[pos cat]]])] ∧
    analyze 𝒜dc [.est fun v => v dog || v cat] [[pos obs]] [[pos dog], [pos cat]] =
      [([[pos obs]], [[[pos dog]], [[pos cat]]])] := ⟨by decide, by decide⟩

/-- **When the inability to tell belongs to the setup** (e.g. a sensor registering only that
something passed): both `¬(dog⁺)` and `¬(cat⁺)` enter `Σ⁺`, while `(dog ∨ cat)⁺` is established
(establishment need not rely solely on direct observation, §3.3.3). This `Σ⁺` is consistent (next theorem). -/
def SigDC : List (RowB DC) :=
  [.notEst (· dog), .notEst (· cat), .est fun v => v dog || v cat]

theorem dogcat_consistent : ∃ s : Situation 𝒜dc.toCtx, s.Satisfies (SigDC.map RowB.toRow) := by
  refine ⟨⟨fun v => 𝒜dc v = true ∧ (v dog || v cat) = true,
    ⟨fun a => decide (a = dog ∨ a = animal), by decide⟩, fun _ h => h.1⟩, ?_⟩
  intro r hr
  simp only [SigDC, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact fun h => absurd (h (fun a => decide (a = cat ∨ a = animal)) (by decide)) (by decide)
  · exact fun h => absurd (h (fun a => decide (a = dog ∨ a = animal)) (by decide)) (by decide)
  · exact fun v hv => hv.2

/-- Under this setup, both disjuncts of `dog ∨ cat` are pruned and nothing is projected. -/
theorem dogcat_not_projected :
    analyze 𝒜dc SigDC [[pos obs]] [[pos dog], [pos cat]] = [] := by decide

/-- Under the same setup, reporting what was seen as `animal` is projected. -/
theorem dogcat_as_animal :
    analyze 𝒜dc SigDC [[pos obs]] [[pos animal]] = [([[pos obs]], [[[pos animal]]])] := by decide

end DogCat

/-! ## 6.4 The two languages (§6.1) -/

section TwoLanguages
inductive L2 | E | T | G | B | gr | bl
  deriving DecidableEq, Repr
instance : Atoms L2 := ⟨[.E, .T, .G, .B, .gr, .bl], by intro a; cases a <;> simp⟩
open L2

/-- `𝒜 = {𝔊x ↔ ((Tx ∧ Gx) ∨ (¬Tx ∧ Bx)), Gx ↔ ((Tx ∧ 𝔊x) ∨ (¬Tx ∧ 𝔅x))}` conceded by the Objection in §6.1. -/
def 𝒜₂ : CtxB L2 := fun v =>
  (v gr == ((v T && v G) || (!v T && v B))) && (v G == ((v T && v gr) || (!v T && v bl)))

/-- As the Objection in §6.1 notes, when formalised as primitive predicates, neither
`∀x(Ex → Gx)` nor `∀x(Ex → 𝔊x)` is pruned. The Reply treats this not as a defect of the calculus
but as a matter of the ethics of formalisation—confirming that this step is indispensable. -/
theorem both_primitive_unpruned :
    analyze 𝒜₂ [.est (· T)] [[pos E]] [[pos G]] = [([[pos E]], [[[pos G]]])] ∧
    analyze 𝒜₂ [.est (· T)] [[pos E]] [[pos gr]] = [([[pos E]], [[[pos gr]]])] := by
  constructor <;> decide
end TwoLanguages

/-! ## 6.5 Variants (§7)

This section computes only the pruning verdicts for the §7 variants. Reading those outputs as
projections, establishing subsumption via a restricted projective class, and proving the
reduction to Hume's question are carried out in `Grue/Variants.lean`.

The paper explicitly writes formulas for `grue₂`, `GrueMon`, the disjunctive riddle ("sampled or
green", etc.), and consequent-gruesome abduction. It does not write out formulas for `emerose`,
`emerose₁`, `emerose₂`, `Operald`, or antecedent-gruesome abduction; for these we use the same
formulas as the worked examples of the Projection Analysis calculator (`Tx` = examined before `t`,
or "sampled" for `Operald`):
* `emerose`: antecedent `(Tx ∧ Ex) ∨ (¬Tx ∧ Rx)`, consequent `(Tx ∧ Gx) ∨ (¬Tx ∧ Bx)`
* `emerose₁`: antecedent `(Tx ∧ Ex) ∨ (¬Tx ∧ Rx)`, consequent `Gx`
* `emerose₂`, `Operald`: antecedent `Ex ∨ (¬Tx ∧ Rx)`, consequent = the mentioned predicate
* antecedent-gruesome abduction: antecedent `(Tx ∧ Cx) ∨ (¬Tx ∧ Dx)`, consequent `Wx` -/

section Variants
inductive V | E | T | G | B | R
  deriving DecidableEq, Repr
instance : Atoms V := ⟨[.E, .T, .G, .B, .R], by intro a; cases a <;> simp⟩
open V

/-- §7.1: `grue₂`. Placing the sample-boundary predicate `L` in position `T` yields the same calculation as §4. -/
theorem grue₂ : analyze (fun v => excl (v G) (v B)) [.est (· T)] [[pos E]]
    [[pos T, pos G], [neg T, pos B]] = [([[pos E]], [[[pos T, pos G]]])] := by decide

/-- §7: Goodman's `emerose`. -/
theorem emerose : analyze (fun v => excl (v G) (v B)) [.est (· T)]
    [[pos T, pos E], [neg T, pos R]] [[pos T, pos G], [neg T, pos B]] =
      [([[pos T, pos E]], [[[pos G]]])] := by decide

/-- §7: `emerose₁` — the antecedent is restricted to `Tx ∧ Ex`. -/
theorem emerose₁ : analyze (fun _ => true) [.est (· T)]
    [[pos T, pos E], [neg T, pos R]] [[pos G]] = [([[pos T, pos E]], [[[pos G]]])] := by decide

/-- §7: `emerose₂` — coincides with the projection of the mentioned predicate ("all emeralds are green"). -/
theorem emerose₂ : analyze (fun _ => true) [.est (· T)]
    [[pos E], [neg T, pos R]] [[pos G]] = [([[pos E]], [[[pos G]]])] := by decide

/-- §7: `Operald` (reading `E` as opal, `R` as emerald, and `T` as sampled). -/
theorem operald : analyze (fun _ => true) [.est (· T)]
    [[pos E], [neg T, pos R]] [[pos B]] = [([[pos E]], [[[pos B]]])] := by decide

/-- §7.3: Abduction with a gruesome predicate in the antecedent (reading `E` as `C` and `R` as arbitrary `D`). -/
theorem abduction_antecedent : analyze (fun _ => true) [.est (· T)]
    [[pos T, pos E], [neg T, pos R]] [[pos B]] = [([[pos T, pos E]], [[[pos B]]])] := by decide

/-- §7.3: Abduction with a gruesome predicate in the consequent (reading `B` as `W` and `R` as arbitrary `D`). -/
theorem abduction_consequent : analyze (fun _ => true) [.est (· T)]
    [[pos E]] [[pos T, pos B], [neg T, pos R]] = [([[pos E]], [[[pos T, pos B]]])] := by decide
end Variants

section Freitag
inductive Fr | ball | S | G | B
  deriving DecidableEq, Repr
instance : Atoms Fr := ⟨[.ball, .S, .G, .B], by intro a; cases a <;> simp⟩
open Fr

/-- §7.2: Freitag's Case 1 — colour unexamined, `Σ⁺ = {¬(Gx⁺), ¬((¬Gx)⁺)}`. -/
def Sig₁ : List (RowB Fr) := [.notEst (· G), .notEst fun v => !v G]
/-- §7.2: Freitag's Case 2 — known to be green, `Σ⁺ = {Gx⁺}`. -/
def Sig₂ : List (RowB Fr) := [.est (· G)]
def 𝒜f : CtxB Fr := fun v => excl (v G) (v B)

/-- In Case 1, every disjunctive hypothesis is pruned down to `sampled` alone. -/
theorem case1 :
    analyze 𝒜f Sig₁ [[pos ball]] [[pos S], [pos G]] = [([[pos ball]], [[[pos S]]])] ∧
    analyze 𝒜f Sig₁ [[pos ball]] [[pos S], [neg G]] = [([[pos ball]], [[[pos S]]])] ∧
    analyze 𝒜f Sig₁ [[pos ball]] [[pos S], [pos B]] = [([[pos ball]], [[[pos S]]])] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- §7.2: "the disjunctive hypotheses in Case 1 are examples of bad-faith weakening (§3.3.3), adding a disjunct whose non-establishment belongs to the setup."
The original projection is "ball → sampled", and the added disjuncts are green, non-green, and blue; non-establishment of green and non-green is in Σ⁺, and blue entails non-green. -/
theorem case1_is_weakening : ∀ ψ ∈ ([[[pos S], [pos G]], [[pos S], [neg G]], [[pos S], [pos B]]] : List (DNFL Fr)),
    Malicious 𝒜f.toCtx (Sig₁.map RowB.toRow) (toDNF [[pos ball]]) (toDNF [[pos S]]) (toDNF [[pos ball]]) (toDNF ψ) := fun ψ h =>
  maliciousB_iff.mp ((by decide : ∀ ψ ∈ ([[[pos S], [pos G]], [[pos S], [neg G]], [[pos S], [pos B]]] : List (DNFL Fr)),
    maliciousB 𝒜f Sig₁ [[pos ball]] [[pos S]] [[pos ball]] ψ = true) ψ h)

/-- However any of these disjunctive hypotheses is written, only "sampled" survives. -/
theorem case1_any_writing {φ ψ : DNF Fr} {V : Case Fr → Case Fr → Prop} {a c : Case Fr} {l : Lit Fr}
    (hl : l = pos G ∨ l = neg G ∨ l = pos B) (form : ∀ v, 𝒜f.toCtx v → ψ.holds v → v S = true ∨ l.holds v)
    (h : Run 𝒜f.toCtx (Sig₁.map RowB.toRow) φ ψ V) (hV : V a c) :
    ∀ v, 𝒜f.toCtx v → a.holds v → c.holds v → v S = true := by
  refine consequent_pruned ⟨form, separable_word (fun v hv _ => ?_) fun v _ _ => ?_, ?_⟩ h hV
  · simpa [CtxB.toCtx, 𝒜f, excl, flipAt] using hv
  · rcases hl with rfl | rfl | rfl <;> simp [Lit.holds, flipAt]
  · rcases hl with rfl | rfl | rfl
    · exact .of_notEst (.head _) fun _ _ h => h.2
    · exact .of_notEst (.tail _ (.head _)) fun _ _ h => by simpa [Lit.holds] using h.2
    · exact .of_notEst (.tail _ (.head _)) fun v hv h => by have := h.2; simp [CtxB.toCtx, 𝒜f, excl, Lit.holds] at hv this ⊢; simp_all

/-- In Case 2, "sampled or green" survives while "blue" is pruned from "sampled or blue". -/
theorem case2 :
    analyze 𝒜f Sig₂ [[pos ball]] [[pos S], [pos G]] = [([[pos ball]], [[[pos S]], [[pos G]]])] ∧
    analyze 𝒜f Sig₂ [[pos ball]] [[pos S], [pos B]] = [([[pos ball]], [[[pos S]]])] := by
  constructor <;> decide
end Freitag

section GrueMon
inductive Mon | E | G | B | M | N
  deriving DecidableEq, Repr
instance : Atoms Mon := ⟨[.E, .G, .B, .M, .N], by intro a; cases a <;> simp⟩
open Mon

/-- §7.2: `GrueMon`. As the paper notes, `¬(Bx⁺)` alone suffices to prune the blue disjunct,
even without requiring `N` to be `¬M`. -/
theorem grueMon : analyze (fun v => excl (v G) (v B)) [.notEst (· B)] [[pos E]]
    [[pos G, pos M], [pos B, pos N]] = [([[pos E]], [[[pos G, pos M]]])] := by decide

/-- Note, however, that pruning solely from non-establishment ¬(Bx⁺) also uses the step "if a conjunction is established, each conjunct is established" (Part 3 `not_adopt_of_not_est`):
only by inferring "blue is established" from "emerald, blue, and exists on a non-Monday is established" does it clash with ¬(Bx⁺).
Under only the laws for ⁺ stated explicitly in the paper, a report adopting the blue cell pair remains possible. -/
theorem grueMon_needs_part : ∃ R : Report (CtxB.toCtx fun v : Val Mon => excl (v G) (v B)),
    R.Satisfies [.notEst fun v => v B = true] ∧ R.Adopt (toCase [pos E, pos B, pos N]) := by
  refine unconfirmed_needs_part (fun r hr => ⟨_, List.mem_singleton.mp hr⟩) ⟨fun s => s != G, rfl, evalC_iff.mp rfl⟩ fun X hX e => ?_
  cases List.mem_singleton.mp hX
  -- A non-emerald blue thing is blue, yet does not satisfy the cell pair
  have h : (toCase [pos E, pos B, pos N]).holds fun s => decide (s = B) := (iff_of_eq (congrFun e _)).mp rfl
  exact absurd (show decide (E = B) = true from h (pos E) (.head _)) (by decide)

/-- Using (¬Bx)⁺ instead avoids that extra step: the laws stated explicitly in the paper already forbid adopting the blue cell pair. -/
theorem grueMon_by_not_blue (R : Report (CtxB.toCtx fun v : Val Mon => excl (v G) (v B)))
    (h : R.Est fun v => ¬ v B = true) : ¬ R.Adopt (toCase [pos E, pos B, pos N]) :=
  R.not_adopt_of_est h fun _ _ hc hn => hn (hc (pos B) (.tail _ (.head _)))

/-- The same holds if `(¬Bx)⁺` is established. -/
theorem grueMon' : analyze (fun v => excl (v G) (v B)) [.est fun v => !v B] [[pos E]]
    [[pos G, pos M], [pos B, pos N]] = [([[pos E]], [[[pos G, pos M]]])] := by decide

/-- Conversely, establishing `Mx⁺` ("exists on a Monday") alone does not prune `GrueMon`; the colour row does the work. -/
theorem grueMon_needs_color : analyze (fun v => excl (v G) (v B)) [.est (· M)] [[pos E]]
    [[pos G, pos M], [pos B, pos N]] =
      [([[pos E]], [[[pos G, pos M]], [[pos B, pos N]]])] := by decide
end GrueMon

/-! ## 6.6 A pruned tree can be strictly stronger or strictly weaker than the original (§3.4 end) -/

/-- Strictly **stronger** for grue. -/
theorem pruned_strictly_stronger :
    (∀ (U : Type) (E Q X Y : U → Prop), Hyp E (fun x => Q x ∧ X x) → Hyp E (Gruesome Q X Y)) ∧
    ∃ (E Q X Y : Unit → Prop), Hyp E (Gruesome Q X Y) ∧ ¬ Hyp E fun x => Q x ∧ X x :=
  ⟨fun _ _ _ _ Y h => pruned_implies_original Y h,
    fun _ => True, fun _ => False, fun _ => True, fun _ => True,
    fun _ _ => .inr ⟨id, trivial⟩, fun h => (h () trivial).1⟩

/-- Strictly **weaker** for `emerose₁`. -/
theorem pruned_strictly_weaker :
    (∀ (U : Type) (E Q R X : U → Prop),
      Hyp (Gruesome Q E R) X → Hyp (fun x => Q x ∧ E x) X) ∧
    ∃ (E Q R X : Unit → Prop), Hyp (fun x => Q x ∧ E x) X ∧ ¬ Hyp (Gruesome Q E R) X :=
  ⟨fun _ _ _ _ _ h x hx => h x (.inl hx),
    fun _ => True, fun _ => False, fun _ => True, fun _ => False,
    fun _ hx => hx.1, fun h => h () (.inr ⟨id, trivial⟩)⟩

end Grue.Examples
