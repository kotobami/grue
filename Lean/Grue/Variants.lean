import Grue.Time
/-!
# Part 7(c): General Theorem from Pruning to Reduction, and Subsequent Discussions (Paper §§2.2, 4, 5, 7)

In Part 6 (6.5) we computed the pruning results for the variant formulas under analysis. Here we **read those results as projections** and verify the following claim of §7 of the paper:

> In all of these subsequent discussions, so long as Goodman's question arises, the projection of the gruesome predicate is either subsumed under the projection of the predicate it mentions—as a projection of that mentioned predicate whose projective class is restricted (directly via the antecedent, or via C3)—or coincides with it.
> What remains is Hume's question: what grounds justify extending the projection of the mentioned predicate beyond that restriction (into the difference between the projective classes)?

**The premises are the same five as in the main theorem** (Part 7(a) `Question`, `Question.Extendable`). What changes from one variant to another, besides the formula under analysis, is only how the terms are read:

* The boundary T is read as 'examined before t' (as in §4), as 'is in the sample' for Operald (§7) and grue₂ (§7.1), and as 'exists on a Monday' for GrueMon (§7.2).
* Green is the mentioned predicate—read as 'blue' for Operald, and as 'bore white beans' for abduction (§7.3). Blue is a predicate incompatible with it;
  in variants where no rival colour appears, it may simply be read as 'not green'.
* Other terms (rose, an arbitrary property D, 'exists on a day other than Monday') may be any property whatsoever in each situation, since no prediction concerning them survives pruning.

Nor is Σ⁺ an additional premise. Σ⁺ = {Tx⁺} follows from Premise 2 (green and grue are supported by the same evidence), because Premise 2 is equivalent to 'every positive instance of green is established to lie inside the boundary' (`same_evidence_iff`). For GrueMon, Σ⁺ = {¬(Bx⁺)} follows from the incompatibility of green and blue (Premise 3).

The projections of the pruned trees fall into three groups:

* **Restricted directly by the antecedent**: emerose, emerose₁ (§7), and abduction in the antecedent (§7.3).
* **Restricted via C3**: grue₂ (§7.1), GrueMon (§7.2), and abduction in the consequent (§7.3). Tamara (§7.2) has the same formula under analysis and Σ⁺ as §4, so it is the main theorem `argument` itself.
* **Coinciding with the projection of the mentioned predicate**: emerose₂, Operald (§7), and weakening in bad faith (§3.3.3).

The opening sentence of §7 is formalised as a single theorem `variant_returns`. The three cases correspond to whether the restriction falls on the antecedent, on the consequent, or on neither (`Limit`).
Weakening in bad faith compares against an original projection and is therefore proved as a separate theorem (`weakening_coincides`), which uses no premise about a boundary.
The disjunctive riddle (Freitag in §7.2) asks not for a reduction of the question but for a projectibility verdict, so we carry it all the way to the verdict under C1–C3 (`case1_verdict`, `case2_green_verdict`, `case2_blue_verdict`),
using also the fact that it is known which objects are in the sample and which are balls (`KnownSample`, `FitsSample`, `KindKnown`).

The paper does not write out formulas under analysis for every variant in §7; see Part 6 (6.5) for how each is written.
-/

namespace Grue
open Lit Examples

variable {C : Type}

/-! ## Reading a Pruned Tree as a Projection

In the main theorem the antecedent was always 'is an emerald'. In the variants, the antecedent is also pruned. We therefore formulate how a projection is determined (Part 7(a) `Scene.projection`) for an arbitrary antecedent. -/

/-- **Projecting a hypothesis `∀x(Px → Kx)`**: its scope consists of those instances of P that are not settled to be either positive or negative instances, minus any instance that can only be a negative instance regardless of its colour. -/
def Scene.projectionOf (S : Scene C) (P K : State C → C → Prop) (w : State C) : Projection C :=
  ⟨K w, fun c => (P w c ∧ (¬ Settled S.known fun w => P w c ∧ K w c) ∧ ¬ Settled S.known fun w => P w c ∧ ¬ K w c) ∧
    ∃ v, w.OnlyColour v c ∧ K v c⟩

/-- When the antecedent is 'is an emerald', this coincides with the projection used in the main theorem. -/
theorem Scene.projectionOf_emerald (S : Scene C) (K : State C → C → Prop) : S.projectionOf State.E K = S.projection K := rfl

section Branch
variable {A : Type} (S : Scene C) (I : State C → A → C → Prop) (V : Case A → Case A → Prop) (a : Case A)

/-- **Reading the result of pruning as a projection**. V is the set of cell pairs surviving procedure F1–F5 (Part 2(g) `Run`). We read the branch with antecedent cell `a`
as 'every instance satisfying `a` satisfies one of the surviving consequent cells' and project it. `I w` is the reading of the symbols in situation `w`.
If the antecedent cell contains 'examined before t', the scope is restricted to the inside of the boundary from the start, without relying on C3. -/
def branchOf : State C → Projection C :=
  S.projectionOf (fun w c => a.holds (valOf (I w) c)) fun w c => ∃ d, V a d ∧ d.holds (valOf (I w) c)

/-- **The branch has a positive instance** (C2). By the Observedness Thesis, 'the hypothesis has a positive instance' in C2 must be re-read as 'the pruned tree has a positive instance' (§3.2.2).
This states that condition for a post-pruning branch. When antecedent cell `a` represents 'is an emerald', this is C2 of §3.2.1 itself,
and has the same meaning as `pruned_has_positive` for the pruned tree of §4. -/
def HasPositiveOf : Prop :=
  ∃ c, Settled S.known fun w => a.holds (valOf (I w) c) ∧ ∃ d, V a d ∧ d.holds (valOf (I w) c)
end Branch

/-! ## Reduction of the Question -/

/-- **Reduction of the question**: the content of the conclusions of §§5 and 7. `p` is the projection of the pruned tree of a gruesome predicate; `w` ranges over situations compatible with what is known.
Only the final two fields use Premise 5. -/
structure ReturnsToHume (Q : Question C) (p : State C → Projection C) : Prop where
  /-- The scope of projection is precisely the part of green's projective scope that lies inside the boundary. -/
  limited : ∀ w, Q.known w → ∀ c, (p w).cls c ↔ (Q.projection State.G w).cls c ∧ w.T c
  /-- It is subsumed under the projection of the mentioned predicate as a projection of the mentioned predicate with a restricted projective class. -/
  subsumed : ∀ w, Q.known w → Restricts (p w) (Q.projection State.G w)
  /-- What remains is extending the mentioned predicate outside the boundary. -/
  rest : ∀ w, Q.known w → ((p w).beyond (Q.projection State.G w) ↔ w.extension .GB)
  /-- That extension is not settled either as true or as false by what is known, even if all predictions of the pruned tree are granted. -/
  humean : Q.Extendable .GB → Humean (fun w => Q.known w ∧ (p w).claim) fun w => (p w).beyond (Q.projection State.G w)
  /-- Once Hume's question is answered, this closes in tandem. -/
  closes : Q.Extendable .GB → ∀ J, Q.Answered State.G J → J fun w => (p w).beyond (Q.projection State.G w)

/-- **Coinciding with the projection of the mentioned predicate**: the projective scope is identical, and it says the same thing throughout that scope. -/
def Coincides (Q : Question C) (p : State C → Projection C) : Prop :=
  ∀ w, Q.known w → Restricts (p w) (Q.projection State.G w) ∧ Restricts (Q.projection State.G w) (p w)

section General
variable (Q : Question C) {w : State C} {c : C}

/-- No restriction applies to the projection of green: its scope is the entirety of emeralds that are not positive instances of green. -/
theorem Question.green_class : (Q.projection State.G w).cls c ↔ w.E c ∧ ¬ Q.Positive State.G c :=
  ⟨fun h => ⟨h.1.1, h.1.2.1⟩, fun h => ⟨⟨h.1, h.2, fun hn => Q.projected.C3 ⟨c, hn⟩⟩,
    w.paint c True False (·.2), State.paint_only, State.paint_colours.1.mpr trivial⟩⟩

/-- Any projection whose scope is restricted to the inside of the boundary and which agrees with green there satisfies the conclusions of §7. -/
theorem returns_within {p : State C → Projection C}
    (limited : ∀ w, Q.known w → ∀ c, (p w).cls c ↔ (Q.projection State.G w).cls c ∧ w.T c)
    (same : ∀ w, Q.known w → ∀ c, (p w).cls c → ((p w).content c ↔ w.G c)) : ReturnsToHume Q p := by
  have rest : ∀ w, Q.known w → ((p w).beyond (Q.projection State.G w) ↔ w.extension .GB) := fun w hw =>
    ⟨fun h c hE ht => h c ⟨Q.green_class.mpr ⟨hE, Q.outside_not_positive hw ht⟩, fun hc => ht ((limited w hw c).mp hc).2⟩,
     fun h c hc => h c (Q.green_class.mp hc.1).1 fun ht => hc.2 ((limited w hw c).mpr ⟨hc.1, ht⟩)⟩
  -- If every emerald inside the boundary is green, all predictions of p are right
  have hume : Q.Extendable .GB → Humean (fun w => Q.known w ∧ (p w).claim) fun w => (p w).beyond (Q.projection State.G w) := fun h =>
    have ⟨h₁, h₂⟩ := Q.extension_open h (A := fun w => (p w).claim) fun w hw green c hc =>
      have hc' := (limited w hw c).mp hc
      (same w hw c hc).mpr (green c (Q.green_class.mp hc'.1).1 hc'.2)
    ⟨fun hs => h₁ fun w hw => (rest w hw.1).mp (hs w hw), fun hs => h₂ fun w hw he => hs w hw ((rest w hw.1).mpr he)⟩
  exact ⟨limited, fun w hw => ⟨fun c hc => ((limited w hw c).mp hc).1, same w hw⟩, rest, hume,
    fun h J a => a Q.projected (fun w c => ¬ (p w).cls c) (hume h).weaken⟩

/-! ### Subsumed or Coinciding (Opening Sentence of §7)

In a pruned tree, the restriction 'lies inside the boundary' may fall on the antecedent, on the consequent, on both, or on neither.
A restriction on the antecedent restricts the projective class directly; a restriction on the consequent restricts it via C3. -/

/-- **Restriction**: whether 'lies inside the boundary' remains conjoined (`inside`) or not (`none`). -/
inductive Limit
  | none
  | inside

/-- Instance `c` satisfies the restriction. When no restriction applies, it is always satisfied. -/
def Limit.holds : Limit → State C → C → Prop
  | .none, _, _ => True
  | .inside, w, c => w.T c

/-- Every positive instance of green is established to satisfy the restriction (Premises 2 and 3; Part 7(a) `Question.inside`). -/
theorem Limit.of_positive (l : Limit) (hc : Q.Positive State.G c) : Settled Q.known fun w => l.holds w c := by
  cases l
  · exact fun _ _ => trivial
  · exact Q.inside hc

/-- Whether the restriction is satisfied does not depend on colour. -/
theorem Limit.colourless (l : Limit) {v : State C} (h : w.OnlyColour v c) : l.holds v c ↔ l.holds w c := by
  cases l
  · exact .rfl
  · exact iff_of_eq (congrFun h.T c)

/-- **Restriction of the projective class**: if the antecedent is 'emerald satisfying `l₁`' and the consequent is 'green satisfying `l₂`', then the projective scope is the part of green's projective scope satisfying both `l₁` and `l₂`. -/
theorem limited_class (l₁ l₂ : Limit) {P K : State C → C → Prop} (ante : ∀ w c, P w c ↔ l₁.holds w c ∧ w.E c)
    (cons : ∀ w c, P w c → (K w c ↔ l₂.holds w c ∧ w.G c)) (hw : Q.known w) :
    (Q.projectionOf P K w).cls c ↔ (Q.projection State.G w).cls c ∧ l₁.holds w c ∧ l₂.holds w c := by
  -- The positive instances are the same as the positive instances of green
  have positive : (Settled Q.known fun w => P w c ∧ K w c) ↔ Q.Positive State.G c :=
    ⟨fun h w hw => ⟨((ante w c).mp (h w hw).1).2, ((cons w c (h w hw).1).mp (h w hw).2).2⟩, fun h w hw =>
      have hP := (ante w c).mpr ⟨l₁.of_positive Q h w hw, (h w hw).1⟩
      ⟨hP, (cons w c hP).mpr ⟨l₂.of_positive Q h w hw, (h w hw).2⟩⟩⟩
  constructor
  · rintro ⟨⟨hP, h₁, _⟩, v, o, hk⟩
    have ⟨q₁, hE⟩ := (ante w c).mp hP
    have hv := (ante v c).mpr ⟨(l₁.colourless o).mpr q₁, o.E ▸ hE⟩
    exact ⟨Q.green_class.mpr ⟨hE, mt positive.mpr h₁⟩, q₁, (l₂.colourless o).mp ((cons v c hv).mp hk).1⟩
  · rintro ⟨hc, q₁, q₂⟩
    have ⟨hE, hp⟩ := Q.green_class.mp hc
    have hP := (ante w c).mpr ⟨q₁, hE⟩
    -- If both restrictions are satisfied, changing the colour to green makes it satisfy the consequent
    have fits : ∀ v, w.OnlyColour v c → v.G c → K v c := fun v o g =>
      (cons v c ((ante v c).mpr ⟨(l₁.colourless o).mpr q₁, o.E ▸ hE⟩)).mpr ⟨(l₂.colourless o).mpr q₂, g⟩
    refine ⟨⟨hP, mt positive.mp hp, fun hn => ?_⟩, w.paint c True False (·.2), State.paint_only,
      fits _ State.paint_only (State.paint_colours.1.mpr trivial)⟩
    by_cases ho : Q.Open c
    · obtain ⟨⟨v, hv, tv, green⟩, _⟩ := Q.free c ho w hw
      have q₂' : l₂.holds v c := by
        cases l₂
        · trivial
        · exact tv.mpr q₂
      exact (hn v hv).2 ((cons v c (hn v hv).1).mpr ⟨q₂', green⟩)
    · rcases Scene.closed ho with h | h
      · exact (hn w hw).2 ((cons w c hP).mpr ⟨q₂, h w hw⟩)
      · exact Q.projected.C3 ⟨c, fun w hw => ⟨((ante w c).mp (hn w hw).1).2, h w hw⟩⟩

/-- **Subsumed or coinciding**: `p` is the projection of the pruned tree, `l₁` the restriction on the antecedent, and `l₂` the restriction on the consequent. -/
structure SubsumedOrSame (Q : Question C) (l₁ l₂ : Limit) (p : State C → Projection C) : Prop where
  /-- If a restriction applies to either side, `p` is subsumed under the projection of the mentioned predicate with a restricted projective class, and the remaining difference is Hume's question. -/
  subsumed : l₁ = .inside ∨ l₂ = .inside → ReturnsToHume Q p
  /-- If no restriction applies to either side, `p` coincides with the projection of the mentioned predicate. -/
  same : l₁ = .none → l₂ = .none → Coincides Q p

/-- **Opening sentence of §7**: if the pruned tree's antecedent reads as 'emerald satisfying `l₁`' and its consequent as 'green satisfying `l₂`', then its projection
is either subsumed under the projection of green as a projection of green whose projective class is restricted (directly by `l₁`, or via C3 by `l₂`), or coincides with it. -/
theorem subsumed_or_same (l₁ l₂ : Limit) {P K : State C → C → Prop} (ante : ∀ w c, P w c ↔ l₁.holds w c ∧ w.E c)
    (cons : ∀ w c, P w c → (K w c ↔ l₂.holds w c ∧ w.G c)) : SubsumedOrSame Q l₁ l₂ (Q.projectionOf P K) := by
  have cls := fun w hw c => limited_class (w := w) (c := c) Q l₁ l₂ ante cons hw
  have same : ∀ w, Q.known w → ∀ c, (Q.projectionOf P K w).cls c → (K w c ↔ w.G c) := fun w hw c hc =>
    let ⟨hc', q₁, q₂⟩ := (cls w hw c).mp hc
    (cons w c ((ante w c).mpr ⟨q₁, (Q.green_class.mp hc').1⟩)).trans (and_iff_right q₂)
  refine ⟨fun h => returns_within Q (fun w hw c => (cls w hw c).trans (and_congr_right fun _ => ?_)) same, ?_⟩
  · rcases h with rfl | rfl
    · cases l₂
      · exact iff_of_eq (and_true _)
      · exact and_self_iff
    · cases l₁
      · exact iff_of_eq (true_and _)
      · exact and_self_iff
  · rintro rfl rfl w hw
    exact ⟨⟨fun c hc => ((cls w hw c).mp hc).1, same w hw⟩,
      fun c hc => (cls w hw c).mpr ⟨hc, trivial, trivial⟩, fun c hc => (same w hw c ((cls w hw c).mpr ⟨hc, trivial, trivial⟩)).symm⟩

/-- **Restriction via C3**: the case where the pruned tree is `∀x(Ex → (Tx ∧ Gx))`—precisely the argument of §§4 and 5. -/
theorem consequent_returns : ReturnsToHume Q (Q.projection fun w c => w.T c ∧ w.G c) :=
  (subsumed_or_same Q .none .inside (P := State.E) (fun _ _ => iff_of_eq (true_and _).symm) fun _ _ _ => .rfl).subsumed (.inr rfl)

/-- **Direct restriction by the antecedent**: the case where the pruned tree is `∀x((Tx ∧ Ex) → Gx)`. It yields the same scope without relying on C3, and the same conclusions follow. -/
theorem antecedent_returns : ReturnsToHume Q (Q.projectionOf (fun w c => w.T c ∧ w.E c) State.G) :=
  (subsumed_or_same Q .inside .none (fun _ _ => .rfl) fun _ _ _ => iff_of_eq (true_and _).symm).subsumed (.inl rfl)
end General

/-! ## Σ⁺ Emerges from the Positive Instances of C2

Σ⁺ collects what is established (or not established) of every positive instance (§3.3.3). Without positive instances (C2), there is no basis for pruning.
The theorems below first show that the Σ⁺ used for pruning emerges from the positive instances of the projection setting, and then prune under the same Σ⁺. -/

/-- **Reformulation of Premise 2**: 'every positive instance of green is also a positive instance of the gruesome predicate' is equivalent to 'every positive instance of green is established to lie inside the boundary',
since green and blue are incompatible (Premise 3). This holds regardless of what is conjoined with blue (`N`): taking `N` to be 'lies outside the boundary' gives grue and grue₂,
and taking it to be 'exists on a day other than Monday' gives GrueMon. -/
theorem same_evidence_iff (S : Scene C) (N : State C → C → Prop) :
    (∀ c, S.Positive State.G c → S.Positive (fun w c => (w.T c ∧ w.G c) ∨ (N w c ∧ w.B c)) c) ↔
      ∀ c, S.Positive State.G c → Settled S.known fun w => w.T c :=
  forall_congr' fun c => imp_congr_right fun hc =>
    ⟨fun h w hw => (h w hw).2.elim (·.1) fun hb => absurd ⟨(hc w hw).2, hb.2⟩ (w.incompatible c),
     fun h w hw => ⟨(hc w hw).1, .inl ⟨h w hw, (hc w hw).2⟩⟩⟩

section Sigma
variable {A : Type}

/-- **Σ⁺ emerges from the positive instances of C2** (§§3.2.1, 3.3.3). `φ` is the antecedent content, `ψ` the consequent content, and `I w` the reading of symbols in situation `w`.
The positive instances are the positive instances of green, which are also positive instances of the formula under analysis `∀x(φ → ψ)`: the positive-instance content `φ ∧ ψ` is established. -/
structure FromPositives (S : Scene C) (I : State C → A → C → Prop) (𝒜 : Ctx A) (Sig : List (Row A)) (φ ψ : DNF A) : Prop where
  /-- There is a positive instance (C2). -/
  positive : ∃ c, S.Positive State.G c
  /-- For every positive instance, the totality of what is determined forms a positive-instance situation in which the positive-instance content is established and every row of Σ⁺ is satisfied. -/
  confirmed : ∀ c, S.Positive State.G c → ∃ s : Situation 𝒜,
    (∀ P, s.Est P ↔ Settled S.known fun w => P (valOf (I w) c)) ∧
      (s.Est fun v => φ.holds v ∧ ψ.holds v) ∧ s.Satisfies Sig

variable {I : State C → A → C → Prop} {𝒜 : Ctx A} {φ ψ : DNF A} {Sig : List (Row A)}

/-- Provided green satisfies C1–C3 (Premise 1), both the positive-instance content (`content`) and the rows of Σ⁺ (`confirmed`, `unconfirmed`) need only be checked on the positive instances of green. -/
theorem Scene.fromPositives {S : Scene C} (green : S.Projected State.G) (background : ∀ w c, 𝒜 (valOf (I w) c))
    (content : ∀ c, S.Positive State.G c → Settled S.known fun w => φ.holds (valOf (I w) c) ∧ ψ.holds (valOf (I w) c))
    (confirmed : ∀ Z, Row.est Z ∈ Sig → ∀ c, S.Positive State.G c → Settled S.known fun w => Z (valOf (I w) c))
    (unconfirmed : ∀ Z, Row.notEst Z ∈ Sig → ∀ c, S.Positive State.G c → ¬ Settled S.known fun w => Z (valOf (I w) c)) :
    FromPositives S I 𝒜 Sig φ ψ where
  positive := green.C2
  confirmed c hc :=
    have ne : ∃ w, S.known w := Classical.byContradiction fun h => green.C3 ⟨c, fun w hw => absurd ⟨w, hw⟩ h⟩
    let ⟨s, h⟩ := settled_situation ne (background · c)
    ⟨s, h, (h _).mpr (content c hc), fun r hr => match r with
      | .est Z => (h Z).mpr (confirmed Z hr c hc)
      | .notEst Z => fun hZ => unconfirmed Z hr c hc ((h Z).mp hZ)⟩

/-- Because there is a positive instance from C2, the positive-instance content is observed (Part 4, 4.7 `Observed`). -/
theorem FromPositives.observed {S : Scene C} (p : FromPositives S I 𝒜 Sig φ ψ) : Observed 𝒜 Sig φ ψ :=
  let ⟨c, hc⟩ := p.positive
  let ⟨s, _, h, hs⟩ := p.confirmed c hc
  ⟨s, hs, h⟩

/-- **Σ⁺ = {Tx⁺} emerges from the positive instances**, where `q` is the symbol representing boundary T. -/
theorem Question.fromPositives (Q : Question C) {q : A} (background : ∀ w c, 𝒜 (valOf (I w) c)) (boundary : ∀ w c, I w q c ↔ w.T c)
    (content : ∀ w c, w.E c → w.T c → w.G c → φ.holds (valOf (I w) c) ∧ ψ.holds (valOf (I w) c)) :
    FromPositives Q.toScene I 𝒜 [.est fun v => v q = true] φ ψ :=
  Q.toScene.fromPositives Q.projected background (fun c hc w hw => content w c (hc w hw).1 (Q.inside hc w hw) (hc w hw).2)
    (fun Z hZ c hc w hw => by cases List.mem_singleton.mp hZ; exact valOf_pos.mpr ((boundary w c).mpr (Q.inside hc w hw)))
    fun Z hZ => by cases List.mem_singleton.mp hZ
end Sigma

/-! ## General Theorem for Subsequent Discussions (Opening Sentence of §7)

Rather than assuming the result of pruning, we start from the output of executing procedure F1–F5 (Part 2(g) `Run`). The formula under analysis may be arbitrarily compound. -/

section AnyVariant
variable {A : Type} {𝒜 : Ctx A} {Sig : List (Row A)} {φ ψ : DNF A} {P N : Val A → Prop} {V : Case A → Case A → Prop} {a : Case A}
  {I : State C → A → C → Prop} {l₁ l₂ : Limit}

/-- **Reading of symbols (general case)**: the surviving branch's antecedent cell `a` represents 'emerald satisfying `l₁`' and the surviving consequent `P` represents 'green satisfying `l₂`'.
Nothing is required of the reading of the added part `N`, since no prediction concerning `N` survives pruning. -/
structure ReadsBranch (Q : Question C) (l₁ l₂ : Limit) (𝒜 : Ctx A) (Sig : List (Row A)) (ψ : DNF A)
    (P : Val A → Prop) (a : Case A) (I : State C → A → C → Prop) : Prop where
  /-- 𝒜 is analytically true. -/
  background : ∀ w c, 𝒜 (valOf (I w) c)
  /-- The 'established' rows of Σ⁺ are determined to hold of every positive instance of green. -/
  confirmed : ∀ Z, Row.est Z ∈ Sig → ∀ c, Q.Positive State.G c → Settled Q.known fun w => Z (valOf (I w) c)
  /-- The 'not established' rows of Σ⁺ are not determined to hold of any positive instance of green. -/
  unconfirmed : ∀ Z, Row.notEst Z ∈ Sig → ∀ c, Q.Positive State.G c → ¬ Settled Q.known fun w => Z (valOf (I w) c)
  /-- Antecedent cell `a` represents 'emerald satisfying `l₁`'. -/
  antecedent : ∀ w c, a.holds (valOf (I w) c) ↔ l₁.holds w c ∧ w.E c
  /-- The surviving consequent `P` represents, for such emeralds, 'green satisfying `l₂`'. -/
  remaining : ∀ w c, l₁.holds w c → w.E c → (P (valOf (I w) c) ↔ l₂.holds w c ∧ w.G c)
  /-- Any green emerald satisfying the restrictions agrees on the vocabulary written in the consequent with some case `u` conforming to both the consequent content and the setup (`u` may be that emerald's own case). -/
  fits : ∀ w c, l₁.holds w c → w.E c → l₂.holds w c → w.G c →
    ∃ u, 𝒜 u ∧ a.holds u ∧ ψ.holds u ∧ RowsHold Sig u ∧ ∀ e, e ∈ ψ → ∀ l, l ∈ e → l.holds u → l.holds (valOf (I w) c)

/-- **General theorem for subsequent discussions** (§§3.3.3, 7). If the consequent content splits into a surviving `P` and an `N` whose non-establishment belongs to the setup (Part 4, 4.8 `Splits`), then however the formula under analysis is written
and in whatever order F1–F5 are executed:
* That Σ⁺ emerges from the positive instances of C2 (whether pruning proceeds by establishment or by non-establishment).
* The surviving branch also has a positive instance (C2 in the sense of §3.2.2).
* The projection of the surviving branch is either subsumed under the projection of green as a projection of green whose projective class is restricted (directly by `l₁` in the antecedent, or via C3 by `l₂` in the consequent),
  or coincides with it. When subsumed, what remains is Hume's question of whether green may be extended outside the boundary.

Branch `a` is one of the surviving branches. When the antecedent contains a gruesome predicate, every surviving antecedent cell entails lying inside the boundary (Part 4, 4.8 `gruesome_antecedent`),
so a restriction falls on the antecedent. `undecided` states that the antecedent alone does not settle the consequent content.

The variants of §7 follow from this theorem (see 'Individual Variants' below); only abduction in the consequent is treated separately, since D may be arbitrary. -/
theorem variant_returns (Q : Question C) (s : Splits 𝒜 (fun v => 𝒜 v ∧ φ.holds v) Sig ψ P N)
    (r : ReadsBranch Q l₁ l₂ 𝒜 Sig ψ P a I) (undecided : ∃ v, 𝒜 v ∧ a.holds v ∧ ¬ ψ.holds v)
    (h : Run 𝒜 Sig φ ψ V) (ha : ∃ d, V a d) :
    FromPositives Q.toScene I 𝒜 Sig φ ψ ∧ HasPositiveOf Q.toScene I V a ∧ SubsumedOrSame Q l₁ l₂ (branchOf Q.toScene I V a) := by
  -- The consequent of the surviving branch becomes 'green satisfying l₂'
  have key : ∀ w c, a.holds (valOf (I w) c) → ((∃ d, V a d ∧ d.holds (valOf (I w) c)) ↔ l₂.holds w c ∧ w.G c) := fun w c hh => by
    have ⟨q₁, hE⟩ := (r.antecedent w c).mp hh
    refine ⟨fun ⟨d, hV, hd⟩ => (r.remaining w c q₁ hE).mp (consequent_pruned s h hV _ (r.background w c) hh hd), fun ⟨q₂, hg⟩ => ?_⟩
    obtain ⟨u, hu, hau, hψ, hr, same⟩ := r.fits w c q₁ hE q₂ hg
    exact consequent_kept h ha undecided hu hau hψ hr same
  -- The antecedent cell of the surviving branch entails the original antecedent content
  have ante : ∀ v, 𝒜 v → a.holds v → φ.holds v := fun v hv hh => by
    obtain ⟨⟨_, _, _, _, _, _, hA, _, _, hiff⟩, d, hd⟩ := And.intro h ha
    exact phase_sound hA ((hiff a d).mp hd).1 hv hh
  refine ⟨Q.toScene.fromPositives Q.projected r.background (fun c hc w hw => ?_) r.confirmed r.unconfirmed,
    Q.projected.C2.imp fun c hc w hw => ?_, subsumed_or_same Q l₁ l₂ r.antecedent key⟩
  · have q₁ := l₁.of_positive Q hc w hw
    obtain ⟨u, _, _, ⟨e, he, hh⟩, _, same⟩ := r.fits w c q₁ (hc w hw).1 (l₂.of_positive Q hc w hw) (hc w hw).2
    exact ⟨ante _ (r.background w c) ((r.antecedent w c).mpr ⟨q₁, (hc w hw).1⟩), e, he, fun l hl => same e he l hl (hh l hl)⟩
  · have hh := (r.antecedent w c).mpr ⟨l₁.of_positive Q hc w hw, (hc w hw).1⟩
    exact ⟨hh, (key w c hh).mpr ⟨l₂.of_positive Q hc w hw, (hc w hw).2⟩⟩

/-! ### When the Consequent Is Gruesome -/

/-- **Reading of symbols**: the reading `I w` of atomic predicates in situation `w` matches the projection setting. `l₁` is the restriction on the antecedent (`none` when the antecedent is not gruesome).
Nothing is required of the reading of the rival predicate `Y`, since no prediction concerning `Y` survives pruning. -/
structure ReadsAs (l₁ : Limit) (𝒜 : Ctx A) (q : A) (X : Val A → Prop) (a : Case A) (I : State C → A → C → Prop) : Prop where
  /-- 𝒜 is analytically true. -/
  background : ∀ w c, 𝒜 (valOf (I w) c)
  /-- Symbol `q` represents lying inside the boundary. -/
  boundary : ∀ w c, I w q c ↔ w.T c
  /-- `X` represents the mentioned property (green). -/
  referent : ∀ w c, X (valOf (I w) c) ↔ w.G c
  /-- The branch's antecedent cell `a` represents 'emerald satisfying `l₁`'. -/
  antecedent : ∀ w c, a.holds (valOf (I w) c) ↔ l₁.holds w c ∧ w.E c

/-- **General theorem from pruning to reduction** (§§2.2, 4, 5, 7). If the consequent content has the form `(T ∧ X) ∨ (¬T ∧ Y)` (with X and Y arbitrarily compound and Y any predicate incompatible with X),
then under Σ⁺ = {T⁺} and in whatever order F1–F5 are executed:
* That Σ⁺ emerges from the positive instances of C2.
* The surviving branch also has a positive instance (C2 in the sense of §3.2.2).
* The projection of the surviving branch is the projection of green with its projective class restricted to the inside of the boundary, and the remaining question is Hume's question of whether green may be extended outside the boundary.

The condition 'the antecedent alone does not settle the consequent content' in clause 2 of `gruesome_in_general` is not an assumption here: any positive instance from C2 lies inside the boundary, and repainting its colour
causes it to fail the consequent content.

This theorem is the consequent-restricted case of `variant_returns` above. -/
theorem gruesome_returns [DecidableEq A] {q : A} {X Y : Val A → Prop} (Q : Question C) (g : GruesomeForm 𝒜 q X Y ψ) (r : ReadsAs l₁ 𝒜 q X a I) :
    let Sig : List (Row A) := [.est fun v => v q = true]
    Run 𝒜 Sig φ ψ V → (∃ d, V a d) →
      FromPositives Q.toScene I 𝒜 Sig φ ψ ∧ HasPositiveOf Q.toScene I V a ∧ ReturnsToHume Q (branchOf Q.toScene I V a) := by
  intro Sig h ha
  have inside : ∀ {w c}, w.T c → valOf (I w) c q = true := fun ht => valOf_pos.mpr ((r.boundary _ _).mpr ht)
  obtain ⟨p, q', e⟩ := variant_returns (l₁ := l₁) (l₂ := .inside) Q (g.splits (.head _)) (a := a) (I := I)
    { background := r.background
      confirmed := fun Z hZ c hc w hw => by cases List.mem_singleton.mp hZ; exact inside (Q.inside hc w hw)
      unconfirmed := fun Z hZ => by cases List.mem_singleton.mp hZ
      antecedent := r.antecedent
      remaining := fun w c _ _ => and_congr (valOf_pos.trans (r.boundary w c)) (r.referent w c)
      fits := fun w c h₁ hE ht hg => ⟨_, r.background w c, (r.antecedent w c).mpr ⟨h₁, hE⟩,
        (g.form _ (r.background w c)).mpr (.inl ⟨inside ht, (r.referent w c).mpr hg⟩), rowsHold_boundary (inside ht), fun _ _ _ _ h' => h'⟩ }
    (by
      -- Repaint the colour of a positive instance of green to something neither green nor blue
      obtain ⟨c, hc⟩ := Q.projected.C2
      obtain ⟨w, hw⟩ := Q.known_nonempty
      let v := w.paint c False False (·.1)
      have o : w.OnlyColour v c := State.paint_only
      refine ⟨valOf (I v) c, r.background v c, (r.antecedent v c).mpr ⟨(l₁.colourless o).mpr (l₁.of_positive Q hc w hw), (hc w hw).1⟩, fun hh => ?_⟩
      rcases (g.form _ (r.background v c)).mp hh with h' | h'
      · exact State.paint_colours.1.mp ((r.referent v c).mp h'.2)
      · exact absurd ((inside (w := v) (c := c) (Q.inside hc w hw)).symm.trans h'.1) (by decide)) h ha
  exact ⟨p, q', e.subsumed (.inr rfl)⟩
end AnyVariant

/-! ### Weakening in Bad Faith (§§3.3.3, 7.2) -/

section Weakening
variable {A : Type}

/-- **Weakening in bad faith coincides with the original projection** (§3.3.3; opening sentence of §7). Suppose the original projection `∀x(φ₀ → ψ₀)` has a positive instance in the projection setting (`original`, C2).
Even if a property whose non-establishment belongs to the setup is added to form `∀x(φ → ψ)` (`Malicious`), the pruned tree still has a positive instance and its projection is identical to the original projection.
Both the original content and the added property may be arbitrarily compound.

All that is used is the trigger condition and the fact that the original content is observed; the latter follows from the positive instance of C2 (`FromPositives.observed`). No premise about a boundary is required. -/
theorem weakening_coincides {𝒜 : Ctx A} {Sig : List (Row A)} {φ₀ ψ₀ φ ψ : DNF A} {V₀ V : Case A → Case A → Prop} {a d : Case A}
    (S : Scene C) {I : State C → A → C → Prop} (original : FromPositives S I 𝒜 Sig φ₀ ψ₀) (m : Malicious 𝒜 Sig φ₀ ψ₀ φ ψ)
    (one : OneBranch 𝒜 φ₀ ψ₀ a d) (says : Says 𝒜 φ ψ a) (h₀ : Run 𝒜 Sig φ₀ ψ₀ V₀) (h : Run 𝒜 Sig φ ψ V) :
    FromPositives S I 𝒜 Sig φ ψ ∧ HasPositiveOf S I V a ∧ branchOf S I V a = branchOf S I V₀ a := by
  obtain ⟨same, kept⟩ := (weakening_in_general m h₀ h).2 original.observed a d one says
  refine ⟨⟨original.positive, fun x hx => ?_⟩, ?_, by rw [branchOf, branchOf, same]⟩
  · obtain ⟨s, h₁, h₂, h₃⟩ := original.confirmed x hx
    exact ⟨s, h₁, fun v hv => ⟨(m.weaker v (s.analytic v hv)).1 (h₂ v hv).1, (m.weaker v (s.analytic v hv)).2 (h₂ v hv).2⟩, h₃⟩
  · obtain ⟨x, hx⟩ := original.positive
    obtain ⟨s, h₁, h₂, _⟩ := original.confirmed x hx
    obtain ⟨As₀, Cs₀, st₀, _⟩ := run_iff_standing.mp h₀
    have says₀ : Says 𝒜 φ₀ ψ₀ a :=
      ⟨says.1.imp fun v hv => ⟨hv.1, fun h' => hv.2 ((m.weaker v hv.1).1 h')⟩,
        says.2.imp fun v hv => ⟨hv.1, hv.2.1, fun h' => hv.2.2 ((m.weaker v hv.1).2 h')⟩⟩
    exact ⟨x, fun w hw => have ⟨ha, hc⟩ := (h₁ _).mp (fun v hv => (one.covers says₀ st₀ (s.analytic v hv) (h₂ v hv).1 (h₂ v hv).2).2) w hw
      ⟨ha, d, kept, hc⟩⟩
end Weakening

/-! ## Individual Variants

The pruning calculations are in Part 6 (6.5). Here we show that, in whatever order procedure F1–F5 is executed, two things hold. Each theorem begins by specifying the formula under analysis `φ`, `ψ`, `𝒜`, `Σ⁺` (`Sig`), and the symbol reading `I`.
1. The pruned tree is uniquely the one stated; the Σ⁺ used for pruning emerges from the positive instances of C2, and the pruned tree also has a positive instance (`PrunedTo`).
2. Read as a projection, it satisfies the conclusions of §7: either it is subsumed under the projection of the mentioned predicate leaving Hume's question (`ReturnsToHume`), or it coincides with the projection of the mentioned predicate (`Coincides`).

`R` (rose, an arbitrary property D, etc.) may be any property whatsoever in each situation, since no prediction concerning `R` remains after pruning. -/

/-- **The pruned tree is `∀x(a → d)`**, where `V` is the result of running procedure F1–F5 on `∀x(φ → ψ)` under `𝒜` and `Σ⁺` (`Sig`). -/
structure PrunedTo {A : Type} (S : Scene C) (I : State C → A → C → Prop) (𝒜 : Ctx A) (Sig : List (Row A)) (φ ψ : DNF A)
    (V : Case A → Case A → Prop) (a d : Case A) : Prop where
  /-- The Σ⁺ used for pruning emerges from the positive instances of C2. -/
  sigma : FromPositives S I 𝒜 Sig φ ψ
  /-- The sole surviving cell pair is the pair of antecedent cell `a` and consequent cell `d`. -/
  tree : ∀ a' d', V a' d' ↔ a' = a ∧ d' = d
  /-- The pruned tree has a positive instance (C2 in the sense of §3.2.2). -/
  positive : HasPositiveOf S I V a

section Each
open V

/-- Symbol reading. `E` and `T` are the antecedent content and the boundary. Since the symbols for the mentioned predicate and its incompatible rival vary by variant, they are passed as `X` and `Y`; `R` is the reading of symbol `R`. -/
def roles (X Y R : State C → C → Prop) (w : State C) : V → C → Prop
  | .E => w.E | .T => w.T | .G => X w | .B => Y w | .R => R w

/-- Under symbol reading `I`, the two incompatible properties `g` and `b` satisfy `𝒜` (`excl`). -/
theorem excl_valOf {A : Type} {I : A → C → Prop} {g b : A} {c : C} (h : ¬ (I g c ∧ I b c)) :
    excl (valOf I c g) (valOf I c b) = true := by
  by_cases hg : I g c <;> by_cases hb : I b c <;> simp_all [excl, valOf]

theorem toCase_holds {A : Type} {l : CaseL A} {v : Val A} : (toCase l).holds v ↔ ∀ m ∈ l, m.holds v := Iff.rfl

/-- Proof helper: the case where the consequent is simply the mentioned predicate (a single symbol `g`). This covers emerose₁, emerose₂, Operald, and abduction in the antecedent,
corresponding to the case of `variant_returns` with no restriction on the consequent. -/
theorem plain_consequent (Q : Question C) {X Y R : State C → C → Prop} {φ : DNFL V} {g : V} {l : CaseL V} (l₁ : Limit)
    (green : ∀ w c, roles X Y R w g c ↔ w.G c)
    (cell : ∀ w c, (toCase l).holds (valOf (roles X Y R w) c) ↔ l₁.holds w c ∧ w.E c)
    (inner : ∀ v : Val V, (toCase l).holds v → (toCase l).holds fun s => s = .T || v s)
    (undecided : ∃ v : Val V, (toCase l).holds v ∧ ¬ v g = true)
    (e : (analyzeCells (fun _ => true) [.est (· .T)] φ [[pos g]]).map (fun b => (b.ante.lits, b.cons.map (·.lits))) = [(l, [[pos g]])])
    {V' : Case V → Case V → Prop} (h : Run (CtxB.toCtx fun _ => true) ([RowB.est (· .T)].map RowB.toRow) (toDNF φ) (toDNF [[pos g]]) V') :
    PrunedTo Q.toScene (roles X Y R) (CtxB.toCtx fun _ => true) ([RowB.est (· .T)].map RowB.toRow) (toDNF φ) (toDNF [[pos g]]) V'
        (toCase l) (toCase [pos g]) ∧
      SubsumedOrSame Q l₁ .none (branchOf Q.toScene (roles X Y R) V' (toCase l)) := by
  have word : ∀ v : Val V, (toDNF [[pos g]]).holds v ↔ v g = true := fun v => by simp [toDNF_holds, Lit.holds]
  have green' : ∀ w c, (toDNF [[pos g]]).holds (valOf (roles X Y R w) c) ↔ w.G c := fun w c => (word _).trans (valOf_pos.trans (green w c))
  obtain ⟨p, q, r⟩ := variant_returns (𝒜 := CtxB.toCtx fun _ => true) (l₁ := l₁) (l₂ := .none) Q .untouched (I := roles X Y R)
    { background := fun _ _ => rfl
      confirmed := fun Z hZ c hc w hw => by cases List.mem_singleton.mp hZ; exact (valOf_pos (a := V.T)).mpr (Q.inside hc w hw)
      unconfirmed := fun Z hZ => by cases List.mem_singleton.mp hZ
      antecedent := cell
      remaining := fun w c _ _ => (green' w c).trans (iff_of_eq (true_and _).symm)
      -- Even an emerald outside the boundary is indistinguishable from one inside with respect to the sole vocabulary item (green) written in the consequent
      fits := fun w c h₁ hE _ hg => ⟨fun s => s = .T || valOf (roles X Y R w) c s, rfl, inner _ ((cell w c).mpr ⟨h₁, hE⟩),
        (word _).mpr (by simp [(word _).mp ((green' w c).mpr hg)]), rowsHold_boundary (by simp), fun m hm k hk _ => by
          obtain ⟨m, hm, rfl⟩ := hm
          cases List.mem_singleton.mp hm
          cases List.mem_singleton.mp hk
          exact (word _).mp ((green' w c).mpr hg)⟩ }
    (undecided.imp fun v hv => ⟨rfl, hv.1, mt (word v).mp hv.2⟩) h ⟨_, (h.one_pair e _ _).mpr ⟨rfl, rfl⟩⟩
  exact ⟨⟨p, h.one_pair e, q⟩, r⟩

/-! ### emerose, emerose₁, emerose₂, Operald (§7) -/

/-- §7 **emerose**: the pruned tree is `∀x((Tx ∧ Ex) → Gx)`, and the projective class is restricted directly by the antecedent to the inside of the boundary. -/
theorem emerose_returns (Q : Question C) (R : State C → C → Prop) {V' : Case V → Case V → Prop} :
    let φ : DNFL V := [[pos T, pos E], [neg T, pos V.R]]
    let ψ : DNFL V := [[pos T, pos G], [neg T, pos B]]
    let 𝒜 : CtxB V := fun v => excl (v G) (v B)
    let Sig : List (RowB V) := [.est (· T)]
    let I := roles State.G State.B R
    Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V' →
      PrunedTo Q.toScene I 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V' (toCase [pos T, pos E]) (toCase [pos G]) ∧
        ReturnsToHume Q (branchOf Q.toScene I V' (toCase [pos T, pos E])) := by
  intro φ ψ 𝒜 Sig I h
  have pair := h.one_pair (l := [pos T, pos E]) (m := [pos G]) (by decide)
  obtain ⟨p, q, r⟩ := gruesome_returns (l₁ := .inside) (q := T) (X := fun v => v G = true) (Y := fun v => v B = true) Q
    (a := toCase [pos T, pos E]) (I := I)
    ⟨fun v _ => by simp [ψ, toDNF_holds, Lit.holds], fun v hv _ ⟨h₁, h₂⟩ => by simp [𝒜, CtxB.toCtx, excl, flipAt] at hv h₁ h₂; simp_all,
      fun v hv => by simpa [𝒜, CtxB.toCtx, excl, flipAt] using hv⟩
    ⟨fun w c => excl_valOf (w.incompatible c), fun _ _ => .rfl, fun _ _ => valOf_pos (a := G),
      fun w c => by rw [toCase_holds]; simp [valOf_pos, I, roles, Limit.holds]⟩ h ⟨_, (pair _ _).mpr ⟨rfl, rfl⟩⟩
  exact ⟨⟨p, pair, q⟩, r⟩

/-- §7 **emerose₁**: the pruned tree is likewise `∀x((Tx ∧ Ex) → Gx)`. -/
theorem emerose₁_returns (Q : Question C) (R : State C → C → Prop) {V' : Case V → Case V → Prop} :
    let φ : DNFL V := [[pos T, pos E], [neg T, pos V.R]]
    let ψ : DNFL V := [[pos G]]
    let 𝒜 : CtxB V := fun _ => true
    let Sig : List (RowB V) := [.est (· T)]
    let I := roles State.G State.B R
    Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V' →
      PrunedTo Q.toScene I 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V' (toCase [pos T, pos E]) (toCase [pos G]) ∧
        ReturnsToHume Q (branchOf Q.toScene I V' (toCase [pos T, pos E])) := fun h =>
  have ⟨p, r⟩ := plain_consequent Q .inside (fun _ _ => .rfl)
    (fun w c => by rw [toCase_holds]; simp [valOf_pos, roles, Limit.holds]) (fun v hv => by simp_all [toCase_holds, Lit.holds])
    ⟨fun s => s = .T || s = .E, by simp [toCase_holds, Lit.holds], by decide⟩ (by decide) h
  ⟨p, r.subsumed (.inl rfl)⟩

/-- §7 **emerose₂**: the pruned tree is `∀x(Ex → Gx)`, coinciding with the projection of the mentioned predicate. No prediction concerning roses survives. -/
theorem emerose₂_coincides (Q : Question C) (R : State C → C → Prop) {V' : Case V → Case V → Prop} :
    let φ : DNFL V := [[pos E], [neg T, pos V.R]]
    let ψ : DNFL V := [[pos G]]
    let 𝒜 : CtxB V := fun _ => true
    let Sig : List (RowB V) := [.est (· T)]
    let I := roles State.G State.B R
    Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V' →
      PrunedTo Q.toScene I 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V' (toCase [pos E]) (toCase [pos G]) ∧
        Coincides Q (branchOf Q.toScene I V' (toCase [pos E])) := fun h =>
  have ⟨p, r⟩ := plain_consequent Q .none (fun _ _ => .rfl)
    (fun w c => by rw [toCase_holds]; simp [valOf_pos, roles, Limit.holds]) (fun v hv => by simp_all [toCase_holds, Lit.holds])
    ⟨fun s => s = .E, by simp [toCase_holds, Lit.holds], by decide⟩ (by decide) h
  ⟨p, r.same rfl rfl⟩

/-- §7 **Operald**: coincides with the projection of the mentioned predicate (all opals are blue). Because green is read as the mentioned predicate 'blue', the symbol representing it is `B`. -/
theorem operald_coincides (Q : Question C) (R : State C → C → Prop) {V' : Case V → Case V → Prop} :
    let φ : DNFL V := [[pos E], [neg T, pos V.R]]
    let ψ : DNFL V := [[pos B]]
    let 𝒜 : CtxB V := fun _ => true
    let Sig : List (RowB V) := [.est (· T)]
    let I := roles State.B State.G R
    Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V' →
      PrunedTo Q.toScene I 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V' (toCase [pos E]) (toCase [pos B]) ∧
        Coincides Q (branchOf Q.toScene I V' (toCase [pos E])) := fun h =>
  have ⟨p, r⟩ := plain_consequent Q .none (fun _ _ => .rfl)
    (fun w c => by rw [toCase_holds]; simp [valOf_pos, roles, Limit.holds]) (fun v hv => by simp_all [toCase_holds, Lit.holds])
    ⟨fun s => s = .E, by simp [toCase_holds, Lit.holds], by decide⟩ (by decide) h
  ⟨p, r.same rfl rfl⟩

/-! ### Example of Weakening in Bad Faith (§3.3.3) -/

/-- **Weakening in bad faith** of §3.3.3: adding a property Z (such as 'is a spaceship part') as a disjunct to the consequent of 'all emeralds are green'. Of Z we assume only
that the positive instances of green are not established to have it. Then the pruned tree is `∀x(Ex → Gx)`, and its projection is the original projection of green itself:
no arbitrary prediction induced by Z survives, nor is the original projection narrowed. Symbol `R` is read as Z.
Because no premise about a boundary is used, Z may be a predicate unrelated to colour (such as `State.T`). -/
theorem weakening_is_instance (S : Scene C) (green : S.Projected State.G) (Z : State C → C → Prop)
    (unconfirmed : ∀ c, S.Positive State.G c → ¬ Settled S.known fun w => Z w c) {V' : Case V → Case V → Prop} :
    let φ : DNFL V := [[pos E]]
    let ψ : DNFL V := [[pos G], [pos V.R]]
    let 𝒜 : CtxB V := fun _ => true
    let Sig : List (RowB V) := [.notEst (· V.R)]
    let I := roles State.G State.B Z
    Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V' →
      PrunedTo S I 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V' (toCase [pos E]) (toCase [pos G]) ∧
        branchOf S I V' (toCase [pos E]) = S.projection State.G := by
  intro φ ψ 𝒜 Sig I h
  obtain ⟨V₀, h₀⟩ : ∃ V₀, Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF [[pos G]]) V₀ := ⟨_, analyze_correct _ _ _ _⟩
  have pair₀ := h₀.one_pair (l := [pos E]) (m := [pos G]) (by decide)
  have original : FromPositives S I 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF [[pos G]]) :=
    S.fromPositives green (fun _ _ => rfl) (fun c hc w hw => by simp [φ, toDNF_holds, valOf_pos, I, roles, hc w hw])
      (fun Z hZ => by cases List.mem_singleton.mp hZ)
      fun Z' hZ c hc h' => by cases List.mem_singleton.mp hZ; exact unconfirmed c hc fun w hw => (valOf_pos (a := V.R)).mp (h' w hw)
  obtain ⟨p, q, e⟩ := weakening_coincides S original (maliciousB_iff.mp (by decide))
    (OneBranch.computed (l := [pos E]) (m := [pos G]) (by decide) (by decide))
    ⟨⟨fun _ => false, rfl, by simp [φ, toDNF_holds, Lit.holds]⟩,
      ⟨fun s => s = .E, rfl, by simp [toCase_holds, Lit.holds], by simp [ψ, toDNF_holds, Lit.holds]⟩⟩ h₀ h
  refine ⟨⟨p, h.one_pair (by decide), q⟩, e.trans (funext fun w => ?_)⟩
  have hE : ∀ w c, (toCase [pos E]).holds (valOf (I w) c) = w.E c := fun w c => propext (by rw [toCase_holds]; simp [valOf_pos, I, roles])
  have hG : ∀ w c, (∃ d, V₀ (toCase [pos E]) d ∧ d.holds (valOf (I w) c)) = w.G c := fun w c => propext
    ⟨fun ⟨d, hd, hh⟩ => by cases ((pair₀ _ _).mp hd).2; exact (valOf_pos (a := G)).mp (hh _ (.head _)),
     fun hg => ⟨_, (pair₀ _ _).mpr ⟨rfl, rfl⟩, fun l hl => by cases List.mem_singleton.mp hl; exact (valOf_pos (a := G)).mpr hg⟩⟩
  simp only [branchOf, hE, hG]
  rfl
end Each

/-! ## grue₂ (§7.1)

The formula under analysis for grue₂ is the same as that of §4, with boundary T read as 'is in the sample'. Accordingly, the main theorem `argument` applies directly.
That the establishment of 'is in the sample' belongs to the setup is precisely Premise 2 (`same_evidence_iff`). -/

/-- §7.1 **grue₂**: the pruned tree is `∀x(Ex → (Tx ∧ Gx))`, and the projective class is restricted not by a time point but by the sample boundary.
Reading T as 'is in the sample' yields grue₂; reading it as 'is examined before t' yields the grue of §4. Both are instances of `gruesome_returns`. -/
theorem grue₂_returns (Q : Question C) {V' : Case Sym → Case Sym → Prop} :
    let I := State.interp .GB
    Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF ante) (toDNF cons) V' →
      PrunedTo Q.toScene I 𝒜.toCtx (Sig.map RowB.toRow) (toDNF ante) (toDNF cons) V' (toCase [pos .E]) (toCase [pos .T, pos .fst]) ∧
        ReturnsToHume Q (branchOf Q.toScene I V' (toCase [pos .E])) := by
  intro I h
  obtain ⟨p, q, r⟩ := gruesome_returns (l₁ := .none) (q := Sym.T) (X := fun v => v Sym.fst = true) (Y := fun v => v Sym.snd = true) Q
    (a := toCase [pos Sym.E]) (I := I)
    ⟨fun v _ => by simp [Grue.cons, toDNF_holds, Lit.holds], fun v hv _ ⟨h₁, h₂⟩ => by simp [CtxB.toCtx, 𝒜, flipAt] at hv h₁ h₂; simp_all,
      fun v hv => by simpa [CtxB.toCtx, 𝒜, flipAt] using hv⟩
    ⟨fun w c => w.background .GB c, fun _ _ => .rfl, fun _ _ => valOf_pos (a := Sym.fst),
      fun w c => by rw [toCase_holds]; simp [valOf_pos, I, reading, Limit.holds]⟩ h ⟨_, (grue_run h _ _).mpr ⟨rfl, rfl⟩⟩
  exact ⟨⟨p, grue_run h, q⟩, r⟩

/-- Situation `w` with only its boundary replaced by extension `L`. -/
def State.withBoundary (w : State C) (L : C → Prop) : State C := { w with T := L }

/-- The projection setting with only its boundary replaced by extension `L`. -/
def Scene.withBoundary (S : Scene C) (L : C → Prop) : Scene C := ⟨fun s => ∃ w, S.known w ∧ s = w.withBoundary L, S.actual.withBoundary L⟩

section Extension
variable (S : Scene C) (Q : Question C) (L : C → Prop) {c : C}

theorem Scene.settled_withBoundary {P : State C → Prop} :
    Settled (S.withBoundary L).known P ↔ Settled S.known fun w => P (w.withBoundary L) :=
  ⟨fun h w hw => h _ ⟨w, hw, rfl⟩, fun h _ ⟨w, hw, e⟩ => e ▸ h w hw⟩

/-- Replacing the boundary leaves unchanged the positive and negative instances of green, and the instances whose colour is unsettled. -/
theorem Scene.colours_withBoundary : ((S.withBoundary L).Positive State.G c ↔ S.Positive State.G c) ∧
    ((S.withBoundary L).Negative State.G c ↔ S.Negative State.G c) ∧ ((S.withBoundary L).Open c ↔ S.Open c) :=
  ⟨S.settled_withBoundary L, S.settled_withBoundary L,
    and_congr (not_congr (S.settled_withBoundary L)) (not_congr (S.settled_withBoundary L))⟩

/-- **Setting with only the boundary replaced by extension `L`**: provided the sample (positive instances of green) is wholly contained in `L` (`sampled`), Premises 1–4 continue to hold. -/
def Question.atBoundary (sampled : ∀ c, Q.Positive State.G c → L c) : Question C where
  toScene := Q.toScene.withBoundary L
  projected :=
    ⟨Q.projected.C1.imp fun _ hc => ⟨hc.1, mt (Q.colours_withBoundary L).1.mp hc.2.1, mt (Q.colours_withBoundary L).2.1.mp hc.2.2⟩,
      Q.projected.C2.imp fun _ => (Q.colours_withBoundary L).1.mpr, fun h => Q.projected.C3 (h.imp fun _ => (Q.colours_withBoundary L).2.1.mp)⟩
  same_evidence c hc :=
    have hg := (Q.colours_withBoundary L).1.mp hc
    (Q.settled_withBoundary L).mpr fun w hw => ⟨(hg w hw).1, .inl ⟨sampled c hg, (hg w hw).2⟩⟩
  free := by
    rintro c hc _ ⟨w, hw, rfl⟩
    obtain ⟨⟨g, hg, _, green⟩, b, hb, _, blue⟩ := Q.free c ((Q.colours_withBoundary L).2.2.mp hc) w hw
    exact ⟨⟨_, ⟨g, hg, rfl⟩, .rfl, green⟩, _, ⟨b, hb, rfl⟩, .rfl, blue⟩

/-- **Any extension containing the sample behaves identically** (§7.1). The boundary need not coincide exactly with the sample. For any extension `L` containing the entire sample,
Premises 1–4 hold (`Question.atBoundary`), so the main theorem applies directly: the riddle arises, the hypothesis is pruned to 'in `L` and green', and it is subsumed under the projection of green.
Premise 5—needed for the remaining difference to constitute Hume's question—states for `L` that even if every emerald in `L` is green,
the emeralds outside `L` may all be green or may include non-green ones.

Whether the pruned tree also satisfies C1 and C3 depends on the choice of `L`, since every emerald determined to lie outside `L` becomes a negative instance (clause 3 of the main theorem). -/
theorem Question.atBoundary_extendable (sampled : ∀ c, Q.Positive State.G c → L c) : (Q.atBoundary L sampled).Extendable .GB ↔
    (∃ w, Q.known w ∧ Hyp w.E w.G ∧ ∃ c, w.E c ∧ ¬ L c) ∧
      ∃ w, Q.known w ∧ (∀ c, w.E c → L c → w.G c) ∧ ∃ c, w.E c ∧ ¬ L c ∧ ¬ w.G c := by
  constructor
  · rintro ⟨⟨_, ⟨w, hw, rfl⟩, h⟩, _, ⟨v, hv, rfl⟩, h'⟩
    exact ⟨⟨w, hw, h⟩, v, hv, h'⟩
  · rintro ⟨⟨w, hw, h⟩, v, hv, h'⟩
    exact ⟨⟨_, ⟨w, hw, rfl⟩, h⟩, _, ⟨v, hv, rfl⟩, h'⟩
end Extension

/-! ### A Boundary Coinciding Exactly with the Sample

The boundary of grue₂ coincides exactly with the sample (§7.1: 'all the emeralds in the sample'). We check whether the pruned tree satisfies C1–C3 in that case.
The sample vocabulary introduced here is also used in the disjunctive riddle of §7.2, where emeralds are read as 'balls'. -/

section Sample
variable {S : Scene C}

/-- **'Is in the sample' coincides exactly with the sample** (§7.1: 'all the emeralds in the sample'), where the sample consists of the positive instances of green.
Because it is known which objects are in the sample, in every situation compatible with what is known, 'is in the sample' holds of the sample and of nothing else. -/
def FitsSample (S : Scene C) : Prop := ∀ w, S.known w → ∀ c, w.E c → (w.T c ↔ S.Positive State.G c)

/-- It is known which objects are emeralds (satisfy the antecedent content). This is not among the premises of the main theorem. -/
def KindKnown (S : Scene C) : Prop := ∀ c, S.actual.E c → Settled S.known fun w => w.E c

/-- **'Is in the sample' is known to hold exclusively of the sample** (§7.2). -/
structure KnownSample (S : Scene C) : Prop where
  /-- For every emerald, it is known whether or not it is in the sample. -/
  known : ∀ c, S.actual.E c → (Settled S.known fun w => w.E c ∧ w.T c) ∨ Settled S.known fun w => w.E c ∧ ¬ w.T c
  /-- The sample is non-empty. -/
  drawn : ∃ c, Settled S.known fun w => w.E c ∧ w.T c
  /-- There is an emerald outside the sample. -/
  rest : ∃ c, S.actual.E c ∧ Settled S.known fun w => w.E c ∧ ¬ w.T c

/-- If 'is in the sample' coincides exactly with the sample and it is also known which objects are emeralds, then 'is in the sample' is known to hold exclusively of the sample. -/
theorem FitsSample.known (green : S.Projected State.G) (sample : FitsSample S) (kind : KindKnown S) : KnownSample S := by
  have out : ∀ c, S.actual.E c → ¬ S.Positive State.G c → Settled S.known fun w => w.E c ∧ ¬ w.T c := fun c hE hp w hw =>
    ⟨kind c hE w hw, fun ht => hp ((sample w hw c (kind c hE w hw)).mp ht)⟩
  have ins : ∀ c, S.Positive State.G c → Settled S.known fun w => w.E c ∧ w.T c := fun c hp w hw =>
    ⟨(hp w hw).1, (sample w hw c (hp w hw).1).mpr hp⟩
  exact ⟨fun c hE => (Classical.em _).imp (ins c) (out c hE), green.C2.imp ins, green.C1.imp fun c hc => ⟨hc.1, out c hc.1 hc.2.1⟩⟩

/-- **A pruned tree retaining only 'is in the sample' is unprojectible**: since it is already known which objects are in the sample, there are no undetermined instances (violating C1),
and every emerald outside the sample is a negative instance (violating C3). -/
theorem only_sampled_fails (sample : KnownSample S) {K : State C → C → Prop} (hK : ∀ w, S.known w → ∀ c, w.E c → (K w c ↔ w.T c)) :
    (¬ ∃ c, S.Undetermined K S.actual c) ∧ ∃ c, S.Negative K c := by
  have out : ∀ c, (Settled S.known fun w => w.E c ∧ ¬ w.T c) → S.Negative K c := fun c h w hw =>
    ⟨(h w hw).1, fun hk => (h w hw).2 ((hK w hw c (h w hw).1).mp hk)⟩
  refine ⟨fun ⟨c, hE, h₁, h₂⟩ => ?_, sample.rest.imp fun c h => out c h.2⟩
  rcases sample.known c hE with h | h
  · exact h₁ fun w hw => ⟨(h w hw).1, (hK w hw c (h w hw).1).mpr (h w hw).2⟩
  · exact h₂ (out c h)

/-- **Checking the pruned tree of grue₂ (§7.1) against C1–C3**: the green emeralds in the sample are positive instances, so C2 holds, yet nothing remains to be projected.
If it is known which objects are emeralds (`KindKnown`), then already at the time of projection neither C1 nor C3 holds,
because setting the boundary to coincide exactly with the sample leaves no unsampled emerald able to fall inside the boundary.
This is the same situation as grue in §4 when t is precisely the time of projection ('Of course, if t coincides with the time of projection, there is nothing that the formula under analysis actually projects').

Choosing the boundary in this way is inessential to the riddle (`Question.atBoundary`). -/
theorem grue₂_only_C2 (Q : Question C) (sample : FitsSample Q.toScene) :
    let K := State.pruned .GB .gruesome
    (∃ c, Q.Positive K c) ∧ (∀ w, Q.known w → ¬ ∃ c, (Q.projection K w).cls c) ∧
      (KindKnown Q.toScene → (¬ ∃ c, Q.Undetermined K Q.actual c) ∧ ∃ c, Q.Negative K c) := by
  refine ⟨pruned_has_positive Q .GB .gruesome, fun w hw ⟨c, hc⟩ => ?_, fun kind => ?_⟩
  · obtain ⟨⟨hE, hp⟩, ht⟩ := (Q.pruned_class hw).mp hc
    exact hp ((sample w hw c hE).mp ht)
  · exact only_sampled_fails (sample.known Q.projected kind) fun w hw c hE =>
      (State.pruned_gruesome_green .GB w c hE).trans ⟨(·.1), fun ht => ⟨ht, (((sample w hw c hE).mp ht) w hw).2⟩⟩
end Sample

/-! ## Freitag's Disjunctive Riddle (§7.2)

`case1` and `case2` in Part 6 (6.5) computed the pruning results for the two cases. Here we test the post-pruning reports against C1–C3 (§3.2.2)
and carry the analysis all the way to the projectibility verdict. The result agrees with Freitag's verdict:
* **Case 1** (the colours of the sample have not been examined): no disjunctive hypothesis is projectible.
* **Case 2** (the sample has been examined and found green): only 'sampled or green' is projectible.

Here E is read as 'is a ball' and boundary T as 'is in the sample' (a drawn ball). -/

section Disjunctive
open Fr

/-- Symbol reading. -/
def ballRoles (w : State C) : Fr → C → Prop
  | .ball => w.E | .S => w.T | .G => w.G | .B => w.B

/-- What the disjunctive hypothesis as literally written says of ball `c` in situation `w`. -/
def ballWritten (ψ : DNFL Fr) (w : State C) (c : C) : Prop := (toDNF ψ).holds (valOf (ballRoles w) c)

/-- What its pruned tree says of ball `c` in situation `w` (Part 5 `outHolds`). -/
def ballPruned (Sig : List (RowB Fr)) (ψ : DNFL Fr) (w : State C) (c : C) : Prop :=
  outHolds (ballRoles w) (analyze 𝒜f Sig [[pos ball]] ψ) c

/-- **The disjunctive riddle**: if there is a ball outside the sample, 'sampled or green' and 'sampled or not green' are incompatible,
yet every ball in the sample is a positive instance of both. -/
theorem disjunctive_riddle {E L G : C → Prop} (rest : ∃ c, E c ∧ ¬ L c) :
    (∀ c, L c → (L c ∨ G c) ∧ (L c ∨ ¬ G c)) ∧ ¬ (Hyp E (fun c => L c ∨ G c) ∧ Hyp E fun c => L c ∨ ¬ G c) :=
  ⟨fun _ h => ⟨.inl h, .inl h⟩, fun ⟨h₁, h₂⟩ => let ⟨c, hE, hL⟩ := rest
    (h₂ c hE).elim hL fun hn => (h₁ c hE).elim hL hn⟩

/-- If a predicate holds of every ball in the sample (`sampled`), and for some ball outside the sample can both hold (`yes`) and fail (`no`),
then C1–C3 are all satisfied. The disjunctive hypotheses as literally written fall under this. -/
theorem weakened_satisfies {S : Scene C} (sample : KnownSample S) {K : State C → C → Prop}
    (sampled : ∀ w c, w.T c → K w c)
    (yes : ∀ c, (Settled S.known fun w => w.E c ∧ ¬ w.T c) → ∃ w, S.known w ∧ K w c)
    (no : ∀ c, (Settled S.known fun w => w.E c ∧ ¬ w.T c) → ∃ w, S.known w ∧ ¬ K w c) : S.Projected K where
  C1 := let ⟨c, hE, out⟩ := sample.rest
    ⟨c, hE, fun h => let ⟨w, hw, h'⟩ := no c out; h' (h w hw).2, fun h => let ⟨w, hw, h'⟩ := yes c out; (h w hw).2 h'⟩
  C2 := sample.drawn.imp fun c h w hw => ⟨(h w hw).1, sampled w c (h w hw).2⟩
  C3 := fun ⟨c, h⟩ => let ⟨w, hw, h'⟩ := yes c fun w hw => ⟨(h w hw).1, fun ht => (h w hw).2 (sampled w c ht)⟩
    (h w hw).2 h'

/-- **Setting for Case 1**: several balls have been drawn, but none has had its colour examined. Because there are no positive instances of green, there is no predicate corresponding to X in §2.2—that is,
no predicate satisfying C1–C3 at the time of projection. Premise 1 fails, so the main theorem does not apply to this setting. -/
structure UnexaminedSample (C : Type) extends Scene C where
  /-- 'Is in the sample' is known to hold exclusively of the sample. -/
  sample : KnownSample toScene
  /-- No ball has its colour determined. -/
  unexamined : ∀ c, (Settled known fun w => w.E c) → toScene.Open c
  /-- Any ball whose colour is undetermined may be green or blue, whether or not it is in the sample (same as Premise 4 of the main theorem). -/
  free : ∀ c, toScene.Open c → ∀ w, known w →
    (∃ v, known v ∧ (v.T c ↔ w.T c) ∧ v.G c) ∧ ∃ v, known v ∧ (v.T c ↔ w.T c) ∧ v.B c

/-- **In Case 1, no disjunctive hypothesis is projectible**. For each of 'sampled or green', 'sampled or not green', and 'sampled or blue':
1. As literally written, it satisfies all of C1–C3 (the disjunctive riddle).
2. Σ⁺ = {¬(Gx⁺), ¬((¬Gx)⁺)} emerges from every positive instance (drawn ball).
3. Pruning under that Σ⁺ leaves only 'is in the sample'.
4. That is unprojectible: there are no undetermined instances (C1), and every ball outside the sample is a negative instance (C3). -/
theorem case1_verdict (S : UnexaminedSample C) {ψ : DNFL Fr}
    (hψ : ψ ∈ ([[[pos Fr.S], [pos G]], [[pos Fr.S], [neg G]], [[pos Fr.S], [pos B]]] : List (DNFL Fr))) :
    S.Projected (ballWritten ψ) ∧
      (∀ c, S.Positive (ballWritten ψ) c → ∃ s : Situation 𝒜f.toCtx,
        (∀ P, s.Est P ↔ Settled S.known fun w => P (valOf (ballRoles w) c)) ∧ s.Satisfies (Sig₁.map RowB.toRow)) ∧
      (∀ (w : State C) c, w.E c → (ballPruned Sig₁ ψ w c ↔ w.T c)) ∧
      (¬ ∃ c, S.Undetermined (ballPruned Sig₁ ψ) S.actual c) ∧ ∃ c, S.Negative (ballPruned Sig₁ ψ) c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  have key : ∀ (w : State C) c, w.E c → (ballPruned Sig₁ ψ w c ↔ w.T c) := fun w c hE => by
    rcases hψ with rfl | rfl | rfl
    · rw [ballPruned, case1.1]; simp [outHolds, nameHolds, valOf_pos, ballRoles, hE]
    · rw [ballPruned, case1.2.1]; simp [outHolds, nameHolds, valOf_pos, ballRoles, hE]
    · rw [ballPruned, case1.2.2]; simp [outHolds, nameHolds, valOf_pos, ballRoles, hE]
  -- Every ball can be either green or blue
  have colours : ∀ c, (Settled S.known fun w => w.E c) → (∃ w, S.known w ∧ w.G c) ∧ ∃ w, S.known w ∧ w.B c := fun c hE => by
    have ho := S.unexamined c hE
    obtain ⟨w, hw⟩ : ∃ w, S.known w := Classical.byContradiction fun h => ho.1 fun w hw => absurd ⟨w, hw⟩ h
    obtain ⟨⟨g, hg, _, green⟩, b, hb, _, blue⟩ := S.free c ho w hw
    exact ⟨⟨g, hg, green⟩, b, hb, blue⟩
  have fits : ∀ c, (Settled S.known fun w => w.E c ∧ ¬ w.T c) →
      (∃ w, S.known w ∧ ballWritten ψ w c) ∧ ∃ w, S.known w ∧ ¬ ballWritten ψ w c := fun c out => by
    obtain ⟨⟨g, hg, green⟩, b, hb, blue⟩ := colours c fun w hw => (out w hw).1
    have ng : ¬ b.G c := fun h => b.incompatible c ⟨h, blue⟩
    have nb : ¬ g.B c := fun h => g.incompatible c ⟨green, h⟩
    have tg := (out g hg).2
    have tb := (out b hb).2
    rcases hψ with rfl | rfl | rfl
    · exact ⟨⟨g, hg, by simp [ballWritten, toDNF_holds, valOf_pos, ballRoles, green]⟩,
        b, hb, by simp [ballWritten, toDNF_holds, valOf_pos, ballRoles, ng, tb]⟩
    · exact ⟨⟨b, hb, by simp [ballWritten, toDNF_holds, Lit.holds, valOf, ballRoles, ng]⟩,
        g, hg, by simp [ballWritten, toDNF_holds, Lit.holds, valOf, ballRoles, green, tg]⟩
    · exact ⟨⟨b, hb, by simp [ballWritten, toDNF_holds, valOf_pos, ballRoles, blue]⟩,
        g, hg, by simp [ballWritten, toDNF_holds, valOf_pos, ballRoles, nb, tg]⟩
  refine ⟨weakened_satisfies S.sample (fun w c h => ?_) (fun c out => (fits c out).1) fun c out => (fits c out).2,
    fun c hc => ?_, key, only_sampled_fails S.sample fun w _ c => key w c⟩
  · rcases hψ with rfl | rfl | rfl <;> simp [ballWritten, toDNF_holds, valOf_pos, ballRoles, h]
  · obtain ⟨⟨g, hg, green⟩, b, hb, blue⟩ := colours c fun w hw => (hc w hw).1
    have ng : ¬ b.G c := fun h => b.incompatible c ⟨h, blue⟩
    obtain ⟨s, h⟩ := settled_situation (Exp := S.known) (𝒜 := 𝒜f.toCtx) (I := ballRoles) (x := c) ⟨g, hg⟩
      fun w => excl_valOf (w.incompatible c)
    refine ⟨s, h, fun r hr => ?_⟩
    simp only [Sig₁, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact fun hE => absurd ((h _).mp hE b hb) (by simp [valOf, ballRoles, ng])
    · exact fun hE => absurd ((h _).mp hE g hg) (by simp [valOf, ballRoles, green])

/-! The setting for Case 2 is the main theorem's setting (`Question`) itself, with the sample consisting of the balls examined and found green (`FitsSample`). -/

/-- Σ⁺ = {Gx⁺} for Case 2 emerges from the positive instances of C2. -/
theorem case2_sigma (Q : Question C) (sample : FitsSample Q.toScene) (l : Lit Fr) :
    FromPositives Q.toScene ballRoles 𝒜f.toCtx (Sig₂.map RowB.toRow) (toDNF [[pos ball]]) (toDNF [[pos Fr.S], [l]]) :=
  Q.toScene.fromPositives Q.projected (fun w c => excl_valOf (w.incompatible c))
    (fun c hc w hw =>
      ⟨toDNF_holds.mpr ⟨_, .head _, fun l hl => by cases List.mem_singleton.mp hl; exact valOf_pos.mpr (hc w hw).1⟩,
        toDNF_holds.mpr ⟨_, .head _, fun l hl => by
          cases List.mem_singleton.mp hl; exact valOf_pos.mpr ((sample w hw c (hc w hw).1).mpr hc)⟩⟩)
    (fun Z hZ c hc w hw => by cases List.mem_singleton.mp hZ; exact (valOf_pos (a := G)).mpr (hc w hw).2)
    fun Z hZ => by cases List.mem_singleton.mp hZ

/-- **In Case 2, 'sampled or green' is projectible**: it survives unpruned (1), says the same thing as 'is green' in every situation compatible with what is known (2)
because every ball in the sample is green, and therefore satisfies C1–C3 (3). -/
theorem case2_green_verdict (Q : Question C) (sample : FitsSample Q.toScene) :
    let K : State C → C → Prop := ballPruned Sig₂ [[pos Fr.S], [pos G]]
    (∀ w c, w.E c → (K w c ↔ w.T c ∨ w.G c)) ∧ (∀ w, Q.known w → ∀ c, w.E c → (K w c ↔ w.G c)) ∧ Q.Projected K := by
  intro K
  have key : ∀ (w : State C) c, w.E c → (K w c ↔ w.T c ∨ w.G c) := fun w c hE => by
    simp only [K, ballPruned, case2.1]; simp [outHolds, nameHolds, valOf_pos, ballRoles, hE]
  have green : ∀ w, Q.known w → ∀ c, w.E c → (K w c ↔ w.G c) := fun w hw c hE => (key w c hE).trans
    ⟨fun h => h.elim (fun h => (((sample w hw c hE).mp h) w hw).2) id, .inr⟩
  have p : ∀ c, Q.Positive K c ↔ Q.Positive State.G c := fun c =>
    forall_congr' fun w => forall_congr' fun hw => and_congr_right (green w hw c)
  have n : ∀ c, Q.Negative K c ↔ Q.Negative State.G c := fun c =>
    forall_congr' fun w => forall_congr' fun hw => and_congr_right fun hE => not_congr (green w hw c hE)
  exact ⟨key, green, Q.projected.C1.imp fun c hc => ⟨hc.1, mt (p c).mp hc.2.1, mt (n c).mp hc.2.2⟩,
    Q.projected.C2.imp fun c => (p c).mpr, fun h => Q.projected.C3 (h.imp fun c => (n c).mp)⟩

/-- **In Case 2, 'sampled or blue' is unprojectible** (assuming it is known which objects are balls, `KindKnown`): as literally written it satisfies all of C1–C3 (1),
but the blue disjunct is pruned away leaving only 'is in the sample' (2), which has no undetermined instances (3) and has every ball outside the sample as a negative instance (4). -/
theorem case2_blue_verdict (Q : Question C) (sample : FitsSample Q.toScene) (kind : KindKnown Q.toScene) :
    let K : State C → C → Prop := ballPruned Sig₂ [[pos Fr.S], [pos B]]
    Q.Projected (ballWritten [[pos Fr.S], [pos B]]) ∧ (∀ w c, w.E c → (K w c ↔ w.T c)) ∧
      (¬ ∃ c, Q.Undetermined K Q.actual c) ∧ ∃ c, Q.Negative K c := by
  intro K
  have known := sample.known Q.projected kind
  have key : ∀ (w : State C) c, w.E c → (K w c ↔ w.T c) := fun w c hE => by
    simp only [K, ballPruned, case2.2]; simp [outHolds, nameHolds, valOf_pos, ballRoles, hE]
  have written : ∀ (w : State C) c, ballWritten [[pos Fr.S], [pos B]] w c ↔ w.T c ∨ w.B c := fun w c => by
    simp [ballWritten, toDNF_holds, valOf_pos, ballRoles]
  obtain ⟨w₀, h₀⟩ := Q.known_nonempty
  -- A ball outside the sample still has its colour undetermined
  have new : ∀ c, (Settled Q.known fun w => w.E c ∧ ¬ w.T c) → Q.Open c := fun c out =>
    ⟨fun hg => (out w₀ h₀).2 ((sample w₀ h₀ c (out w₀ h₀).1).mpr fun w hw => ⟨(out w hw).1, hg w hw⟩),
     fun hn => Q.projected.C3 ⟨c, fun w hw => ⟨(out w hw).1, hn w hw⟩⟩⟩
  refine ⟨weakened_satisfies known (fun w c h => (written w c).mpr (.inl h)) (fun c out => ?_) fun c out => ?_, key,
    only_sampled_fails known fun w _ c => key w c⟩
  · obtain ⟨_, b, hb, _, blue⟩ := Q.free c (new c out) w₀ h₀
    exact ⟨b, hb, (written b c).mpr (.inr blue)⟩
  · obtain ⟨⟨g, hg, _, green⟩, _⟩ := Q.free c (new c out) w₀ h₀
    exact ⟨g, hg, fun h => ((written g c).mp h).elim (out g hg).2 fun hb => g.incompatible c ⟨green, hb⟩⟩
end Disjunctive

/-! ## GrueMon (§7.2)

Boundary T is read as 'exists on a Monday' (`M`). `N` is 'exists on a day other than Monday', which is not the negation of `M`: the same individual may be both `M` and `N`.
The evidence consists of green emeralds existing on a Monday—that is, every positive instance of green is established to exist on a Monday. This corresponds to Premise 2 (`same_evidence_iff`). -/

/-- Symbol reading. `N` may be any property whatsoever in each situation. -/
def monRoles (N : State C → C → Prop) (w : State C) : Mon → C → Prop
  | .E => w.E | .G => w.G | .B => w.B | .M => w.T | .N => N w

/-- **The GrueMon riddle**: if there is an emerald that does not exist on a Monday, then 'all emeralds are green' and 'all emeralds are GrueMon' are incompatible. -/
theorem grueMon_conflict (w : State C) (N : C → Prop) (outsider : ∃ c, w.E c ∧ ¬ w.T c) :
    ¬ (Hyp w.E w.G ∧ Hyp w.E fun c => (w.G c ∧ w.T c) ∨ (w.B c ∧ N c)) :=
  fun ⟨h₁, h₂⟩ => let ⟨c, hE, ht⟩ := outsider
    (h₂ c hE).elim (fun h => ht h.2) fun h => w.incompatible c ⟨h₁ c hE, h.1⟩

/-- §7.2 **GrueMon**: since every positive instance is green, none is established to be blue; hence Σ⁺ = {¬(Bx⁺)}.
From this alone—regardless of whether the positive instances are `N`—the blue disjunct is pruned away, leaving `∀x(Ex → (Gx ∧ Mx))`.
This is the projection of green with its projective class restricted by 'exists on a Monday', and is subsumed under the projection of green.
What remains is Hume's question of whether green may be extended to emeralds that do not exist on a Monday. -/
theorem grueMon_returns (Q : Question C) (N : State C → C → Prop) {V' : Case Mon → Case Mon → Prop} :
    let φ : DNFL Mon := [[pos .E]]
    let ψ : DNFL Mon := [[pos .G, pos .M], [pos .B, pos .N]]
    let 𝒜 : CtxB Mon := fun v => excl (v .G) (v .B)
    let Sig : List (RowB Mon) := [.notEst (· .B)]
    let I := monRoles N
    Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V' →
      PrunedTo Q.toScene I 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V' (toCase [pos .E]) (toCase [pos .G, pos .M]) ∧
        ReturnsToHume Q (branchOf Q.toScene I V' (toCase [pos .E])) := by
  intro φ ψ 𝒜 Sig I h
  have cell : ∀ w c, (toCase [pos Mon.E]).holds (valOf (I w) c) ↔ Limit.none.holds w c ∧ w.E c := fun w c => by
    rw [toCase_holds]; simp [valOf_pos, I, monRoles, Limit.holds]
  have bg : ∀ w c, 𝒜.toCtx (valOf (I w) c) := fun w c => excl_valOf (w.incompatible c)
  have blue : ∀ {w : State C} {c}, w.G c → ¬ valOf (I w) c Mon.B = true := fun {w c} hg hb =>
    w.incompatible c ⟨hg, (valOf_pos (a := Mon.B)).mp hb⟩
  have s : Splits 𝒜.toCtx (fun v => 𝒜.toCtx v ∧ (toDNF φ).holds v) (Sig.map RowB.toRow) (toDNF ψ)
      (fun v => v .M = true ∧ v .G = true) fun v => v .N = true ∧ v .B = true := by
    refine ⟨fun v _ h' => by simpa [ψ, toDNF_holds, Lit.holds, and_comm] using h', separable_iff.mpr ?_, .of_notEst (.head _) fun _ _ h' => h'.2.2⟩
    rintro v₁ v₂ h₁ h₂ ⟨_, g₁⟩ _ ⟨_, b₂⟩ _
    have hb : v₁ .B = false := by simpa [𝒜, CtxB.toCtx, excl, g₁] using h₁
    have hg : v₂ .G = false := by simpa [𝒜, CtxB.toCtx, excl, b₂] using h₂
    refine ⟨flipAt .G v₁, by simp [𝒜, CtxB.toCtx, excl, flipAt, g₁], by simp [flipAt, g₁], by simp [flipAt, hb], fun a ha => ?_⟩
    have ne : a ≠ .G := fun e => absurd (g₁.symm.trans (e ▸ ha) |>.trans hg) (by decide)
    rw [flipAt, ite_eq_right ne]
  have pair := h.one_pair (l := [pos .E]) (m := [pos .G, pos .M]) (by decide)
  obtain ⟨p, q, r⟩ := variant_returns (l₁ := .none) (l₂ := .inside) Q s (I := I)
    { background := bg
      confirmed := fun Z hZ => by cases List.mem_singleton.mp hZ
      unconfirmed := fun Z hZ c hc h' => by
        obtain ⟨w, hw⟩ := Q.known_nonempty
        cases List.mem_singleton.mp hZ; exact blue (hc w hw).2 (h' w hw)
      antecedent := cell
      remaining := fun w c _ _ => and_congr (valOf_pos (a := Mon.M)) (valOf_pos (a := Mon.G))
      fits := fun w c h₁ hE hM hg => ⟨_, bg w c, (cell w c).mpr ⟨h₁, hE⟩,
        by simp [ψ, toDNF_holds, valOf_pos, I, monRoles, show w.T c from hM, hg],
        ⟨fun Z hZ => (by cases List.mem_singleton.mp hZ), fun Z hZ => (by cases List.mem_singleton.mp hZ; exact blue hg)⟩, fun _ _ _ _ h' => h'⟩ }
    ⟨fun s => s = .E, rfl, evalC_iff.mp rfl, by simp [ψ, toDNF_holds, Lit.holds]⟩ h ⟨_, (pair _ _).mpr ⟨rfl, rfl⟩⟩
  exact ⟨⟨p, pair, q⟩, r.subsumed (.inr rfl)⟩

/-! ## Abduction (§7.3)

We read `E` as 'is of a certain cultivar' (`C`), green as 'bore white beans' (`W`), and `R` as 'an arbitrarily chosen property `D`'. -/

section Abduction
open V

/-- **The riddle of §7.3**: abduction consists in inferring, via a hypothesis `∀x(antecedent → consequent)`, that an instance of the consequent is an instance of the antecedent.
Let `D` be an arbitrarily chosen property. For any `c` not examined before t:
* Making the antecedent gruesome (first half): inferring the antecedent from `Wc` is equivalent to inferring `Dc` from `Wc`, so any arbitrary property can be abduced from `Wc`.
* Making the consequent gruesome (second half): inferring `Cc` from the consequent is equivalent to inferring `Cc` from `Dc`, so `Cc` can be abduced from any arbitrary property.

The next two theorems verify that neither arises after pruning. -/
theorem abduction_riddle {T E W : C → Prop} (D : C → Prop) {c : C} (hc : ¬ T c) :
    ((W c → Gruesome T E D c) ↔ (W c → D c)) ∧ ((Gruesome T W D c → E c) ↔ (D c → E c)) :=
  ⟨imp_congr_right fun _ => gruesome_outside hc, imp_congr_left (gruesome_outside hc)⟩

/-- §7.3 **abduction** with a gruesome predicate in the antecedent: the antecedent of the hypothesis is pruned to `Tx ∧ Cx`.
No instance unexamined before t falls under this antecedent, so nothing is abduced (final conjunct). -/
theorem abduction_antecedent_returns (Q : Question C) (D : State C → C → Prop) {V' : Case V → Case V → Prop} :
    let φ : DNFL V := [[pos T, pos E], [neg T, pos V.R]]
    let ψ : DNFL V := [[pos B]]
    let 𝒜 : CtxB V := fun _ => true
    let Sig : List (RowB V) := [.est (· T)]
    let I := roles State.B State.G D
    Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V' →
      PrunedTo Q.toScene I 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V' (toCase [pos T, pos E]) (toCase [pos B]) ∧
        ReturnsToHume Q (branchOf Q.toScene I V' (toCase [pos T, pos E])) ∧
        ∀ (w : State C) c, ¬ w.T c → ¬ (toCase [pos T, pos E]).holds (valOf (I w) c) := fun h =>
  have ⟨p, r⟩ := plain_consequent Q .inside (fun _ _ => .rfl)
    (fun w c => by rw [toCase_holds]; simp [valOf_pos, roles, Limit.holds]) (fun v hv => by simp_all [toCase_holds, Lit.holds])
    ⟨fun s => s = .T || s = .E, by simp [toCase_holds, Lit.holds], by decide⟩ (by decide) h
  ⟨p, r.subsumed (.inl rfl), fun _ _ ht hh => ht (valOf_pos.mp (hh _ (.head _)))⟩

/-- §7.3 **abduction** with a gruesome predicate in the consequent: the consequent of the hypothesis is pruned to `Tx ∧ Wx`.
No instance unexamined before t falls under this consequent, so nothing is abduced (final conjunct). Because `D` may be compatible with `W`, we prove this directly from the computation rather than via `gruesome_returns`. -/
theorem abduction_consequent_returns (Q : Question C) (D : State C → C → Prop) {V' : Case V → Case V → Prop} :
    let φ : DNFL V := [[pos E]]
    let ψ : DNFL V := [[pos T, pos B], [neg T, pos V.R]]
    let 𝒜 : CtxB V := fun _ => true
    let Sig : List (RowB V) := [.est (· T)]
    let I := roles State.B State.G D
    Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V' →
      PrunedTo Q.toScene I 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V' (toCase [pos E]) (toCase [pos T, pos B]) ∧
        ReturnsToHume Q (branchOf Q.toScene I V' (toCase [pos E])) ∧
        ∀ (w : State C) c, ¬ w.T c → ¬ (toCase [pos T, pos B]).holds (valOf (I w) c) := by
  intro φ ψ 𝒜 Sig I h
  have pair := h.one_pair (l := [pos E]) (m := [pos T, pos B]) (by decide)
  have cell : ∀ w c, (toCase [pos E]).holds (valOf (I w) c) ↔ w.E c := fun w c => by rw [toCase_holds]; simp [valOf_pos, I, roles]
  have rest : ∀ w c, (∃ d, V' (toCase [pos E]) d ∧ d.holds (valOf (I w) c)) ↔ w.T c ∧ w.G c := fun w c => by
    have e : (toCase [pos T, pos B]).holds (valOf (I w) c) ↔ w.T c ∧ w.G c := by rw [toCase_holds]; simp [valOf_pos, I, roles]
    exact ⟨fun ⟨d, hd, hh⟩ => e.mp (((pair _ _).mp hd).2 ▸ hh), fun hh => ⟨_, (pair _ _).mpr ⟨rfl, rfl⟩, e.mpr hh⟩⟩
  refine ⟨⟨Q.fromPositives (q := T) (fun _ _ => rfl) (fun _ _ => .rfl) (fun w c hE ht hg => by simp [φ, ψ, toDNF_holds, valOf_pos, I, roles, *]),
      pair, Q.projected.C2.imp fun c hc w hw => ⟨(cell w c).mpr (hc w hw).1, (rest w c).mpr ⟨Q.inside hc w hw, (hc w hw).2⟩⟩⟩,
    (subsumed_or_same Q .none .inside (fun w c => (cell w c).trans (iff_of_eq (true_and _).symm)) fun w c _ => rest w c).subsumed (.inr rfl),
    fun _ _ ht hh => ht (valOf_pos.mp (hh _ (.head _)))⟩
end Abduction

/-! ## Examples Satisfying the Premises

An example satisfying all five premises of the main theorem is given in `premises_are_possible` (Part 7(b)). Here we verify that settings satisfying all the premises also exist for the boundaries of §7.
In a timed setting (`Occasion`), Premises 1–4 hold whenever the boundary is harmless (`Occasion.question`), and Premise 5 also holds whenever there can be an emerald outside the boundary (`Occasion.extendable`). -/

section Possible
variable {U τ : Type} [LE τ]

/-- **The sample** (§7.1): for both readings of 'is in the sample' distinguished in the paper, all five premises are satisfied and 'is in the sample' coincides exactly with the sample.
* Rigidly designating individuals (first theorem): the sample is fixed by actual observation and consists of the very same individuals in every situation.
* Defined by satisfying 'Sample(x)' (second theorem): the sample in each situation consists of whatever was observed by the time of projection—precisely the grue of §4 with t set at the time of projection. -/
theorem sample_either_reading (O : Occasion U τ) {L : World U τ → U → Prop}
    (hL : L = (fun _ => O.actual.T O.o) ∨ L = fun w => w.T O.o) :
    ∃ Q : Question U, Q.toScene = O.scene L ∧ (∀ l, Q.Extendable l) ∧ FitsSample Q.toScene ∧ KindKnown Q.toScene := by
  have same : ∀ w, O.experience w → ∀ x, L w x ↔ O.actual.T O.o x := fun w hw x => by
    rcases hL with rfl | rfl
    · exact .rfl
    · exact hw.seen_iff
  have h : HarmlessBoundary O.actual O.o O.E L := by
    refine ⟨fun w hw x _ hs => (same w hw x).mpr (hw.seen_iff.mp hs), fun w v e₁ _ x => ?_⟩
    rcases hL with rfl | rfl
    · exact .rfl
    · simp only [World.T, e₁]
  obtain ⟨x, hx⟩ := O.projected.C1
  refine ⟨O.question h, rfl, O.extendable h ⟨O.actual, .refl _ _, x, hx.1, fun ht => (class_of_green.mp hx).2 ((same _ (.refl _ _) x).mp ht)⟩,
    ?_, fun x hE _ ⟨w, _, e⟩ => e ▸ hE⟩
  rintro _ ⟨w, hw, rfl⟩ y hE
  refine (same w hw y).trans ⟨fun hs => (O.settled_iff L).mpr fun v hv => ⟨hE, seen_is_green O.projected hv hE (hv.seen hs)⟩, fun hp => ?_⟩
  exact Classical.byContradiction fun hs => ((O.open_iff L).mpr hs).1 fun s hs' => (hp s hs').2

/-- `Mx`: `x` exists on some Monday. `Monday r` is read as 'time `r` is a Monday'. -/
def OnMonday (Monday : τ → Prop) (w : World U τ) (x : U) : Prop := ∃ r, Monday r ∧ w.exist x r

/-- The situation obtained by resetting only the times at which individual `x` exists to `e` and removing observations after `s`. -/
def World.imagineLife (w₀ : World U τ) (s : τ) (x : U) (e : τ → Prop) : World U τ where
  exam y r := r ≤ s ∧ w₀.exam y r
  unexamined y r := (y = x ∧ e r) ∨ (y ≠ x ∧ w₀.exist y r)
  G := w₀.G
  B := w₀.B
  incompatible := w₀.incompatible

theorem imagineLife_experience {w₀ : World U τ} {s : τ} {x : U} {e : τ → Prop} :
    Experience w₀ s (w₀.imagineLife s x e) :=
  ⟨fun _ _ hr => ⟨(·.2), fun h => ⟨hr, h⟩⟩, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem imagineLife_monday {Monday : τ → Prop} {w₀ : World U τ} {s : τ} {x : U} {e : τ → Prop} (hs : ¬ w₀.T s x) :
    OnMonday Monday (w₀.imagineLife s x e) x ↔ ∃ r, Monday r ∧ e r :=
  exists_congr fun r => and_congr_right fun _ =>
    ⟨fun h => h.elim (fun h => absurd ⟨r, h⟩ hs) fun h => h.elim (·.2) fun h => absurd rfl h.1, fun h => .inr (.inl ⟨rfl, h⟩)⟩

/-- §7.2: because 'it is not known that what exists on a Monday does not also exist on a Thursday', whether an unexamined individual exists on a Monday
is not settled either as true or as false. -/
theorem unseen_monday_open {Monday : τ → Prop} {w₀ : World U τ} {s : τ} {x : U} (hs : ¬ w₀.T s x) (hM : ∃ r, Monday r) :
    Humean (Experience w₀ s) fun w => OnMonday Monday w x :=
  ⟨fun h => let ⟨_, hr, h⟩ := (imagineLife_monday hs).mp (h _ (imagineLife_experience (e := fun r => ¬ Monday r))); h hr,
   fun h => h _ (imagineLife_experience (e := fun _ => True))
     ((imagineLife_monday hs).mpr (hM.imp fun _ h => ⟨h, trivial⟩))⟩

/-- **Setting for GrueMon** (§7.2): if the evidence consists solely of green emeralds observed on a Monday (`sampled`), then all five premises hold with 'exists on a Monday' as the boundary,
since individuals observed on a Monday are known to have existed on a Monday, and when an individual exists does not depend on its colour. -/
theorem monday_meets_premises (O : Occasion U τ) (Monday : τ → Prop)
    (sampled : ∀ x, O.E x → O.actual.T O.o x → ∃ r, r ≤ O.o ∧ O.actual.exam x r ∧ Monday r) :
    ∃ Q : Question U, Q.toScene = O.scene (OnMonday Monday) ∧ ∀ L, Q.Extendable L := by
  have h : HarmlessBoundary O.actual O.o O.E (OnMonday Monday) :=
    ⟨fun w hw x hx ⟨q, hq, h⟩ =>
      let ⟨r, hr, hxr, hM⟩ := sampled x hx ⟨q, hq, (hw.exam x q hq).mp h⟩
      ⟨r, hM, .inl ((hw.exam x r hr).mpr hxr)⟩, fun w v hx he x => by simp only [OnMonday, World.exist, hx, he]⟩
  -- An unexamined emerald might exist only on days other than Monday
  obtain ⟨x, hx⟩ := O.projected.C1
  exact ⟨O.question h, rfl, O.extendable h ⟨O.actual.imagineLife O.o x (fun r => ¬ Monday r), imagineLife_experience, x, hx.1,
    fun h => let ⟨_, hr, h⟩ := (imagineLife_monday (class_of_green.mp hx).2).mp h; h hr⟩⟩

/-- Such a setting can actually occur: take day 0 and every seventh day thereafter to be Monday; let `false` be a green emerald observed on day 0, and `true` an unexamined emerald existing only on day 1. -/
theorem grueMon_is_possible : ∃ (O : Occasion Bool Nat) (Monday : Nat → Prop),
    (∀ x, O.E x → O.actual.T O.o x → ∃ r, r ≤ O.o ∧ O.actual.exam x r ∧ Monday r) ∧ ∃ x, O.E x ∧ ¬ OnMonday Monday O.actual x := by
  let w : World Bool Nat := ⟨fun x r => x = false ∧ r = 0, fun x r => x = true ∧ r = 1, fun _ => True, fun _ => False, fun _ h => h.2⟩
  refine ⟨⟨fun _ => True, w, 0, commitments_iff_evidence.mpr
    ⟨⟨true, trivial, fun ⟨_, _, h, _⟩ => nomatch h⟩, ⟨false, trivial, 0, Nat.le_refl 0, rfl, rfl⟩, fun _ _ _ => trivial⟩⟩, (· % 7 = 0),
    fun _ _ ⟨r, hr, h⟩ => ⟨r, hr, h, by rw [h.2]⟩, true, trivial, ?_⟩
  rintro ⟨r, hr, h | h⟩
  · exact nomatch h
  · exact absurd (h.2 ▸ hr) (by decide)

/-- **The Case 1 setting of the disjunctive riddle** (§7.2) can also occur: there are two balls, `false` (drawn) and `true` (undrawn), and nothing is known about their colours. -/
theorem unexamined_sample_is_possible : Nonempty (UnexaminedSample Bool) := by
  let known : State Bool → Prop := fun w => w.E = (fun _ => True) ∧ w.T = (· = false)
  let green : State Bool := ⟨fun _ => True, (· = false), fun _ => True, fun _ => False, fun _ h => h.2⟩
  let blue : State Bool := ⟨fun _ => True, (· = false), fun _ => False, fun _ => True, fun _ h => h.1⟩
  exact ⟨{
    known := known
    actual := green
    sample := ⟨fun c _ => by cases c <;> simp +contextual [Settled, known], ⟨false, by simp +contextual [Settled, known]⟩,
      ⟨true, trivial, by simp +contextual [Settled, known]⟩⟩
    unexamined := fun c _ => ⟨fun h => h blue ⟨rfl, rfl⟩, fun h => h green ⟨rfl, rfl⟩ trivial⟩
    free := fun _ _ _ hw => ⟨⟨green, ⟨rfl, rfl⟩, hw.2 ▸ .rfl, trivial⟩, blue, ⟨rfl, rfl⟩, hw.2 ▸ .rfl, trivial⟩ }⟩
end Possible

end Grue
