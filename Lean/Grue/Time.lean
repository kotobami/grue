import Grue.Main
/-!
# Part 7(b) Temporal Settings: A Special Case of the Main Theorem (Paper §§2.2–5.1)

The main theorem (`Main.lean`) leaves open both what serves as the boundary and what counts as an instance.
Here we extract the setting of §2.2—where the boundary is "examined before `t`" with `t ≥ o` relative to the time of projection `o`—as a special case.

* Settings are represented by `Occasion` and `Setting`.
* Every such setting satisfies the five premises of the main theorem (`Setting.question`, `Setting.extendable`), so the main theorem applies directly.
* `argument_in_time` states the main theorem in temporal terms; because time is explicit, clause 3 (lifespan) also tracks what happens as time advances after projection.
* Witness models show that all premises are jointly satisfiable (`setting_is_possible`, `premises_are_possible`).

Satisfaction of the five premises holds not only for "examined before `t`" but for any harmless boundary (Part 5 `HarmlessBoundary`; `Occasion.question`, `Occasion.extendable`).
This is also used to construct witness models for the §7 variants (end of `Variants.lean`).

For simplicity, we fix here several things the main theorem left open: which individuals are emeralds is held constant across compared situations,
colour belongs to each individual, and what was examined when is known. All that is known about colour is the colour of examined individuals;
hence cases where colours of different individuals are known to be linked fall outside this module (for an example of that kind, see Part 8.8 `linked_pairs_are_possible`).
-/

namespace Grue
open Lit Sym

/-! ## Temporal Settings -/

/-- **Projection occasion**: fixes antecedent content `E`, the actual situation, and the time of projection `o` at which green is projected, without yet choosing a boundary.

`World` represents a possible situation specifying what is examined when, when it exists, and which individuals are green or blue; mutual exclusivity of green and blue (𝒜 in §4) is built into its definition.
Existence times are used only for the GrueMon example in §7.2.

All names are illustrative: "emerald" (`E`) may be any antecedent content, and "green" and "blue" any two mutually exclusive properties.
Which individuals satisfy `E` is held fixed across compared situations. The order of specification of antecedent and consequent content (§2.1) is captured in the pruning procedure (Part 2(g) `Run`). -/
structure Occasion (U τ : Type) [LE τ] where
  /-- Antecedent content (e.g. being an emerald) -/
  E : U → Prop
  /-- Actual situation -/
  actual : World U τ
  /-- Time of projection -/
  o : τ
  /-- Green is projected at `o`: there are undetermined and positive instances and no negative instances (C1–C3 in §3.2.1).
  Equivalently, there is an unexamined emerald, there is an examined emerald, and every examined emerald is green (Part 5 `commitments_iff_evidence`) -/
  projected : Commitments (Experience actual o) E World.G

/-- **Temporal setting** (§2.2): a projection occasion together with the boundary time `t` of grue, where times are ordered. -/
structure Setting (U τ : Type) [LE τ] extends Occasion U τ where
  /-- Boundary time of grue -/
  t : τ
  /-- `t ≥ o` (§2.2) -/
  later : o ≤ t

/-- Experience up to the time of projection `o`. -/
abbrev Occasion.experience {U τ : Type} [LE τ] (O : Occasion U τ) : World U τ → Prop := Experience O.actual O.o

namespace Setting
variable {U τ : Type} [LE τ] (S : Setting U τ)

/-- What the **unpruned** report in language `L` says of `x` in situation `w`. -/
abbrev written (L : Language) (r : Reported) : World U τ → U → Prop := asWritten L S.E S.t r
/-- What the **pruned** report says of `x` in situation `w` (the direct reading of Projection Analysis's output). -/
abbrev pruned (L : Language) (r : Reported) : World U τ → U → Prop := afterPruning L S.E S.t r
/-- C1–C3 hold for report `K` at time `s`. -/
abbrev ProjectedAt (s : τ) (K : World U τ → U → Prop) : Prop := Commitments (Experience S.actual s) S.E K
/-- Projecting report `K` at time `o`: what (`K`) is predicted and over which range of instances (determined by C1 and C3). -/
abbrev projection (K : World U τ → U → Prop) (w : World U τ) : Projection U := projectionAt S.o S.E K w
/-- Difference between the projections of the two pruned trees: extending the projection of the mentioned predicate beyond the projective class of the gruesome predicate's pruned tree (projective-class difference, §7). -/
def difference (L : Language) (w : World U τ) : Prop :=
  (S.projection (S.pruned L .gruesome) w).beyond (S.projection (S.pruned L .referent) w)
/-- Extending the mentioned predicate (green in the green–blue language) beyond `t`. -/
def extension (L : Language) : World U τ → Prop := ExtendBeyond S.E S.t (L.ref S.t)
/-- Hume's question is answered for the pruned reports in language `L`. `J` stands for justification, applied to both the mentioned and the gruesome reports. -/
def Answered (L : Language) (J : (World U τ → Prop) → Prop) : Prop := ∀ r, HumeAnswered J S.experience S.E
  (fun w => w.T S.o) (fun w => (S.projection (S.pruned L r) w).cls) (S.pruned L r)
end Setting

/-! ## Satisfaction of the Five Premises

We first establish this for any harmless boundary `R` (Part 5 `HarmlessBoundary`): every examined emerald lies inside `R`,
and whether an individual lies inside `R` does not depend on colour. "Examined before `t`" is harmless whenever `t ≥ o` (Part 5 `time_is_harmless`). -/

/-- If an instance outside the boundary **can be recoloured while leaving all other instances unchanged**, then Premise 5 follows from the mere possibility that the mentioned hypothesis is true while that instance is an emerald;
recolouring only that instance to the rival predicate leaves every emerald inside the boundary green. -/
theorem Question.extendable_of_recolour {C : Type} (Q : Question C) (L : Language) {w : State C} {c : C} (hw : Q.known w)
    (all : Hyp w.E (w.ref L)) (hE : w.E c) (ht : ¬ w.T c)
    (recolour : (∃ v, Q.known v ∧ w.OnlyColour v c ∧ v.G c) ∧ ∃ v, Q.known v ∧ w.OnlyColour v c ∧ v.B c) : Q.Extendable L := by
  refine ⟨⟨w, hw, all, c, hE, ht⟩, ?_⟩
  have key : ∀ v, w.OnlyColour v c → v.other L c →
      (∀ d, v.E d → v.T d → v.G d) ∧ ∃ d, v.E d ∧ ¬ v.T d ∧ ¬ v.ref L d := fun v o h =>
    ⟨fun d hE' hT => (o.G d fun e => ht (o.T ▸ e ▸ hT)).mpr ((State.ref_inside (o.T ▸ hT)).mp (all d (o.E ▸ hE'))),
      c, o.E ▸ hE, o.T ▸ ht, fun hr => v.apart L c ⟨hr, h⟩⟩
  obtain ⟨⟨g, hg, og, green⟩, b, hb, ob, blue⟩ := recolour
  cases L
  · exact ⟨b, hb, key b ob blue⟩
  · exact ⟨g, hg, key g og ((gruesome_outside (og.T ▸ ht)).mpr green)⟩

namespace Occasion
variable {U τ : Type} [LE τ] (O : Occasion U τ) (R : World U τ → U → Prop)

/-- Reads a temporal situation `w` as an instance state (`State`), with individuals as instances and `R` as the boundary. -/
def state (w : World U τ) : State U := ⟨O.E, R w, w.G, w.B, w.incompatible⟩

/-- Scene taking experience up to `o` as what is known. -/
def scene : Scene U := ⟨fun s => ∃ w, O.experience w ∧ s = O.state R w, O.state R O.actual⟩

theorem settled_iff {P : State U → Prop} : Settled (O.scene R).known P ↔ Settled O.experience fun w => P (O.state R w) :=
  ⟨fun h w hw => h _ ⟨w, hw, rfl⟩, fun h _ ⟨w, hw, e⟩ => e ▸ h w hw⟩

/-- C1–C3 agree whether stated in temporal terms or in terms of instance states. -/
theorem projected_iff {K : State U → U → Prop} :
    (O.scene R).Projected K ↔ Commitments O.experience O.E fun w => K (O.state R w) := by
  have p : ∀ x, (O.scene R).Positive K x ↔ Positive O.experience O.E (fun w => K (O.state R w)) x := fun x =>
    (O.settled_iff R).trans ⟨fun h => ⟨(h _ (.refl _ _)).1, fun w hw => (h w hw).2⟩, fun h w hw => ⟨h.1, h.2 w hw⟩⟩
  have n : ∀ x, (O.scene R).Negative K x ↔ Negative O.experience O.E (fun w => K (O.state R w)) x := fun x =>
    (O.settled_iff R).trans ⟨fun h => ⟨(h _ (.refl _ _)).1, fun w hw => (h w hw).2⟩, fun h w hw => ⟨h.1, h.2 w hw⟩⟩
  exact ⟨fun ⟨c₁, c₂, c₃⟩ => ⟨c₁.imp fun x hx => ⟨hx.1, fun h => hx.2.1 ((p x).mpr ⟨hx.1, h⟩), fun h => hx.2.2 ((n x).mpr ⟨hx.1, h⟩)⟩,
      c₂.imp fun x => (p x).mp, fun h => c₃ (h.imp fun x => (n x).mpr)⟩,
    fun ⟨c₁, c₂, c₃⟩ => ⟨c₁.imp fun x hx => ⟨hx.1, fun h => hx.2.1 ((p x).mp h).2, fun h => hx.2.2 ((n x).mp h).2⟩,
      c₂.imp fun x => (p x).mpr, fun h => c₃ (h.imp fun x => (n x).mp)⟩⟩

/-- Instances whose colour is unsettled are precisely the unexamined individuals. -/
theorem open_iff {x : U} : (O.scene R).Open x ↔ ¬ O.actual.T O.o x := by
  constructor
  · rintro ⟨h₁, h₂⟩ hs
    by_cases hg : O.actual.G x
    · exact h₁ ((O.settled_iff R).mpr fun w hw => (hw.G x hs).mpr hg)
    · exact h₂ ((O.settled_iff R).mpr fun w hw h => hg ((hw.G x hs).mp h))
  · intro hs
    have h := (class_of_green (E := fun _ => True)).mpr ⟨trivial, hs⟩
    exact ⟨fun h' => h.2.1 ((O.settled_iff R).mp h'), fun h' => h.2.2 ((O.settled_iff R).mp h')⟩

variable {R} (h : HarmlessBoundary O.actual O.o O.E R)
include h

/-- Recolouring only individual `x` still changes only `x`'s colour when read as an instance state, since the boundary does not depend on colour. -/
theorem state_only {w v : World U τ} {x : U} (o : OnlyColour w v x) : (O.state R w).OnlyColour (O.state R v) x :=
  ⟨rfl, funext fun y => propext (h.colourless w v o.exam o.unexamined y), o.G, o.B⟩

/-- An individual whose colour is unsettled can be recoloured green or blue while keeping every other individual's colour fixed,
because all that is known about colour is the colour of examined individuals. -/
theorem recolour {x : U} (hx : (O.scene R).Open x) : ∀ w, (O.scene R).known w →
    (∃ v, (O.scene R).known v ∧ w.OnlyColour v x ∧ v.G x) ∧ ∃ v, (O.scene R).known v ∧ w.OnlyColour v x ∧ v.B x := by
  rintro _ ⟨w, hw, rfl⟩
  have new : ∀ y, y = x → ¬ w.T O.o y := fun y e h => (O.open_iff R).mp hx (hw.seen_iff.mp (e ▸ h))
  let g := w.repaint (· = x) (fun _ => True) (fun _ => False) fun _ h => h.2
  let b := w.repaint (· = x) (fun _ => False) (fun _ => True) fun _ h => h.1
  have cg : (g.G x ↔ True) ∧ (g.B x ↔ False) := repaint_colours (P := (· = x)) rfl
  have cb : (b.G x ↔ False) ∧ (b.B x ↔ True) := repaint_colours (P := (· = x)) rfl
  exact ⟨⟨O.state R g, ⟨g, hw.trans (repaint_experience new), rfl⟩, O.state_only h repaint_only, cg.1.mpr trivial⟩,
    O.state R b, ⟨b, hw.trans (repaint_experience new), rfl⟩, O.state_only h repaint_only, cb.2.mpr trivial⟩

/-- **Any temporal occasion with a harmless boundary satisfies Premises 1–4 of the main theorem.**
That every examined emerald lies inside the boundary guarantees that green and grue share the same evidence (Premise 2). -/
def question : Question U where
  toScene := O.scene R
  projected := (O.projected_iff R).mpr O.projected
  same_evidence x hx := by
    have hg := (O.settled_iff R).mp hx
    have hs : O.actual.T O.o x := Classical.byContradiction fun hs => ((O.open_iff R).mpr hs).1 fun s hs' => (hx s hs').2
    exact (O.settled_iff R).mpr fun w hw => ⟨(hg w hw).1, .inl ⟨h.inside w hw x (hg w hw).1 (hw.seen hs), (hg w hw).2⟩⟩
  free x hx w hw :=
    have ⟨⟨g, hg, og, green⟩, b, hb, ob, blue⟩ := O.recolour h hx w hw
    ⟨⟨g, hg, iff_of_eq (congrFun og.T x), green⟩, b, hb, iff_of_eq (congrFun ob.T x), blue⟩

/-- **Premise 5 also holds.** Provided an emerald can lie outside the boundary (`outsider`), in either language, even if every emerald inside the boundary is green,
the emeralds outside the boundary may all satisfy the mentioned predicate or may include ones that do not. -/
theorem extendable (outsider : ∃ w, O.experience w ∧ ∃ x, O.E x ∧ ¬ R w x) (L : Language) : (O.question h).Extendable L := by
  obtain ⟨w, hw, x, hx, hr⟩ := outsider
  have hs : ¬ w.T O.o x := fun hs => hr (h.inside w hw x hx hs)
  have ho : (O.scene R).Open x := (O.open_iff R).mpr fun h => hs (hw.seen h)
  -- Situation in which all unexamined individuals satisfy the mentioned predicate: all green in the green–blue language, green inside and blue outside in the grue–bleen language
  have paint : ∀ (g b : U → Prop) (e : ∀ y, ¬ (g y ∧ b y)), let v := w.repaint (fun y => ¬ w.T O.o y) g b e
      O.experience v ∧ (∀ y, R v y ↔ R w y) ∧ (∀ y, O.E y → w.T O.o y → v.G y) ∧
        ∀ y, ¬ w.T O.o y → (v.G y ↔ g y) ∧ (v.B y ↔ b y) := fun g b e => by
    have hv : O.experience (w.repaint (fun y => ¬ w.T O.o y) g b e) := hw.trans (repaint_experience fun _ h => h)
    exact ⟨hv, h.colourless w _ rfl rfl, fun y hy hs => seen_is_green O.projected hv hy hs,
      fun y hy => repaint_colours (P := fun y => ¬ w.T O.o y) hy⟩
  cases L with
  | GB =>
    obtain ⟨hv, r, seen, new⟩ := paint (fun _ => True) (fun _ => False) fun _ h => h.2
    refine (O.question h).extendable_of_recolour _ ⟨_, hv, rfl⟩ (fun y hy => ?_) hx (fun h => hr ((r x).mp h)) (O.recolour h ho _ ⟨_, hv, rfl⟩)
    by_cases hy' : w.T O.o y
    · exact seen y hy hy'
    · exact (new y hy').1.mpr trivial
  | GB' =>
    obtain ⟨hv, r, seen, new⟩ := paint (R w) (fun y => ¬ R w y) fun _ h => h.2 h.1
    refine (O.question h).extendable_of_recolour _ ⟨_, hv, rfl⟩ (fun y hy => ?_) hx (fun h => hr ((r x).mp h)) (O.recolour h ho _ ⟨_, hv, rfl⟩)
    by_cases hy' : w.T O.o y
    · exact .inl ⟨(r y).mpr (h.inside w hw y hy hy'), seen y hy hy'⟩
    · exact (Classical.em (R w y)).imp (fun h => ⟨(r y).mpr h, (new y hy').1.mpr h⟩) fun h => ⟨fun h' => h ((r y).mp h'), (new y hy').2.mpr h⟩
end Occasion

namespace Setting
variable {U τ : Type} [LE τ] (S : Setting U τ)

/-- Reads a temporal situation `w` as an instance state (`State`) with boundary "examined before `t`". -/
abbrev state (w : World U τ) : State U := S.toOccasion.state (fun w => w.T S.t) w

/-- The two representations agree: both pruned reports and extending the mentioned predicate beyond `t` coincide. -/
theorem state_reads (L : Language) (r : Reported) (w : World U τ) :
    State.pruned L r (S.state w) = S.pruned L r w ∧ ((S.state w).extension L ↔ S.extension L w) := by
  cases L <;> exact ⟨rfl, .rfl⟩

/-- An emerald not examined before `t` is possible: there is an unexamined emerald (C1), and it may remain unexamined thereafter. -/
theorem unseen_possible : ∃ w, S.experience w ∧ ∃ x, S.E x ∧ ¬ w.T S.t x :=
  let ⟨x, hx⟩ := S.projected.C1
  ⟨S.actual.imagineRest S.o (fun _ => False) (fun _ => False) fun _ h => h.1, imagineRest_experience,
    x, hx.1, fun hT => (class_of_green.mp hx).2 (imagineRest_T hT).2⟩

variable [Std.IsLinearOrder τ]

/-- **Every temporal setting satisfies Premises 1–4 of the main theorem.** `t ≥ o` guarantees that green and grue share the same evidence (Premise 2; §2.2). -/
def question : Question U := S.toOccasion.question (time_is_harmless S.later)

/-- **Premise 5 also holds.** In either language, even if every emerald examined before `t` is green, the remaining emeralds may all satisfy the mentioned predicate or may include ones that do not. -/
theorem extendable (L : Language) : S.question.Extendable L := S.toOccasion.extendable _ S.unseen_possible L
end Setting

/-! ## The Main Theorem in Temporal Terms -/

section Argument
variable {U τ : Type} [LE τ] [LT τ] [Std.IsLinearOrder τ] [Std.LawfulOrderLT τ]

/-- **The main theorem in temporal terms** (§§2.2–5.1). Its seven clauses correspond to the seven clauses of `argument`.
Because time is explicit, clause 3 (lifespan) also tracks what happens as time advances after projection. -/
theorem argument_in_time (S : Setting U τ) (L : Language) :
    -- 1. Riddle (§2.2): unpruned, both reports satisfy C1–C3.
    --    Yet if there is an emerald not examined before `t`, the predictions of the two projections are incompatible
    ((∀ r, S.ProjectedAt S.o (S.written L r)) ∧
      ∀ w, (∃ x, S.E x ∧ ¬ w.T S.t x) →
        ¬ ((S.projection (S.written L .referent) w).claim ∧ (S.projection (S.written L .gruesome) w).claim)) ∧
    -- 2. Pruning (§4 F1–F5): every positive instance lies in a positive-instance situation satisfying Σ⁺ = {Tx⁺}. Under that Σ⁺, Projection Analysis
    --    leaves the mentioned report intact and prunes the gruesome report to "examined before `t` and the mentioned predicate"
    ((∀ r x, Positive S.experience S.E (S.written L r) x →
        ∃ s : Situation 𝒜.toCtx, s.Satisfies (Sig.map RowB.toRow) ∧
          ∀ X, s.Est X ↔ Settled S.experience fun w => X (valOf (L.interp S.E S.t w) x)) ∧
      ∀ w x, S.E x → (S.pruned L .referent w x ↔ L.ref S.t w x) ∧
        (S.pruned L .gruesome w x ↔ w.T S.t x ∧ L.ref S.t w x)) ∧
    -- 3. Lifespan (§3.2.2, §4): C1–C3 are tested on the pruned reports. Before `t`, the gruesome pruned tree is projected
    --    if and only if the mentioned predicate is. From `t` onwards, no undetermined instances remain (C1 fails),
    --    and if there is an emerald not examined before `t` (the same condition as in clause 1), it becomes a negative instance (C3 fails)
    (∀ s, (s < S.t → (S.ProjectedAt s (S.pruned L .gruesome) ↔ S.ProjectedAt s (S.pruned L .referent))) ∧
      (S.t ≤ s → (¬ ∃ x, Undetermined (Experience S.actual s) S.E (S.pruned L .gruesome) x) ∧
        ((∃ x, S.E x ∧ ¬ S.actual.T S.t x) → ∃ x, Negative (Experience S.actual s) S.E (S.pruned L .gruesome) x))) ∧
    -- 4. Subsumption (§4): hence the projective class of the gruesome pruned tree is just the examined-before-`t` portion of the mentioned predicate's projective class,
    --    where it says the same thing as the mentioned predicate. It is therefore subsumed under the projection of the mentioned predicate, and no conflicting predictions arise
    (∀ w, (∀ x, (S.projection (S.pruned L .gruesome) w).cls x ↔
          (S.projection (S.pruned L .referent) w).cls x ∧ w.T S.t x) ∧
        Restricts (S.projection (S.pruned L .gruesome) w) (S.projection (S.pruned L .referent) w) ∧
        ((S.projection (S.pruned L .referent) w).claim → (S.projection (S.pruned L .gruesome) w).claim)) ∧
    -- 5. Reduction (§5): the difference between the two projections is just extending the mentioned predicate beyond `t`
    ((∀ w, (S.projection (S.pruned L .referent) w).claim ↔
          (S.projection (S.pruned L .gruesome) w).claim ∧ S.difference L w) ∧
      S.difference L = S.extension L) ∧
    -- 6. Hume's question (§5): that difference is settled neither as true nor as false by experience so far, even if every prediction of the pruned tree is granted;
    --    that is, it is neither granted by observation reports nor deducible
    Humean (fun w => S.experience w ∧ (S.projection (S.pruned L .gruesome) w).claim) (S.difference L) ∧
    -- 7. Closure (§5): hence any answer to Hume's question closes the gap in tandem (regardless of what laws "justification" obeys)
    ∀ J, S.Answered L J → J (S.difference L) := by
  have diff : S.difference L = S.extension L := funext fun w => propext (beyond_is_extension S.later L S.E w)
  have hume : Humean (fun w => S.experience w ∧ (S.projection (S.pruned L .gruesome) w).claim) (S.difference L) :=
    diff ▸ extension_is_humean S.later L (S.projected.C1.imp fun _ => class_of_green.mp)
  refine ⟨⟨fun r => (written_projected L r S.later).mpr S.projected, ?_⟩,
    ⟨fun r x hx => sigma_from_experience S.later L S.E (positive_is_observed hx),
      fun w x hx => ⟨afterPruning_referent hx, afterPruning_gruesome hx⟩⟩,
    fun s => lifespan L, fun w => ⟨fun x => (effective_class_pruned S.later L).trans
        (and_congr_left' (effective_class_referent L)).symm, pruned_restricts S.later L S.E w,
        (pruned_restricts S.later L S.E w).subsumed⟩,
    ⟨fun w => (pruned_restricts S.later L S.E w).splits, diff⟩,
    hume,
    fun J h => h .referent (fun w hw x hx => (afterPruning_referent hx.1).mpr
      ((Language.ref_inside (evidence_inside S.later hx.2)).mpr (seen_is_green S.projected hw hx.1 hx.2)))
      (fun w x => ¬ (S.projection (S.pruned L .gruesome) w).cls x)
      hume.weaken⟩
  rintro w ⟨x, hx, ht⟩ ⟨h₁, h₂⟩
  have new : ∀ r, (S.projection (S.written L r) w).cls x := fun r =>
    (effective_class_written L r).mpr ⟨hx, fun hs => ht (evidence_inside S.later hs)⟩
  have r₁ := (asWritten_referent hx).mp (h₁ x (new _))
  have r₂ := (gruesome_outside ht).mp ((asWritten_gruesome hx).mp (h₂ x (new _)))
  cases L
  · exact w.incompatible x ⟨r₁, r₂⟩
  · exact w.incompatible x ⟨(gruesome_outside ht).mp r₂, (gruesome_outside ht).mp r₁⟩
end Argument

/-! ## Consistency of the Premises -/

/-- **A temporal setting actually exists**, with `t` strictly after the time of projection, the pruned tree actually projected,
and an emerald not examined before `t` (so the riddle arises).
Witness: `false` is a green emerald examined at time 0, `true` is an unexamined emerald, `o = 0`, `t = 1`. -/
theorem setting_is_possible : ∃ S : Setting Bool Nat, S.o < S.t ∧
    (∀ L r, S.ProjectedAt S.o (S.pruned L r)) ∧ ∃ x, S.E x ∧ ¬ S.actual.T S.t x := by
  let w : World Bool Nat := ⟨fun x r => x = false ∧ r = 0, fun x _ => x = true, fun _ => True, fun _ => False,
    fun _ h => h.2⟩
  have unseen : ∀ s, ¬ w.T s true := fun _ ⟨_, _, h, _⟩ => nomatch h
  let S : Setting Bool Nat := ⟨⟨fun _ => True, w, 0, commitments_iff_evidence.mpr
    ⟨⟨true, trivial, unseen 0⟩, ⟨false, trivial, 0, Nat.le_refl 0, rfl, rfl⟩, fun _ _ _ => trivial⟩⟩, 1, Nat.zero_le 1⟩
  have ref : ∀ L, S.ProjectedAt S.o (S.pruned L .referent) := fun L =>
    (pruned_referent_projected L S.later).mpr S.projected
  refine ⟨S, Nat.zero_lt_one, fun L r => ?_, true, trivial, unseen 1⟩
  cases r
  · exact ref L
  · exact ((lifespan L).1 Nat.zero_lt_one).mpr (ref L)

/-- **The five premises of the main theorem are consistent**: a witness satisfies all five,
with the pruned tree actually projected and an emerald outside the boundary (so the riddle arises). Uses the same witness as `setting_is_possible`. -/
theorem premises_are_possible : ∃ Q : Question Bool, (∀ L, Q.Extendable L) ∧
    (∀ L r, Q.Projected (State.pruned L r)) ∧ ∃ w, Q.known w ∧ ∃ c, w.E c ∧ ¬ w.T c := by
  obtain ⟨S, _, h, x, hx, hs⟩ := setting_is_possible
  refine ⟨S.question, S.extendable, fun L r => (S.toOccasion.projected_iff _).mpr ?_, S.state S.actual, ⟨S.actual, .refl _ _, rfl⟩, x, hx, hs⟩
  rw [funext fun w => (S.state_reads L r w).1]
  exact h L r

end Grue
