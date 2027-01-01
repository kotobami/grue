import Grue.Examples
/-!
# Part 7(a) Overview: The Entire Argument as a Single Theorem (Paper §§2.2–5.1)

**Start reading here.** The main theorem is `argument`. It rests on just five premises:

1. Green satisfies C1–C3 at the time of projection (`Question.projected`).
2. Green and grue are supported by the same evidence: every positive instance of green is also a positive instance of grue (`Question.same_evidence`).
3. Green and blue are mutually exclusive (`State.incompatible`).
4. Any instance whose colour is unsettled can be green or blue, whichever side of the boundary it lies on (`Question.free`).
5. Even if every emerald inside the boundary is green, the emeralds outside the boundary may all be green or may include non-green ones
   (`Question.Extendable`; in the grue–bleen language, green becomes grue). Used only for conclusions 6 and 7.

The "boundary" is the condition "examined before `t`" appearing in the definition of grue. Premise 2 is the condition for the riddle to be stateable; for this boundary,
`t ≥ o` guarantees it (§2.2; `Time.lean`).
Premises 1–4 are the conditions for Goodman's question to arise. Premise 5 is the condition for Hume's question to arise, stating that whether green may be extended beyond the boundary
is settled neither positively nor negatively by deduction.

Nothing is assumed about what counts as an instance, whether colours of different instances are linked, whether colour changes over time, which instances are emeralds, or whether times are known by observation.
Nor is Σ⁺ = {Tx⁺} (§4) an extra premise: it follows from premises 2 and 3 (`Question.inside`).

The argument runs in a single unbroken line; each clause of `argument` takes the output of the preceding clause **as is**:

1. Write the two reports (F1).
2. Pass them through Projection Analysis `analyze` (F2–F5). Henceforth "the pruned report" always means reading off this output (`State.pruned`).
3. Test the projection commitments C1–C3 on the pruned reports. The restriction of the projective class emerges here (`Scene.projection`).
4. Compare the projections of the two reports and isolate their difference.
5. That difference is the object of Hume's question.

Three elements are **built in by definition rather than proved**; each reflects the paper's position:
* **The Observedness Thesis** (§3.2.2): the pruning rules (Parts 2–3) and the requirement that C1–C3 are tested on the pruned report (`State.pruned`).
* **The ethics of formalisation** (§3.1.3): adopting a language means expanding the rival colour predicate in terms of one's own vocabulary (Part 5 `Language`, Part 4 `cons`).
* **Formulation of Hume's question** (§5): asking, for a pruned report, whether an established property may be projected onto undetermined instances (`Scene.Answered`).
-/

namespace Grue
open Lit Sym

variable {C : Type}

/-! ## 7.1 Premises -/

/-- **Possible situation**: specifies which instances are emeralds (`E`), lie inside the boundary (`T`), are green (`G`), or are blue (`B`).
Green and blue are mutually exclusive (**Premise 3**; 𝒜 in §4).

"Emerald", "green", "blue", and "examined before t" are all illustrative names. `E` and `T` may be any predicates, and `G` and `B` any two mutually exclusive predicates.
The type of instances `C` may likewise be anything: individuals or tuples of individuals (§2.1). -/
structure State (C : Type) where
  /-- Being an emerald (antecedent content) -/
  E : C → Prop
  /-- Lying inside the boundary (for grue, "examined before t") -/
  T : C → Prop
  /-- Being green -/
  G : C → Prop
  /-- Being blue -/
  B : C → Prop
  /-- Green and blue are mutually exclusive -/
  incompatible : ∀ c, ¬ (G c ∧ B c)

/-- Grue in situation `w`. -/
abbrev State.grue (w : State C) : C → Prop := 𝔊 w.T w.G w.B

/-- **`v` agrees with `w` on everything except the colour of instance `c`**. -/
structure State.OnlyColour (w v : State C) (c : C) : Prop where
  E : v.E = w.E
  T : v.T = w.T
  G : ∀ d, d ≠ c → (v.G d ↔ w.G d)
  B : ∀ d, d ≠ c → (v.B d ↔ w.B d)

/-- **Projection scene**: what is known at the time of projection together with the actual situation.
Nothing is stipulated about the internal structure of what is known (established). -/
structure Scene (C : Type) where
  /-- Situation `w` is compatible with what is known -/
  known : State C → Prop
  /-- The actual situation -/
  actual : State C

namespace Scene
variable (S : Scene C) (K : State C → C → Prop)

/-- **Positive instance** of the hypothesis `∀x(Ex→Kx)`: an instance settled to be both an emerald and `K`. -/
def Positive (c : C) : Prop := Settled S.known fun w => w.E c ∧ K w c

/-- **Negative instance**: an instance settled to be an emerald and not `K`. -/
def Negative (c : C) : Prop := Settled S.known fun w => w.E c ∧ ¬ K w c

/-- **Undetermined instance** in situation `w`: an emerald not settled to be either a positive or a negative instance. The totality of such instances forms the **projective class** (§3.2.1). -/
def Undetermined (w : State C) (c : C) : Prop := w.E c ∧ ¬ S.Positive K c ∧ ¬ S.Negative K c

/-- **The projection commitments** C1–C3 hold for report `K` (§3.2.1). -/
structure Projected : Prop where
  /-- There is an undetermined instance -/
  C1 : ∃ c, S.Undetermined K S.actual c
  /-- There is a positive instance -/
  C2 : ∃ c, S.Positive K c
  /-- There is no negative instance -/
  C3 : ¬ ∃ c, S.Negative K c

/-- An instance whose colour is unsettled: settled neither to be green nor to be non-green. -/
def Open (c : C) : Prop := (¬ Settled S.known fun w => w.G c) ∧ ¬ Settled S.known fun w => ¬ w.G c

/-- **Projecting report `K`**: what (`K`) is predicted, and over which range of instances.
The range excludes from the undetermined instances those that would be negative instances regardless of colour—that is, the projective class effectively restricted by C3 (§4),
defined in the same way as `EffectiveClass` in Part 5.

The range is stated per situation `w`. Whether an instance is undetermined is fixed at the time of projection alone, whereas which instances are examined before `t` depends on what will be observed.
Accordingly, for each situation compatible with what is known, we state: "if this situation is actual, the range consists of these instances."
Comparing only the undetermined instances at the time of projection, green and the pruned tree do not differ prior to `t` (Part 5 `lifespan_before`). -/
def projection (w : State C) : Projection C := ⟨K w, fun c => S.Undetermined K w c ∧ ∃ v, w.OnlyColour v c ∧ K v c⟩

/-- **Hume's question is answered for report `K`** (§5). Read `J P` as "predicting `P` is justified".
Whenever `K` satisfies C1–C3, ascribing `K` to any sub-region `R` of its projective class is justified provided that doing so is neither established nor deducible (`Humean`).
We remain neutral on what grounds justification and impose no closure axioms on `J`. -/
def Answered (J : (State C → Prop) → Prop) : Prop :=
  S.Projected K → ∀ R : State C → C → Prop,
    Humean S.known (fun w => Hyp (fun c => (S.projection K w).cls c ∧ R w c) (K w)) →
      J fun w => Hyp (fun c => (S.projection K w).cls c ∧ R w c) (K w)
end Scene

/-- **The premises of the main theorem** (§§2.2–5.1). Premise 3 is built into `State`; Premise 5 is separated out as `Question.Extendable` because only conclusions 6 and 7 use it. -/
structure Question (C : Type) extends Scene C where
  /-- **Premise 1**: green satisfies C1–C3 at the time of projection -/
  projected : toScene.Projected State.G
  /-- **Premise 2**: green and grue share the same evidence; every positive instance of green is also a positive instance of grue -/
  same_evidence : ∀ c, toScene.Positive State.G c → toScene.Positive State.grue c
  /-- **Premise 4**: any instance whose colour is unsettled can be green or blue on whichever side of the boundary it lies.
  Colours of different instances may be linked, so other instances may change colour along with it (Part 8.8) -/
  free : ∀ c, toScene.Open c → ∀ w, known w →
    (∃ v, known v ∧ (v.T c ↔ w.T c) ∧ v.G c) ∧ ∃ v, known v ∧ (v.T c ↔ w.T c) ∧ v.B c

/-! ## 7.2 Two Languages and Two Reports

Applies the definitions of Part 5.6 to instance states `State`. -/

namespace State

/-- The mentioned predicate: green in the green–blue language, grue in the grue–bleen language. -/
def ref (L : Language) (w : State C) : C → Prop :=
  match L with
  | .GB => w.G
  | .GB' => 𝔊 w.T w.G w.B

/-- The rival predicate: blue in the green–blue language, bleen in the grue–bleen language. -/
def other (L : Language) (w : State C) : C → Prop :=
  match L with
  | .GB => w.B
  | .GB' => 𝔅 w.T w.G w.B

/-- Reading of the symbols `E`, `T`, `fst`, `snd` in language `L`. -/
abbrev interp (L : Language) (w : State C) : Sym → C → Prop := reading w.E w.T (w.ref L) (w.other L)

/-- What the **unpruned report** says of instance `c` in situation `w`. -/
def written (L : Language) (r : Reported) (w : State C) (c : C) : Prop :=
  (toDNF ante).holds (valOf (w.interp L) c) → (toDNF r.body).holds (valOf (w.interp L) c)

/-- What the **pruned report** (pruned tree) says of instance `c` in situation `w`: the direct reading of `analyze …` (Part 5 `outHolds`). -/
def pruned (L : Language) (r : Reported) (w : State C) (c : C) : Prop :=
  outHolds (w.interp L) (analyze 𝒜 Sig ante r.body) c

/-- Extending the mentioned predicate beyond the boundary. In the green–blue language with boundary "examined before `t`", this is extending green beyond `t`. -/
def extension (L : Language) (w : State C) : Prop := ∀ c, w.E c → ¬ w.T c → w.ref L c

/-- Extending the rival predicate beyond the boundary. -/
def rival (L : Language) (w : State C) : Prop := ∀ c, w.E c → ¬ w.T c → w.other L c
end State

namespace Question
variable (Q : Question C)

/-- **Premise 5**: even if every emerald inside the boundary is green, the emeralds outside the boundary may all be green or may include non-green ones.
In the grue–bleen language, green becomes grue (`ref`); inside the boundary, green and grue coincide.
This expresses that whether the mentioned predicate may be extended beyond the boundary is unsettled either way—that is, Hume's question arises. -/
def Extendable (L : Language) : Prop :=
  -- There is an emerald outside the boundary, and all emeralds satisfy the mentioned predicate (including those inside)
  (∃ w, Q.known w ∧ Hyp w.E (w.ref L) ∧ ∃ c, w.E c ∧ ¬ w.T c) ∧
  -- Every emerald inside the boundary is green, yet some emerald outside the boundary fails the mentioned predicate
  ∃ w, Q.known w ∧ (∀ c, w.E c → w.T c → w.G c) ∧ ∃ c, w.E c ∧ ¬ w.T c ∧ ¬ w.ref L c

/-- **Difference between the two pruned projections**: extending the projection of the mentioned predicate beyond the projective class of the gruesome predicate's pruned tree (projective-class difference, §7). -/
def difference (L : Language) (w : State C) : Prop :=
  (Q.projection (State.pruned L .gruesome) w).beyond (Q.projection (State.pruned L .referent) w)

/-- The portion of report `K`'s projection concerning instances outside the boundary. -/
def outside (K : State C → C → Prop) (w : State C) : Prop := Hyp (fun c => (Q.projection K w).cls c ∧ ¬ w.T c) (K w)
end Question

/-! ## 7.3 Preparatory Lemmas

Auxiliary lemmas for the proof of the main theorem; may be skipped on a first reading. -/

namespace State
variable {L : Language} {w : State C} {c : C} {g b : Prop} {h : ¬ (g ∧ b)}

/-- In either language, the mentioned predicate and the rival predicate are mutually exclusive. -/
theorem apart (L : Language) (w : State C) (c : C) : ¬ (w.ref L c ∧ w.other L c) := by
  cases L
  · exact w.incompatible c
  · rintro ⟨h₁, h₂⟩
    by_cases hT : w.T c
    · exact w.incompatible c ⟨(gruesome_inside hT).mp h₁, (gruesome_inside hT).mp h₂⟩
    · exact w.incompatible c ⟨(gruesome_outside hT).mp h₂, (gruesome_outside hT).mp h₁⟩

/-- 𝒜 (the two colours are mutually exclusive) holds in either language. -/
theorem background (L : Language) (w : State C) (c : C) : 𝒜.toCtx (valOf (w.interp L) c) := by
  simp only [CtxB.toCtx, 𝒜, valOf, reading, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  exact Classical.not_and_iff_not_or_not.mp (w.apart L c)

theorem written_referent (hx : w.E c) : w.written L .referent c ↔ w.ref L c := by
  refine (imp_congr_left (ante_holds.trans (iff_true_intro hx))).trans (true_implies _ ▸ ?_)
  simp only [Reported.body, ← evalD_iff]
  simp [evalD, evalC, Lit.eval, valOf, reading]

theorem written_gruesome (hx : w.E c) : w.written L .gruesome c ↔ Gruesome w.T (w.ref L) (w.other L) c := by
  refine (imp_congr_left (ante_holds.trans (iff_true_intro hx))).trans (true_implies _ ▸ ?_)
  simp only [Reported.body, ← evalD_iff]
  simp [cons, evalD, evalC, Lit.eval, valOf, reading, Gruesome]

/-- The mentioned predicate's report is unpruned (Part 4 `referent_unpruned`). -/
theorem pruned_referent (hx : w.E c) : w.pruned L .referent c ↔ w.ref L c := by
  rw [pruned, Reported.body, referent_unpruned]
  simp [outHolds, nameHolds, valOf_pos, reading, hx]

/-- The gruesome predicate's report is pruned to "inside the boundary and the mentioned predicate" (Part 4 `grue_pruned`). -/
theorem pruned_gruesome (hx : w.E c) : w.pruned L .gruesome c ↔ w.T c ∧ w.ref L c := by
  rw [pruned, Reported.body, grue_pruned]
  simp [outHolds, nameHolds, valOf_pos, reading, hx]

/-- Inside the boundary, the mentioned predicate of either language coincides with green. -/
theorem ref_inside (hT : w.T c) : w.ref L c ↔ w.G c := by
  cases L
  · exact .rfl
  · exact gruesome_inside hT

/-- Hence the pruned trees of the two languages say the same thing (§5.1). -/
theorem pruned_gruesome_green (L : Language) (w : State C) (c : C) (hx : w.E c) : w.pruned L .gruesome c ↔ w.T c ∧ w.G c :=
  (pruned_gruesome hx).trans (and_congr_right ref_inside)

theorem pruned_referent_written (L : Language) (w : State C) (c : C) (hx : w.E c) :
    w.pruned L .referent c ↔ w.written L .referent c := (pruned_referent hx).trans (written_referent hx).symm

/-- Every unpruned report in either language says the same thing as either green or grue. -/
theorem written_is_green_or_grue (L : Language) (r : Reported) :
    (∀ (w : State C) c, w.E c → (w.written L r c ↔ w.G c)) ∨ ∀ (w : State C) c, w.E c → (w.written L r c ↔ w.grue c) := by
  cases L <;> cases r
  · exact .inl fun _ _ => written_referent
  · exact .inr fun _ _ => written_gruesome
  · exact .inr fun _ _ => written_referent
  · exact .inl fun _ _ hx => (written_gruesome hx).trans (green_in_GB' _ _ _ _).symm

/-- Situation agreeing with `w` everywhere except that instance `c` is recoloured according to `g` and `b`. -/
def paint (w : State C) (c : C) (g b : Prop) (h : ¬ (g ∧ b)) : State C where
  E := w.E
  T := w.T
  G := Gruesome (· = c) (fun _ => g) w.G
  B := Gruesome (· = c) (fun _ => b) w.B
  incompatible d := by
    rintro ⟨h₁, h₂⟩
    by_cases hd : d = c
    · exact h ⟨(gruesome_inside (Q := (· = c)) hd).mp h₁, (gruesome_inside (Q := (· = c)) hd).mp h₂⟩
    · exact w.incompatible d ⟨(gruesome_outside (Q := (· = c)) hd).mp h₁, (gruesome_outside (Q := (· = c)) hd).mp h₂⟩

theorem paint_only : w.OnlyColour (w.paint c g b h) c :=
  ⟨rfl, rfl, fun _ hd => gruesome_outside (Q := (· = c)) (X := fun _ => g) (Y := w.G) hd,
    fun _ hd => gruesome_outside (Q := (· = c)) (X := fun _ => b) (Y := w.B) hd⟩

theorem paint_colours : ((w.paint c g b h).G c ↔ g) ∧ ((w.paint c g b h).B c ↔ b) :=
  ⟨gruesome_inside (Q := (· = c)) (X := fun _ => g) rfl, gruesome_inside (Q := (· = c)) (X := fun _ => b) rfl⟩
end State

namespace Scene
variable {S : Scene C} {K K' : State C → C → Prop} {c : C}

/-- Two reports agreeing on emeralds have the same positive instances, negative instances, and projective class. -/
theorem congr (h : ∀ w c, w.E c → (K w c ↔ K' w c)) (c : C) :
    (S.Positive K c ↔ S.Positive K' c) ∧ (S.Negative K c ↔ S.Negative K' c) ∧
      ∀ w, (S.projection K w).cls c ↔ (S.projection K' w).cls c := by
  have p : S.Positive K c ↔ S.Positive K' c := forall_congr' fun w => imp_congr_right fun _ => and_congr_right (h w c)
  have n : S.Negative K c ↔ S.Negative K' c :=
    forall_congr' fun w => imp_congr_right fun _ => and_congr_right fun hx => not_congr (h w c hx)
  exact ⟨p, n, fun w =>
    ⟨fun ⟨⟨hE, h₁, h₂⟩, v, hv, hk⟩ => ⟨⟨hE, mt p.mpr h₁, mt n.mpr h₂⟩, v, hv, (h v c (hv.E ▸ hE)).mp hk⟩,
     fun ⟨⟨hE, h₁, h₂⟩, v, hv, hk⟩ => ⟨⟨hE, mt p.mp h₁, mt n.mp h₂⟩, v, hv, (h v c (hv.E ▸ hE)).mpr hk⟩⟩⟩

/-- An instance whose colour is settled is settled either to be green or to be non-green. -/
theorem closed (hc : ¬ S.Open c) : (Settled S.known fun w => w.G c) ∨ Settled S.known fun w => ¬ w.G c :=
  Classical.byContradiction fun h => hc ⟨fun h' => h (.inl h'), fun h' => h (.inr h')⟩
end Scene

namespace Question
variable (Q : Question C) {L : Language} {w : State C} {c : C}

/-- At least one situation is compatible with what is known, since there is a positive instance and no negative instance (Premise 1). -/
theorem known_nonempty : ∃ w, Q.known w :=
  let ⟨c, _⟩ := Q.projected.C2
  Classical.byContradiction fun h => Q.projected.C3 ⟨c, fun w hw => absurd ⟨w, hw⟩ h⟩

/-- **Ground of Σ⁺ = {Tx⁺}** (§4; §7.2 "that the sample was examined before `t` is a presupposition of the problem").
Every positive instance of green is also a positive instance of grue (Premise 2), and green and blue are mutually exclusive (Premise 3); hence it must satisfy the "inside the boundary and green" disjunct. -/
theorem inside (hc : Q.Positive State.G c) : Settled Q.known fun w => w.T c := fun w hw =>
  (Q.same_evidence c hc w hw).2.elim (·.1) fun hb => absurd ⟨(hc w hw).2, hb.2⟩ (w.incompatible c)

/-- An instance whose colour is unsettled is likewise unsettled as to whether it is grue (Premise 4). -/
theorem grue_open (hc : Q.Open c) : (¬ Settled Q.known fun w => w.grue c) ∧ ¬ Settled Q.known fun w => ¬ w.grue c := by
  obtain ⟨w, hw⟩ := Q.known_nonempty
  obtain ⟨⟨g, hg, tg, green⟩, b, hb, tb, blue⟩ := Q.free c hc w hw
  by_cases ht : w.T c
  · exact ⟨fun h => b.incompatible c ⟨(gruesome_inside (tb.mpr ht)).mp (h b hb), blue⟩,
      fun h => h g hg ((gruesome_inside (tg.mpr ht)).mpr green)⟩
  · exact ⟨fun h => g.incompatible c ⟨green, (gruesome_outside (mt tg.mp ht)).mp (h g hg)⟩,
      fun h => h b hb ((gruesome_outside (mt tb.mp ht)).mpr blue)⟩

/-- Grue has the same positive instances as green. -/
theorem positive_grue : Q.Positive State.grue c ↔ Q.Positive State.G c := by
  refine ⟨fun hg => ?_, Q.same_evidence c⟩
  by_cases ho : Q.Open c
  · exact absurd (fun w hw => (hg w hw).2) (Q.grue_open ho).1
  · rcases Scene.closed ho with h | h
    · exact fun w hw => ⟨(hg w hw).1, h w hw⟩
    · exact absurd ⟨c, fun w hw => ⟨(hg w hw).1, h w hw⟩⟩ Q.projected.C3

/-- Grue also has no negative instances. -/
theorem no_negative_grue : ¬ ∃ c, Q.Negative State.grue c := by
  rintro ⟨c, hn⟩
  by_cases ho : Q.Open c
  · exact (Q.grue_open ho).2 fun w hw => (hn w hw).2
  · obtain ⟨w, hw⟩ := Q.known_nonempty
    rcases Scene.closed ho with h | h
    · exact (hn w hw).2 (Q.same_evidence c (fun w hw => ⟨(hn w hw).1, h w hw⟩) w hw).2
    · exact Q.projected.C3 ⟨c, fun w hw => ⟨(hn w hw).1, h w hw⟩⟩

/-- Every unpruned report has the same positive instances as green and no negative instances. -/
theorem written_judged (L : Language) (r : Reported) :
    (∀ c, Q.Positive (State.written L r) c ↔ Q.Positive State.G c) ∧ ¬ ∃ c, Q.Negative (State.written L r) c := by
  rcases State.written_is_green_or_grue (C := C) L r with h | h
  · exact ⟨fun c => (Scene.congr h c).1, fun hn => Q.projected.C3 (hn.imp fun c => (Scene.congr h c).2.1.mp)⟩
  · exact ⟨fun c => (Scene.congr h c).1.trans Q.positive_grue, fun hn => Q.no_negative_grue (hn.imp fun c => (Scene.congr h c).2.1.mp)⟩

/-- **Goodman's riddle** (§2.2): so long as C1–C3 are tested on unpruned reports, both reports satisfy them. -/
theorem written_projected (L : Language) (r : Reported) : Q.Projected (State.written L r) :=
  let ⟨p, n⟩ := Q.written_judged L r
  ⟨Q.projected.C1.imp fun c hc => ⟨hc.1, mt (p c).mp hc.2.1, fun h => n ⟨c, h⟩⟩, Q.projected.C2.imp fun c => (p c).mpr, n⟩

/-- Unpruned reports suffer no restriction: their projective class consists of all emeralds that are not positive instances of green. Hence they conflict. -/
theorem written_class (L : Language) (r : Reported) :
    (Q.projection (State.written L r) w).cls c ↔ w.E c ∧ ¬ Q.Positive State.G c := by
  obtain ⟨p, n⟩ := Q.written_judged L r
  refine ⟨fun ⟨⟨hE, h, _⟩, _⟩ => ⟨hE, mt (p c).mpr h⟩, fun ⟨hE, h⟩ => ⟨⟨hE, mt (p c).mp h, fun hn => n ⟨c, hn⟩⟩, ?_⟩⟩
  -- Painting green satisfies the green report; painting green inside the boundary and blue outside satisfies the grue report
  rcases State.written_is_green_or_grue (C := C) L r with k | k
  · let v := w.paint c True False (·.2)
    exact ⟨v, State.paint_only, (k v c hE).mpr (State.paint_colours.1.mpr trivial)⟩
  · let v := w.paint c (w.T c) (¬ w.T c) fun h => h.2 h.1
    exact ⟨v, State.paint_only, (k v c hE).mpr <| (Classical.em (w.T c)).imp
      (fun h => ⟨h, State.paint_colours.1.mpr h⟩) fun h => ⟨h, State.paint_colours.2.mpr h⟩⟩

/-- The mentioned predicate's report still satisfies C1–C3 after pruning. -/
theorem referent_projected (L : Language) : Q.Projected (State.pruned L .referent) := by
  have e := fun c => Scene.congr (S := Q.toScene) (State.pruned_referent_written L) c
  obtain ⟨c₁, c₂, c₃⟩ := Q.written_projected L .referent
  exact ⟨c₁.imp fun c hc => ⟨hc.1, mt (e c).1.mp hc.2.1, mt (e c).2.1.mp hc.2.2⟩, c₂.imp fun c => (e c).1.mpr,
    fun hn => c₃ (hn.imp fun c => (e c).2.1.mp)⟩

theorem referent_class : (Q.projection (State.pruned L .referent) w).cls c ↔ w.E c ∧ ¬ Q.Positive State.G c :=
  ((Scene.congr (State.pruned_referent_written L) c).2.2 w).trans (Q.written_class L .referent)

/-- The pruned tree has the same positive instances as green. -/
theorem positive_pruned : Q.Positive (State.pruned L .gruesome) c ↔ Q.Positive State.G c :=
  (Scene.congr (State.pruned_gruesome_green L) c).1.trans
    ⟨fun h w hw => ⟨(h w hw).1, (h w hw).2.2⟩, fun h w hw => ⟨(h w hw).1, Q.inside h w hw, (h w hw).2⟩⟩

/-- The negative instances of the pruned tree are those instances settled to be emeralds outside the boundary. -/
theorem negative_pruned : Q.Negative (State.pruned L .gruesome) c ↔ Settled Q.known fun w => w.E c ∧ ¬ w.T c := by
  refine (Scene.congr (State.pruned_gruesome_green L) c).2.1.trans
    ⟨fun hn w hw => ⟨(hn w hw).1, fun ht => ?_⟩, fun h w hw => ⟨(h w hw).1, fun hp => (h w hw).2 hp.1⟩⟩
  by_cases ho : Q.Open c
  · obtain ⟨⟨v, hv, tv, green⟩, _⟩ := Q.free c ho w hw
    exact (hn v hv).2 ⟨tv.mpr ht, green⟩
  · rcases Scene.closed ho with h | h
    · exact (hn w hw).2 ⟨ht, h w hw⟩
    · exact Q.projected.C3 ⟨c, fun w hw => ⟨(hn w hw).1, h w hw⟩⟩

/-- **§4: "the projective class of the pruned tree is effectively restricted by C3 to the part up to `t`."** -/
theorem pruned_class (hw : Q.known w) :
    (Q.projection (State.pruned L .gruesome) w).cls c ↔ (w.E c ∧ ¬ Q.Positive State.G c) ∧ w.T c := by
  constructor
  · rintro ⟨⟨hE, hp, _⟩, v, o, hk⟩
    exact ⟨⟨hE, mt Q.positive_pruned.mpr hp⟩, o.T ▸ ((State.pruned_gruesome (o.E ▸ hE)).mp hk).1⟩
  · rintro ⟨⟨hE, hp⟩, ht⟩
    let v := w.paint c True False (·.2)
    exact ⟨⟨hE, mt Q.positive_pruned.mp hp, fun hn => (Q.negative_pruned.mp hn w hw).2 ht⟩, v, State.paint_only,
      (State.pruned_gruesome_green L v c hE).mpr ⟨ht, State.paint_colours.1.mpr trivial⟩⟩

/-- Nothing outside the boundary is a positive instance of green. -/
theorem outside_not_positive (hw : Q.known w) (ht : ¬ w.T c) : ¬ Q.Positive State.G c := fun h => ht (Q.inside h w hw)

/-- **§4: "the pruned tree—as a projection of green with a restricted projective class—is subsumed under the projection of green."** -/
theorem pruned_restricts (hw : Q.known w) :
    Restricts (Q.projection (State.pruned L .gruesome) w) (Q.projection (State.pruned L .referent) w) where
  narrower _ hc := Q.referent_class.mpr ((Q.pruned_class hw).mp hc).1
  same _ hc :=
    let ⟨⟨hE, _⟩, ht⟩ := (Q.pruned_class hw).mp hc
    (State.pruned_gruesome hE).trans ((and_iff_right ht).trans (State.pruned_referent hE).symm)

/-- **Reduction of the question** (§5): the difference between the two projections is just extending the mentioned predicate beyond the boundary. -/
theorem difference_is_extension (hw : Q.known w) : Q.difference L w ↔ w.extension L := by
  constructor
  · intro h c hE ht
    exact (State.pruned_referent hE).mp (h c ⟨Q.referent_class.mpr ⟨hE, Q.outside_not_positive hw ht⟩,
      fun hc => ht ((Q.pruned_class hw).mp hc).2⟩)
  · rintro h c ⟨hc, hn⟩
    have hc' := Q.referent_class.mp hc
    exact (State.pruned_referent hc'.1).mpr (h c hc'.1 fun ht => hn ((Q.pruned_class hw).mpr ⟨hc', ht⟩))

/-- Whether the mentioned predicate may be extended beyond the boundary is settled neither as true nor as false by what is known (Premise 5).
The same holds when any condition `A` that holds whenever every emerald inside the boundary is green is added. -/
theorem extension_open (h : Q.Extendable L) {A : State C → Prop}
    (inner : ∀ w, Q.known w → (∀ c, w.E c → w.T c → w.G c) → A w) :
    Humean (fun w => Q.known w ∧ A w) (State.extension L) :=
  let ⟨⟨w, hw, all, _⟩, v, hv, green, _, hE, ht, other⟩ := h
  -- In `v`, an emerald outside the boundary fails the mentioned predicate, so extension fails; in `w`, the mentioned hypothesis holds, so extension holds
  ⟨fun hs => other (hs v ⟨hv, inner v hv green⟩ _ hE ht),
   fun hs => hs w ⟨hw, inner w hw fun d hE hT => (State.ref_inside hT).mp (all d hE)⟩ fun d hE _ => all d hE⟩

/-- **That difference is the object of Hume's question** (§5). Even if every prediction of the pruned tree is granted in addition to what is known, it is settled neither as true nor as false. -/
theorem difference_is_humean (h : Q.Extendable L) :
    Humean (fun w => Q.known w ∧ (Q.projection (State.pruned L .gruesome) w).claim) (Q.difference L) := by
  -- Whenever every emerald inside the boundary is green, every prediction of the pruned tree is true
  obtain ⟨h₁, h₂⟩ := Q.extension_open h (A := fun w => (Q.projection (State.pruned L .gruesome) w).claim)
    fun w hw green d hd =>
      let ⟨⟨hE, _⟩, hT⟩ := (Q.pruned_class hw).mp hd
      (State.pruned_gruesome_green L w d hE).mpr ⟨hT, green d hE hT⟩
  exact ⟨fun hs => h₁ fun w hw => (Q.difference_is_extension hw.1).mp (hs w hw),
    fun hs => h₂ fun w hw he => hs w hw ((Q.difference_is_extension hw.1).mpr he)⟩
end Question

/-! ## 7.4 Main Theorem -/

/-- **The argument of §§2.2–5.1**.
Holds in the exact same form in both the green–blue language (mentioned predicate: green; gruesome predicate: grue) and the grue–bleen language (mentioned predicate: grue; gruesome predicate: green) (§5.1).
`w` ranges over situations compatible with what is known. -/
theorem argument (Q : Question C) (L : Language) :
    -- 1. Riddle (§2.2): unpruned, both reports satisfy C1–C3.
    --    Yet if there is an emerald outside the boundary, the predictions of the two projections are incompatible
    ((∀ r, Q.Projected (State.written L r)) ∧
      ∀ w, Q.known w → (∃ c, w.E c ∧ ¬ w.T c) →
        ¬ ((Q.projection (State.written L .referent) w).claim ∧ (Q.projection (State.written L .gruesome) w).claim)) ∧
    -- 2. Pruning (§4 F1–F5): every positive instance lies in a positive-instance situation satisfying Σ⁺ = {Tx⁺}. Under that Σ⁺, Projection Analysis
    --    leaves the mentioned report intact and prunes the gruesome report to "inside the boundary and the mentioned predicate"
    ((∀ r c, Q.Positive (State.written L r) c →
        ∃ s : Situation 𝒜.toCtx, s.Satisfies (Sig.map RowB.toRow) ∧
          ∀ P, s.Est P ↔ Settled Q.known fun w => P (valOf (w.interp L) c)) ∧
      ∀ (w : State C) c, w.E c →
        (w.pruned L .referent c ↔ w.ref L c) ∧ (w.pruned L .gruesome c ↔ w.T c ∧ w.ref L c)) ∧
    -- 3. Lifespan (§3.2.2, §4): C1–C3 are tested on the pruned reports. Negative instances of the gruesome pruned tree are instances settled to be emeralds outside the boundary.
    --    So long as there are none, the pruned tree satisfies C1–C3; if even one exists, C3 fails
    ((∀ c, Q.Negative (State.pruned L .gruesome) c ↔ Settled Q.known fun w => w.E c ∧ ¬ w.T c) ∧
      (Q.Projected (State.pruned L .gruesome) ↔ ¬ ∃ c, Q.Negative (State.pruned L .gruesome) c)) ∧
    -- 4. Subsumption (§4): the projective class of the gruesome pruned tree is just the inside-boundary portion of the mentioned predicate's projective class,
    --    where it says the same thing as the mentioned predicate. Hence it is subsumed under the projection of the mentioned predicate, and no conflicting predictions arise
    (∀ w, Q.known w →
      (∀ c, (Q.projection (State.pruned L .gruesome) w).cls c ↔ (Q.projection (State.pruned L .referent) w).cls c ∧ w.T c) ∧
      Restricts (Q.projection (State.pruned L .gruesome) w) (Q.projection (State.pruned L .referent) w) ∧
      ((Q.projection (State.pruned L .referent) w).claim → (Q.projection (State.pruned L .gruesome) w).claim)) ∧
    -- 5. Reduction (§5): the difference between the two projections is just extending the mentioned predicate beyond the boundary
    (∀ w, Q.known w →
      ((Q.projection (State.pruned L .referent) w).claim ↔
        (Q.projection (State.pruned L .gruesome) w).claim ∧ Q.difference L w) ∧
      (Q.difference L w ↔ w.extension L)) ∧
    -- The remaining two clauses also use Premise 5
    (Q.Extendable L →
      -- 6. Hume's question (§5): that difference is settled neither as true nor as false by what is known, even if every prediction of the pruned tree is granted;
      --    that is, it is neither established nor deducible
      Humean (fun w => Q.known w ∧ (Q.projection (State.pruned L .gruesome) w).claim) (Q.difference L) ∧
      -- 7. Closure (§5): hence any answer to Hume's question closes the gap in tandem (regardless of what laws "justification" obeys)
      ∀ J, (∀ r, Q.Answered (State.pruned L r) J) → J (Q.difference L)) := by
  refine ⟨⟨Q.written_projected L, ?_⟩, ⟨fun r c hc => ?_, fun w c hE => ⟨State.pruned_referent hE, State.pruned_gruesome hE⟩⟩,
    ⟨fun c => Q.negative_pruned, fun h => h.C3, fun h => ⟨?_, Q.projected.C2.imp fun c => Q.positive_pruned.mpr, h⟩⟩,
    fun w hw => ⟨fun c => (Q.pruned_class hw).trans (and_congr_left' Q.referent_class.symm), Q.pruned_restricts hw,
      (Q.pruned_restricts hw).subsumed⟩,
    fun w hw => ⟨(Q.pruned_restricts hw).splits, Q.difference_is_extension hw⟩,
    fun h => ⟨Q.difference_is_humean h, fun J a => a .referent (Q.referent_projected L)
      (fun w c => ¬ (Q.projection (State.pruned L .gruesome) w).cls c) (Q.difference_is_humean h).weaken⟩⟩
  · rintro w hw ⟨c, hE, ht⟩ ⟨h₁, h₂⟩
    have new : ∀ r, (Q.projection (State.written L r) w).cls c := fun r =>
      (Q.written_class L r).mpr ⟨hE, Q.outside_not_positive hw ht⟩
    exact w.apart L c ⟨(State.written_referent hE).mp (h₁ c (new _)),
      (gruesome_outside ht).mp ((State.written_gruesome hE).mp (h₂ c (new _)))⟩
  · obtain ⟨s, hs⟩ := settled_situation (𝒜 := 𝒜.toCtx) (I := fun w : State C => w.interp L) (x := c) Q.known_nonempty
      fun w => w.background L c
    refine ⟨s, fun row hrow => ?_, hs⟩
    cases List.mem_singleton.mp hrow
    exact (hs _).mpr fun w hw => valOf_pos.mpr (Q.inside (((Q.written_judged L r).1 c).mp hc) w hw)
  · exact Q.projected.C1.imp fun c hc => ⟨hc.1, mt Q.positive_pruned.mp hc.2.1, fun hn => h ⟨c, hn⟩⟩

/-- Both pruned reports have positive instances at the time of projection (§3.2.2: "C2 holds for the pruned tree, not for h"). -/
theorem pruned_has_positive (Q : Question C) (L : Language) (r : Reported) : ∃ c, Q.Positive (State.pruned L r) c := by
  cases r
  · exact (Q.referent_projected L).C2
  · exact Q.projected.C2.imp fun _ => Q.positive_pruned.mpr

/-! ## 7.5 Where Prior Pruning Does the Work (§5, §7.4)

Applying the same answer to Hume's question to unpruned reports fails to close the question and justifies incompatible predictions alike.
Applying it to the pruned reports avoids this. Thus the argument above cannot bypass pruning.

That all five premises are jointly satisfiable (consistent) is shown by `premises_are_possible` in `Time.lean`. -/

/-- For an unpruned report, the outside-boundary part of its projection is extending the mentioned predicate (for the mentioned report) or the rival predicate (for the gruesome report) beyond the boundary. -/
theorem Question.outside_written (Q : Question C) {L : Language} {w : State C} (hw : Q.known w) :
    (Q.outside (State.written L .referent) w ↔ w.extension L) ∧ (Q.outside (State.written L .gruesome) w ↔ w.rival L) := by
  have cut : ∀ r, Q.outside (State.written L r) w ↔ ∀ c, w.E c → ¬ w.T c → w.written L r c := fun r =>
    ⟨fun h c hE ht => h c ⟨(Q.written_class L r).mpr ⟨hE, Q.outside_not_positive hw ht⟩, ht⟩,
     fun h c hc => h c ((Q.written_class L r).mp hc.1).1 hc.2⟩
  exact ⟨(cut _).trans <| forall_congr' fun _ => forall_congr' fun hE => forall_congr' fun _ => State.written_referent hE,
    (cut _).trans <| forall_congr' fun _ => forall_congr' fun hE => forall_congr' fun ht =>
      (State.written_gruesome hE).trans (gruesome_outside ht)⟩

/-- **Without pruning, the question does not close.** Applying an answer to unpruned reports justifies both extending the mentioned predicate beyond the boundary
and extending the rival predicate beyond the boundary; the two are incompatible whenever there is an emerald outside the boundary. -/
theorem without_pruning (Q : Question C) (h : ∀ L, Q.Extendable L) (L : Language) :
    (∀ J, (∀ r, Q.Answered (State.written L r) J) → ∀ r, J (Q.outside (State.written L r))) ∧
    (∀ w, Q.known w → (Q.outside (State.written L .referent) w ↔ w.extension L) ∧
      (Q.outside (State.written L .gruesome) w ↔ w.rival L)) ∧
    ∀ w : State C, (∃ c, w.E c ∧ ¬ w.T c) → ¬ (w.extension L ∧ w.rival L) := by
  have open₁ : ∀ L, Humean Q.known (State.extension L) := fun L =>
    (Q.extension_open (h L) (A := fun _ => True) fun _ _ _ => trivial).weaken
  -- Extending the rival predicate is extending the mentioned predicate in the opposite language (§5.1)
  have open₂ : Humean Q.known (State.rival L) := by
    have swap : ∃ L', ∀ w : State C, w.rival L ↔ w.extension L' := by
      cases L
      · exact ⟨.GB', fun w => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hT => (gruesome_outside hT).symm⟩
      · exact ⟨.GB, fun w => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hT => gruesome_outside hT⟩
    obtain ⟨L', e⟩ := swap
    exact ⟨fun hs => (open₁ L').1 fun w hw => (e w).mp (hs w hw), fun hs => (open₁ L').2 fun w hw hd => hs w hw ((e w).mpr hd)⟩
  have open' : ∀ r, Humean Q.known (Q.outside (State.written L r)) := by
    intro r
    cases r
    · exact ⟨fun hs => (open₁ L).1 fun w hw => (Q.outside_written hw).1.mp (hs w hw),
        fun hs => (open₁ L).2 fun w hw hd => hs w hw ((Q.outside_written hw).1.mpr hd)⟩
    · exact ⟨fun hs => open₂.1 fun w hw => (Q.outside_written hw).2.mp (hs w hw),
        fun hs => open₂.2 fun w hw hd => hs w hw ((Q.outside_written hw).2.mpr hd)⟩
  exact ⟨fun J a r => a r (Q.written_projected L r) (fun w c => ¬ w.T c) (open' r), fun w hw => Q.outside_written hw,
    fun w ⟨c, hE, ht⟩ ⟨h₁, h₂⟩ => w.apart L c ⟨h₁ c hE ht, h₂ c hE ht⟩⟩

/-- **After pruning, an answer never forces justification of the rival.** There exists a justification predicate `J` answering Hume's question
that justifies neither extending the rival predicate beyond the boundary nor a contradiction.
Whether the rival extension is justified depends on which language is adopted (§6.1). -/
theorem answer_never_forces_rival (Q : Question C) (L : Language) (h : Q.Extendable L) :
    ∃ J, (∀ r, Q.Answered (State.pruned L r) J) ∧ ¬ J (State.rival L) ∧ ¬ J fun _ => False := by
  obtain ⟨⟨w, hw, all, c, hE, ht⟩, _⟩ := h
  -- Take a situation `w` in which the mentioned hypothesis is true, and define `J P` as `P w`
  refine ⟨fun P => P w, fun r _ R _ d hd => ?_, fun h' => w.apart L c ⟨all c hE, h' c hE ht⟩, id⟩
  cases r with
  | referent => exact (State.pruned_referent hd.1.1.1).mpr (all d hd.1.1.1)
  | gruesome =>
    obtain ⟨⟨hE', _⟩, hT⟩ := (Q.pruned_class hw).mp hd.1
    exact (State.pruned_gruesome hE').mpr ⟨hT, all d hE'⟩

end Grue
