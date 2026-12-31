/-!
# Part 1: The Riddle Itself (§2.2)

This file sets out the New Riddle of Induction in ordinary predicate logic, without invoking
Projection Analysis. Its purpose is to make explicit which premises generate the problem
situation described in §2.2.
-/

namespace Grue

variable {U : Type}

/-! ## 1.1 Predicates and hypotheses -/

/-- §2.2: A gruesome predicate `(Qx ∧ Xx) ∨ (¬Qx ∧ Yx)`.
Instantiating `Q` with "examined before t", `X` with green, and `Y` with blue yields grue. -/
def Gruesome (Q X Y : U → Prop) (x : U) : Prop := (Q x ∧ X x) ∨ (¬ Q x ∧ Y x)

/-- §2.1: A hypothesis `∀x(φx → ψx)`, where `φ` is the antecedent content and `ψ` is the consequent content. -/
def Hyp (φ ψ : U → Prop) : Prop := ∀ x, φ x → ψ x

/-- Inside the boundary (where `Q` holds), a gruesome predicate agrees with the original predicate `X`. -/
theorem gruesome_inside {Q X Y : U → Prop} {x : U} (h : Q x) :
    Gruesome Q X Y x ↔ X x :=
  ⟨fun g => g.elim (·.2) (fun g => absurd h g.1), fun hx => .inl ⟨h, hx⟩⟩

/-- Outside the boundary, a gruesome predicate agrees with `Y`. -/
theorem gruesome_outside {Q X Y : U → Prop} {x : U} (h : ¬ Q x) :
    Gruesome Q X Y x ↔ Y x :=
  ⟨fun g => g.elim (fun g => absurd g.1 h) (·.2), fun hy => .inr ⟨h, hy⟩⟩

/-! ## 1.2 Boundary time `t` and time of projection `o` -/

section Time
variable {τ : Type} [LE τ] [LT τ] [Std.IsLinearOrder τ] [Std.LawfulOrderLT τ]

/-- "x is examined at or before s", where `exam x r` means "x is examined at time r
(sufficiently to determine its colour)". Non-strict inequality `r ≤ s` includes `s` itself. -/
def SeenBy (exam : U → τ → Prop) (s : τ) (x : U) : Prop := ∃ r, r ≤ s ∧ exam x r

omit [LT τ] [Std.LawfulOrderLT τ] in
/-- §2.2: Given `t ≥ o` (where `o` is the time of projection), every piece of evidence
examined up to `o` falls within "examined before `t`". -/
theorem evidence_inside {exam : U → τ → Prop} {o t : τ} (hot : o ≤ t) {x : U}
    (h : SeenBy exam o x) : SeenBy exam t x :=
  let ⟨r, hr, hx⟩ := h
  ⟨r, Std.le_trans hr hot, hx⟩

omit [LT τ] [Std.LawfulOrderLT τ] in
/-- §2.2: On the available evidence, the report of green and the report of grue always hold
together (Goodman's parallel evidence statement). -/
theorem same_evidence {exam : U → τ → Prop} {o t : τ} (hot : o ≤ t) (G B : U → Prop)
    {x : U} (h : SeenBy exam o x) :
    Gruesome (SeenBy exam t) G B x ↔ G x :=
  gruesome_inside (evidence_inside hot h)

/-- §2.2: Otherwise, the evidence may contain instances on which being green and being grue
diverge. Whenever `t < o`, such a situation can indeed be constructed; hence `t ≥ o` is indispensable. -/
theorem boundary_needed {o t : τ} (hto : t < o) :
    ∃ (exam : Unit → τ → Prop) (G B : Unit → Prop) (x : Unit),
      SeenBy exam o x ∧ G x ∧ ¬ Gruesome (SeenBy exam t) G B x :=
  ⟨fun _ r => r = o, fun _ => True, fun _ => False, (),
    ⟨o, Std.le_refl o, rfl⟩, trivial,
    fun g => g.elim
      (fun ⟨⟨_, hr, e⟩, _⟩ => absurd (e ▸ hr) (Std.not_le.mpr hto))
      (·.2)⟩


end Time

/-! ## 1.3 Conflicting predictions -/

/-- §2.2: Any predicate placed in position `Y` can be predicted at will.
For an instance `a` outside the boundary, the gruesome hypothesis predicts `Y a` for arbitrary `Y`. -/
theorem arbitrary_prediction {E Q X Y : U → Prop}
    (h : Hyp E (Gruesome Q X Y)) {a : U} (ha : E a) (hq : ¬ Q a) : Y a :=
  (gruesome_outside hq).mp (h a ha)

/-- §2.2: Conflict between the green hypothesis and the grue hypothesis, derived from two premises:
* `hXY`: `X` and `Y` are mutually exclusive (explicitly stated in the paper);
* `hnew`: there is an instance of `E` outside the boundary (left implicit in the paper, but required
  for the riddle to arise, as the next theorem shows). -/
theorem conflict {E Q X Y : U → Prop}
    (hXY : ∀ x, ¬ (X x ∧ Y x)) (hnew : ∃ a, E a ∧ ¬ Q a) :
    ¬ (Hyp E X ∧ Hyp E (Gruesome Q X Y)) :=
  fun ⟨h₁, h₂⟩ =>
    let ⟨a, ha, hq⟩ := hnew
    hXY a ⟨h₁ a ha, arbitrary_prediction h₂ ha hq⟩

/-- If no instance of `E` lies outside the boundary, the two hypotheses are equivalent and no
conflict arises. Thus the existence of an emerald not examined before `t` is a necessary condition
for the riddle. -/
theorem no_conflict_without_new_instance {E Q X Y : U → Prop}
    (hall : ∀ x, E x → Q x) :
    Hyp E X ↔ Hyp E (Gruesome Q X Y) :=
  ⟨fun h x hx => (gruesome_inside (hall x hx)).mpr (h x hx),
   fun h x hx => (gruesome_inside (hall x hx)).mp (h x hx)⟩

end Grue
