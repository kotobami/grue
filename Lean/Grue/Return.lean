import Grue.Analysis
/-!
# Part 5: Meaning of the Pruned Tree and Reduction of the Question (§4 end, §5, §5.1, §6.1)

Reinterprets the computational results of Part 4 as ordinary predicate-logic hypotheses and
formalises the paper's main philosophical conclusions.
-/

namespace Grue

/-! ## 5.1 Bridging computation and predicate logic -/

section Bridge
variable {A U : Type}

open Classical in
/-- Valuation determined by individual `x` under interpretation `I` of the atomic predicates. -/
noncomputable def valOf (I : A → U → Prop) (x : U) : Val A := fun a => decide (I a x)

theorem valOf_pos {I : A → U → Prop} {x : U} {a : A} : (Lit.pos a).holds (valOf I x) ↔ I a x := by
  simp [Lit.holds, valOf]


/-- **Why valuation-level computation suffices** (§3.1.1: universal closure of equivalence in (I)):
Γ-equivalence over valuations coincides with equivalence for every individual in every world
satisfying Γ. -/
theorem gequiv_iff_all_structures (Γ : Ctx A) (P S : DNF A) :
    GEquiv Γ P S ↔ ∀ (U : Type) (I : A → U → Prop), (∀ x, Γ (valOf I x)) →
      ∀ x, P.holds (valOf I x) ↔ S.holds (valOf I x) := by
  constructor
  · exact fun h U I hI x => h _ (hI x)
  · intro h v hv
    have e : valOf (fun a (_ : Unit) => v a = true) () = v := by
      funext a; simp [valOf]
    have := h Unit (fun a _ => v a = true) (fun x => by cases x; rw [e]; exact hv) ()
    rwa [e] at this

end Bridge

/-! ### Reading the output of Projection Analysis

`analyze` returns a list of syntactic symbols. Here we fix once and for all what that output
asserts of an individual in a possible world; every subsequent claim about pruned reports goes
through this reading. -/

section Output
variable {A U : Type}

/-- Case `c` holds of `x` under interpretation `I` (when multiple names are joined by `△`, all names hold). -/
def nameHolds (I : A → U → Prop) (c : List (CaseL A)) (x : U) : Prop := ∀ n ∈ c, ∀ l ∈ n, l.holds (valOf I x)

/-- **What the output (core formula) of Projection Analysis asserts of `x`**: whenever `x`
satisfies the antecedent cell of a branch, it satisfies at least one consequent cell of that
branch. When nothing is projected (`∅`), nothing is asserted. -/
def outHolds (I : A → U → Prop) (out : List (List (CaseL A) × List (List (CaseL A)))) (x : U) : Prop :=
  ∀ b ∈ out, nameHolds I b.1 x → ∃ c ∈ b.2, nameHolds I c x

/-- Whenever `x` satisfies `𝒜`, reading a cell via its names agrees with reading the case itself. -/
theorem nameHolds_iff {Γ : Ctx A} {I : A → U → Prop} {x : U} (hΓ : Γ (valOf I x)) {c : Cell A} (ok : NamesOK Γ c)
    (possible : ∃ v, Γ v ∧ (toCase c.lits).holds v) : nameHolds I c.names x ↔ (toCase c.lits).holds (valOf I x) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exists_name (toCase_finite c.lits) possible
    obtain ⟨s, hs, rfl⟩ := (ok n).mp hn
    exact (hn.eqv _ hΓ).mp (h s hs)
  · exact fun h s hs => (((ok _).mpr ⟨s, hs, rfl⟩).eqv _ hΓ).mpr h

/-- **Reading the output is independent of how pruning is computed**: for any pruning order
under the abstract procedure (`Run` in Part 2(g)), what is read from the surviving cell pairs `V`
agrees with `outHolds` on `analyze` (given `hx`: `x` satisfies `𝒜`). -/
theorem outHolds_iff_run [DecidableEq A] [Atoms A] {𝒜 : CtxB A} {Sig : List (RowB A)} {φ ψ : DNFL A}
    {V : Case A → Case A → Prop} (h : Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V)
    {I : A → U → Prop} {x : U} (hx : 𝒜.toCtx (valOf I x)) :
    outHolds I (analyze 𝒜 Sig φ ψ) x ↔
      ∀ a, (∃ c, V a c) → a.holds (valOf I x) → ∃ c, V a c ∧ c.holds (valOf I x) := by
  have facts : ∀ b, b ∈ analyzeCells 𝒜 Sig φ ψ →
      (nameHolds I b.ante.names x ↔ (toCase b.ante.lits).holds (valOf I x)) ∧
      ∀ y, y ∈ b.cons → (toCase b.ante.lits).holds (valOf I x) →
        (nameHolds I y.names x ↔ (toCase y.lits).holds (valOf I x)) := fun b hb => by
    obtain ⟨_, ha, e⟩ := mem_analyzeCells.mp hb
    obtain ⟨pa, na⟩ := (twoStage_correct 𝒜 _).2 _ ha
    refine ⟨nameHolds_iff hx na pa, fun y hy hh => ?_⟩
    rw [e] at hy
    obtain ⟨py, ny⟩ := (twoStage_correct _ _).2 _ (List.mem_filter.mp hy).1
    exact nameHolds_iff (by simp only [CtxB.toCtx, Bool.and_eq_true, evalC_iff]; exact ⟨hx, hh⟩) ny py
  -- Branches sharing the same antecedent cell have the same consequent
  have same : ∀ b b', b ∈ analyzeCells 𝒜 Sig φ ψ → b' ∈ analyzeCells 𝒜 Sig φ ψ →
      toCase b'.ante.lits = toCase b.ante.lits → ∀ y, y ∈ b'.cons → y ∈ b.cons := fun b b' hb hb' eq y hy => by
    obtain ⟨_, _, e⟩ := mem_analyzeCells.mp hb
    obtain ⟨_, _, e'⟩ := mem_analyzeCells.mp hb'
    have hctx : (fun v => 𝒜 v && evalC v b'.ante.lits) = fun v => 𝒜 v && evalC v b.ante.lits :=
      funext fun v => congrArg (𝒜 v && ·) (Bool.eq_iff_iff.mpr (by rw [evalC_iff, evalC_iff, eq]))
    have happ : toCase (b'.ante.lits ++ y.lits) = toCase (b.ante.lits ++ y.lits) := Case.ext fun l => by
      have : l ∈ b'.ante.lits ↔ l ∈ b.ante.lits := iff_of_eq (congrFun eq l)
      exact List.mem_append.trans ((or_congr_left this).trans List.mem_append.symm)
    rw [e', hctx] at hy
    rw [e]
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hy
    refine List.mem_filter.mpr ⟨h₁, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, clashB_iff] at h₂ ⊢
    rwa [happ] at h₂
  simp only [Run.iff_analyze h]
  constructor
  · rintro H _ ⟨_, b, hb, rfl, _⟩ ha
    obtain ⟨f₁, f₂⟩ := facts b hb
    obtain ⟨_, hc, hn⟩ := H (b.ante.names, b.cons.map (·.names)) (List.mem_map.mpr ⟨b, hb, rfl⟩) (f₁.mpr ha)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
    exact ⟨_, ⟨b, hb, rfl, y, hy, rfl⟩, (f₂ y hy ha).mp hn⟩
  · rintro H _ hb' hn
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨f₁, f₂⟩ := facts b hb
    have ha := f₁.mp hn
    obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil _ (mem_analyzeCells.mp hb).1
    obtain ⟨_, ⟨b', hb'', e, y, hy, rfl⟩, hh⟩ := H _ ⟨_, b, hb, rfl, y₀, hy₀, rfl⟩ ha
    have hy' := same b b' hb hb'' e y hy
    exact ⟨_, List.mem_map.mpr ⟨y, hy', rfl⟩, (f₂ y hy' ha).mpr hh⟩
end Output
section
variable {U : Type}
open Lit Sym

/-- Interpretation of §2.2: `E` = emerald, `T` = `Q`, `fst` = `X`, `snd` = `Y`. -/
def reading (E Q X Y : U → Prop) : Sym → U → Prop
  | .E => E | .T => Q | .fst => X | .snd => Y

theorem ante_holds {E Q X Y : U → Prop} {x : U} :
    (toDNF ante).holds (valOf (reading E Q X Y) x) ↔ E x := by
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
    cases List.mem_singleton.mp hl
    exact valOf_pos.mp (h _ (.head _))
  · intro h
    refine ⟨_, ⟨_, .head _, rfl⟩, fun l hl => ?_⟩
    cases List.mem_singleton.mp hl
    exact valOf_pos.mpr h



/-! ## 5.2 Grafting (§3.1.5) -/


/-- Constructs and conjoins branches from a list of cell pairs. -/
def graftPairs (ps : List ((U → Prop) × (U → Prop))) : Prop :=
  ∀ c, c ∈ ps → ∀ x, c.1 x → ∃ d, d ∈ ps ∧ d.1 = c.1 ∧ d.2 x

/-- All cell pairs formed from antecedent cells `φs` and consequent cells `ψs`. -/
def cellPairs (φs ψs : List (U → Prop)) : List ((U → Prop) × (U → Prop)) :=
  φs.flatMap fun p => ψs.map fun q => (p, q)

theorem mem_cellPairs {φs ψs : List (U → Prop)} {c : (U → Prop) × (U → Prop)} :
    c ∈ cellPairs φs ψs ↔ c.1 ∈ φs ∧ c.2 ∈ ψs := by
  simp only [cellPairs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩; exact ⟨hp, hq⟩
  · exact fun ⟨h₁, h₂⟩ => ⟨c.1, h₁, c.2, h₂, rfl⟩

/-- §3.1.5: Mutual translatability — grafting the positive-instance content in cell-pair
notation yields a hypothesis equivalent to the original tree, provided there is at least one
consequent cell (`hψ`). -/
theorem graft_cellPairs {φs ψs : List (U → Prop)} (hψ : ψs ≠ []) :
    graftPairs (cellPairs φs ψs) ↔ ∀ x, (∃ p, p ∈ φs ∧ p x) → ∃ q, q ∈ ψs ∧ q x := by
  obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil ψs hψ
  constructor
  · rintro h x ⟨p, hp, hx⟩
    obtain ⟨d, hd, _, hdx⟩ := h (p, q₀) (mem_cellPairs.mpr ⟨hp, hq₀⟩) x hx
    exact ⟨d.2, (mem_cellPairs.mp hd).2, hdx⟩
  · intro h c hc x hx
    obtain ⟨q, hq, hqx⟩ := h x ⟨c.1, (mem_cellPairs.mp hc).1, hx⟩
    exact ⟨(c.1, q), mem_cellPairs.mpr ⟨(mem_cellPairs.mp hc).1, hq⟩, rfl, hqx⟩

/-! ## 5.3 Reading the pruned tree literally as a sentence

Read literally as a sentence, the pruned tree `∀x(Ex → (Tx ∧ Gx))` makes the strong claim that
every emerald is green and examined before `t`. However, what the paper compares are not bare
sentences but **projections** (what is predicted over which range of instances). As a projection,
C3 restricts its range to instances before `t` (`effective_class_pruned` in §5.8), so it predicts
greenness only for emeralds examined before `t`. -/

/-- The difference between the literal sentence and the projection's claim is precisely the single sentence "all emeralds are examined before `t`". -/
theorem pruned_iff_restricted_and_all_examined {E Q X : U → Prop} :
    Hyp E (fun x => Q x ∧ X x) ↔ Hyp (fun x => E x ∧ Q x) X ∧ Hyp E Q :=
  ⟨fun h => ⟨fun x hx => (h x hx.1).2, fun x hx => (h x hx).1⟩,
   fun ⟨h₁, h₂⟩ x hx => ⟨h₂ x hx, h₁ x ⟨hx, h₂ x hx⟩⟩⟩

/-- Literally read, the pruned tree entails the original grue hypothesis (illustrating §3.4: a pruned tree can be logically stronger than the original). -/
theorem pruned_implies_original {E Q X : U → Prop} (Y : U → Prop)
    (h : Hyp E fun x => Q x ∧ X x) : Hyp E (Gruesome Q X Y) :=
  fun x hx => .inl (h x hx)

end

/-! ## 5.4 Positive, negative, and undetermined instances (§3.2.1)

Following Goodman, the projective class consists of all instances falling under the antecedent
whose truth value is unsettled by prior experience. We begin by formalising settledness. -/

section Experience
variable {W U : Type}

/-- **`P` is settled by prior experience**: `P` holds in every world consistent with prior
experience (`Exp w`). Both directly experienced facts and their deductive consequences are
settled in this sense—the world-level counterpart of establishment (`⁺`) in Part 3. -/
def Settled (Exp P : W → Prop) : Prop := ∀ w, Exp w → P w

/-- Any deductive consequence of a settled proposition is settled. -/
theorem Settled.deduce {Exp P R : W → Prop} (h : Settled Exp P) (hPR : ∀ w, P w → R w) :
    Settled Exp R := fun w hw => hPR w (h w hw)

/-- **Positive instance** of `∀x(Ex → Kx)`: falls under `E` and is settled as `K`. -/
def Positive (Exp : W → Prop) (E : U → Prop) (K : W → U → Prop) (x : U) : Prop :=
  E x ∧ Settled Exp fun w => K w x

/-- **Negative instance**: falls under `E` and is settled as `¬K`. -/
def Negative (Exp : W → Prop) (E : U → Prop) (K : W → U → Prop) (x : U) : Prop :=
  E x ∧ Settled Exp fun w => ¬ K w x

/-- **Undetermined instance**: falls under `E` with truth value unsettled; the totality of undetermined instances is the **projective class** (§3.2.1). -/
def Undetermined (Exp : W → Prop) (E : U → Prop) (K : W → U → Prop) (x : U) : Prop :=
  E x ∧ (¬ Settled Exp fun w => K w x) ∧ ¬ Settled Exp fun w => ¬ K w x

/-- Every instance of `E` is exactly one of positive, negative, or undetermined (given `hExp`: at least one world is consistent with experience). -/
theorem exactly_one_of_three {Exp : W → Prop} (hExp : ∃ w, Exp w) {E : U → Prop} {K : W → U → Prop}
    {x : U} (hx : E x) :
    (Positive Exp E K x ∧ ¬ Negative Exp E K x ∧ ¬ Undetermined Exp E K x) ∨
    (¬ Positive Exp E K x ∧ Negative Exp E K x ∧ ¬ Undetermined Exp E K x) ∨
    (¬ Positive Exp E K x ∧ ¬ Negative Exp E K x ∧ Undetermined Exp E K x) := by
  obtain ⟨w, hw⟩ := hExp
  by_cases hp : Settled Exp fun w => K w x
  · exact .inl ⟨⟨hx, hp⟩, fun h => h.2 w hw (hp w hw), fun h => h.2.1 hp⟩
  · by_cases hn : Settled Exp fun w => ¬ K w x
    · exact .inr (.inl ⟨fun h => hp h.2, ⟨hx, hn⟩, fun h => h.2.2 hn⟩)
    · exact .inr (.inr ⟨fun h => hp h.2, fun h => hn h.2, ⟨hx, hp, hn⟩⟩)

/-- §3.2.1: The projection commitments. -/
structure Commitments (Exp : W → Prop) (E : U → Prop) (K : W → U → Prop) : Prop where
  /-- There exists an undetermined instance. -/
  C1 : ∃ x, Undetermined Exp E K x
  /-- There exists a positive instance. -/
  C2 : ∃ x, Positive Exp E K x
  /-- There is no negative instance. -/
  C3 : ¬ ∃ x, Negative Exp E K x

/-- Consequents that agree on all instances of the antecedent have the same positive, negative, and undetermined instances. -/
theorem judged_congr {Exp : W → Prop} {E : U → Prop} {K K' : W → U → Prop} (h : ∀ w x, E x → (K w x ↔ K' w x))
    (x : U) : (Positive Exp E K x ↔ Positive Exp E K' x) ∧ (Negative Exp E K x ↔ Negative Exp E K' x) ∧
      (Undetermined Exp E K x ↔ Undetermined Exp E K' x) := by
  have pos : E x → ((Settled Exp fun w => K w x) ↔ Settled Exp fun w => K' w x) := fun hx =>
    forall_congr' fun w => imp_congr_right fun _ => h w x hx
  have neg : E x → ((Settled Exp fun w => ¬ K w x) ↔ Settled Exp fun w => ¬ K' w x) := fun hx =>
    forall_congr' fun w => imp_congr_right fun _ => not_congr (h w x hx)
  exact ⟨and_congr_right pos, and_congr_right neg,
    and_congr_right fun hx => and_congr (not_congr (pos hx)) (not_congr (neg hx))⟩

/-- Identical positive, negative, and undetermined instances yield identical C1–C3 commitments. -/
theorem Commitments.congr {Exp : W → Prop} {E : U → Prop} {K K' : W → U → Prop}
    (h : ∀ x, (Positive Exp E K x ↔ Positive Exp E K' x) ∧ (Negative Exp E K x ↔ Negative Exp E K' x) ∧
      (Undetermined Exp E K x ↔ Undetermined Exp E K' x)) : Commitments Exp E K ↔ Commitments Exp E K' :=
  ⟨fun ⟨c₁, c₂, c₃⟩ => ⟨c₁.imp fun x => (h x).2.2.mp, c₂.imp fun x => (h x).1.mp,
      fun hn => c₃ (hn.imp fun x => (h x).2.1.mpr)⟩,
   fun ⟨c₁, c₂, c₃⟩ => ⟨c₁.imp fun x => (h x).2.2.mpr, c₂.imp fun x => (h x).1.mpr,
      fun hn => c₃ (hn.imp fun x => (h x).2.1.mp)⟩⟩
/-- **Positive-instance situations are determined by experience** (§3.3.3). The entirety of what is settled by experience for an individual `x` forms a positive-instance situation (Part 3, `Situation`).
What enters Σ⁺ are the rows satisfied by that positive-instance situation. `I w` is the reading of atomic predicates in situation `w`, preserving the analytic truths `𝒜` (`background`). -/
theorem settled_situation {A : Type} {Exp : W → Prop} {𝒜 : Ctx A} {I : W → A → U → Prop} {x : U} (hExp : ∃ w, Exp w)
    (background : ∀ w, 𝒜 (valOf (I w) x)) :
    ∃ s : Situation 𝒜, ∀ P, s.Est P ↔ Settled Exp fun w => P (valOf (I w) x) :=
  ⟨⟨fun v => ∃ w, Exp w ∧ v = valOf (I w) x, hExp.imp' _ fun w h => ⟨w, h, rfl⟩, fun _ ⟨w, _, e⟩ => e ▸ background w⟩,
    fun _ => ⟨fun h w hw => h _ ⟨w, hw, rfl⟩, fun h _ ⟨w, hw, e⟩ => e ▸ h w hw⟩⟩
end Experience

/-! ## 5.5 Possible worlds and experience up to a time -/

section Lifespan
variable {U τ : Type} [LE τ]

/-- **Possible world**: specifies which objects are examined when, when they exist, and which
are green or blue (mutually exclusive, encoding `𝒜` of §4), with every observed object existing at
the time of observation. Existence times (`exist`) are included for `GrueMon` (§7.2, "exists on a
Monday"); §§2–6 never refer to them. -/
structure World (U τ : Type) where
  exam : U → τ → Prop
  unexamined : U → τ → Prop
  G : U → Prop
  B : U → Prop
  incompatible : ∀ x, ¬ (G x ∧ B x)

/-- In situation `w`, `x` exists at time `r`: it is either examined at `r` or exists unexamined at `r`. -/
def World.exist (w : World U τ) (x : U) (r : τ) : Prop := w.exam x r ∨ w.unexamined x r

/-- In world `w`, `x` is examined before `t` (`Tx`). -/
abbrev World.T (w : World U τ) (t : τ) : U → Prop := SeenBy w.exam t

/-- Grue in world `w`. -/
abbrev World.grue (w : World U τ) (t : τ) : U → Prop := Gruesome (w.T t) w.G w.B

/-- **Experience up to time `s`**: world `w` agrees with the actual world `w₀` on which
objects are examined up to `s` and on the colours of all objects examined up to `s`, leaving
everything after `s` unconstrained (and nothing is known about existence times beyond times of observation). -/
structure Experience (w₀ : World U τ) (s : τ) (w : World U τ) : Prop where
  exam : ∀ x r, r ≤ s → (w.exam x r ↔ w₀.exam x r)
  G : ∀ x, w₀.T s x → (w.G x ↔ w₀.G x)
  B : ∀ x, w₀.T s x → (w.B x ↔ w₀.B x)

theorem Experience.refl (w₀ : World U τ) (s : τ) : Experience w₀ s w₀ :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- Transitivity of consistency with experience up to `s`. -/
/-- Anything examined by `s` is examined by `s` in every situation compatible with experience. -/
theorem Experience.seen {w₀ w : World U τ} {s : τ} (hw : Experience w₀ s w) {x : U} : w₀.T s x → w.T s x :=
  fun ⟨r, hr, h⟩ => ⟨r, hr, (hw.exam x r hr).mpr h⟩

/-- Whether an individual is examined by `s` is the same in every situation compatible with experience. -/
theorem Experience.seen_iff {w₀ w : World U τ} {s : τ} (hw : Experience w₀ s w) {x : U} : w.T s x ↔ w₀.T s x :=
  exists_congr fun r => and_congr_right fun hr => hw.exam x r hr

/-- Any situation `v` compatible with experience up to `s` in `w` is also compatible with the original experience if `w` is. -/
theorem Experience.trans {w₀ w v : World U τ} {s : τ} (hw : Experience w₀ s w) (hv : Experience w s v) :
    Experience w₀ s v :=
  ⟨fun x r hr => (hv.exam x r hr).trans (hw.exam x r hr), fun x h => (hv.G x (hw.seen h)).trans (hw.G x h),
    fun x h => (hv.B x (hw.seen h)).trans (hw.B x h)⟩

/-- Constructs a world agreeing with `w₀` up to `s` while freely assigning future
examinations (`later`) and colours (`g`, `b`) to a single unexamined object `x`; used to witness
unsettledness. -/
def World.imagine (w₀ : World U τ) (s : τ) (x : U) (later : τ → Prop) (g b : Prop)
    (h : ¬ (g ∧ b)) : World U τ where
  exam y r := (r ≤ s ∧ w₀.exam y r) ∨ (y = x ∧ later r)
  unexamined := w₀.unexamined
  G y := (y = x ∧ g) ∨ (y ≠ x ∧ w₀.G y)
  B y := (y = x ∧ b) ∨ (y ≠ x ∧ w₀.B y)
  incompatible y := by
    rintro ⟨⟨e, hg⟩ | ⟨n, hg⟩, ⟨e', hb⟩ | ⟨n', hb⟩⟩
    · exact h ⟨hg, hb⟩
    · exact n' e
    · exact n e'
    · exact w₀.incompatible y ⟨hg, hb⟩

section Imagine
variable {w₀ : World U τ} {s : τ} {x : U} {later : τ → Prop} {g b : Prop} {h : ¬ (g ∧ b)}

theorem imagine_experience (hs : ¬ w₀.T s x) (hl : ∀ r, later r → ¬ r ≤ s) :
    Experience w₀ s (w₀.imagine s x later g b h) := by
  have hne : ∀ y, w₀.T s y → y ≠ x := fun y hy e => hs (e ▸ hy)
  refine ⟨fun y r hr => ⟨?_, fun h => .inl ⟨hr, h⟩⟩, fun y hy => ?_, fun y hy => ?_⟩
  · rintro (h | ⟨_, h⟩)
    · exact h.2
    · exact absurd hr (hl r h)
  · exact ⟨fun h => h.elim (fun h => absurd h.1 (hne y hy)) (·.2), fun h => .inr ⟨hne y hy, h⟩⟩
  · exact ⟨fun h => h.elim (fun h => absurd h.1 (hne y hy)) (·.2), fun h => .inr ⟨hne y hy, h⟩⟩

theorem imagine_G : (w₀.imagine s x later g b h).G x ↔ g :=
  ⟨fun h => h.elim (·.2) fun h => absurd rfl h.1, fun h => .inl ⟨rfl, h⟩⟩

theorem imagine_B : (w₀.imagine s x later g b h).B x ↔ b :=
  ⟨fun h => h.elim (·.2) fun h => absurd rfl h.1, fun h => .inl ⟨rfl, h⟩⟩

theorem imagine_T (hs : ¬ w₀.T s x) {t : τ} :
    (w₀.imagine s x later g b h).T t x ↔ ∃ r, r ≤ t ∧ later r := by
  constructor
  · rintro ⟨r, hr, h | h⟩
    · exact absurd ⟨r, h.1, h.2⟩ hs
    · exact ⟨r, hr, h.2⟩
  · exact fun ⟨r, hr, h⟩ => ⟨r, hr, .inr ⟨rfl, h⟩⟩
end Imagine

/-- World agreeing with `w₀` up to `s`, with no further observations after `s`, assigning colours `g`/`b` to all unexamined objects. -/
def World.imagineRest (w₀ : World U τ) (s : τ) (g b : U → Prop) (h : ∀ x, ¬ (g x ∧ b x)) : World U τ where
  exam y r := r ≤ s ∧ w₀.exam y r
  unexamined := w₀.unexamined
  G := Gruesome (w₀.T s) w₀.G g
  B := Gruesome (w₀.T s) w₀.B b
  incompatible y := by
    rintro ⟨h₁, h₂⟩
    by_cases hs : w₀.T s y
    · exact w₀.incompatible y ⟨(gruesome_inside hs).mp h₁, (gruesome_inside hs).mp h₂⟩
    · exact h y ⟨(gruesome_outside hs).mp h₁, (gruesome_outside hs).mp h₂⟩

section Rest
variable {w₀ : World U τ} {s t : τ} {g b : U → Prop} {h : ∀ x, ¬ (g x ∧ b x)} {x : U}

theorem imagineRest_experience : Experience w₀ s (w₀.imagineRest s g b h) :=
  ⟨fun _ _ hr => ⟨(·.2), fun h => ⟨hr, h⟩⟩, fun _ hs => gruesome_inside (X := w₀.G) (Y := g) hs,
    fun _ hs => gruesome_inside (X := w₀.B) (Y := b) hs⟩

/-- Colours of unexamined objects match `g` and `b`. -/
theorem imagineRest_colours (hs : ¬ w₀.T s x) :
    ((w₀.imagineRest s g b h).G x ↔ g x) ∧ ((w₀.imagineRest s g b h).B x ↔ b x) :=
  ⟨gruesome_outside (Y := g) hs, gruesome_outside (Y := b) hs⟩

theorem imagineRest_seen (hs : w₀.T s x) : (w₀.imagineRest s g b h).T s x :=
  let ⟨r, hr, hx⟩ := hs; ⟨r, hr, hr, hx⟩

/-- Only objects already examined by `s` are ever examined in `imagineRest`. -/
theorem imagineRest_T (hT : (w₀.imagineRest s g b h).T t x) : (w₀.imagineRest s g b h).T s x ∧ w₀.T s x :=
  let ⟨r, _, hr, hx⟩ := hT; ⟨⟨r, hr, hr, hx⟩, r, hr, hx⟩
end Rest

variable {w₀ : World U τ} {E : U → Prop} {x : U} {s t : τ}

/-- The projective class of green is the set of all unexamined emeralds. -/
theorem class_of_green :
    Undetermined (Experience w₀ s) E World.G x ↔ E x ∧ ¬ w₀.T s x := by
  constructor
  · rintro ⟨hx, h₁, h₂⟩
    refine ⟨hx, fun hs => ?_⟩
    by_cases hg : w₀.G x
    · exact h₁ fun w hw => (hw.G x hs).mpr hg
    · exact h₂ fun w hw h => hg ((hw.G x hs).mp h)
  · rintro ⟨hx, hs⟩
    refine ⟨hx, fun h => ?_, fun h => ?_⟩
    · exact imagine_G.mp (h _ (imagine_experience (later := fun _ => False) (g := False) (b := False)
        (h := fun h => h.1) hs (fun _ h => h.elim)))
    · exact h _ (imagine_experience (later := fun _ => False) (g := True) (b := False)
        (h := fun h => h.2) hs (fun _ h => h.elim)) (imagine_G.mpr trivial)
end Lifespan

/-! ## 5.6 Two languages and two reports (§4, §5.1)

The Projection Analysis calculation is identical in the green–blue language and the grue–bleen
language; only the interpretation of `fst` and `snd` differs. Parametrising by `Language` allows
all subsequent theorems to be proved simultaneously for both languages. (Likewise, although we
call the predicates "examined before `t`", "green", and "blue", the proofs use only mutual
exclusivity of the two colours.) -/

section Languages
variable {U τ : Type} [LE τ]
open Lit Sym

/-- grue:`(Tx∧Gx)∨(¬Tx∧Bx)` -/
abbrev 𝔊 (T G B : U → Prop) : U → Prop := Gruesome T G B
/-- bleen:`(Tx∧Bx)∨(¬Tx∧Gx)` -/
abbrev 𝔅 (T G B : U → Prop) : U → Prop := Gruesome T B G

/-- Choice of which colour vocabulary is primitive (the mentioned predicates).
**Adopting a language means expanding the rival language's colour terms in one's own vocabulary**
(the ethics of formalisation, §3.1.3, §5.1, §6.1): in `GB`, grue is written `(Tx ∧ Gx) ∨ (¬Tx ∧ Bx)`;
in `GB'`, green is written `(Tx ∧ 𝔊x) ∨ (¬Tx ∧ 𝔅x)`. -/
inductive Language
  /-- The green–blue language. -/
  | GB
  /-- The grue–bleen language. -/
  | GB'

/-- The mentioned predicate (`fst`): green in `GB`, grue in `GB'`. -/
def Language.ref (L : Language) (t : τ) (w : World U τ) : U → Prop :=
  match L with
  | .GB => w.G
  | .GB' => 𝔊 (w.T t) w.G w.B

/-- The rival colour predicate (`snd`): blue in `GB`, bleen in `GB'`. -/
def Language.other (L : Language) (t : τ) (w : World U τ) : U → Prop :=
  match L with
  | .GB => w.B
  | .GB' => 𝔅 (w.T t) w.G w.B

/-- Interpretation of `E`, `T`, `fst`, `snd` in language `L`. -/
abbrev Language.interp (L : Language) (E : U → Prop) (t : τ) (w : World U τ) : Sym → U → Prop :=
  reading E (w.T t) (L.ref t w) (L.other t w)

/-- The two reports under comparison. -/
inductive Reported
  /-- Report of the mentioned predicate (e.g. "green" in `GB`). -/
  | referent
  /-- Report of the gruesome predicate (expanded grue in `GB`, expanded green in `GB'`). -/
  | gruesome

/-- Consequent content of the report at F1 (syntactically identical across both languages). -/
def Reported.body : Reported → DNFL Sym
  | .referent => [[pos fst]]
  | .gruesome => cons

/-- **Report as written**: what the unpruned tree asserts of `x` (antecedent implies consequent). -/
def asWritten (L : Language) (E : U → Prop) (t : τ) (r : Reported) (w : World U τ) (x : U) : Prop :=
  (toDNF ante).holds (valOf (L.interp E t w) x) → (toDNF r.body).holds (valOf (L.interp E t w) x)

/-- **Pruned report (pruned tree)**: direct reading of `analyze …` via `outHolds` (§5.1). -/
def afterPruning (L : Language) (E : U → Prop) (t : τ) (r : Reported) (w : World U τ) (x : U) : Prop :=
  outHolds (L.interp E t w) (analyze 𝒜 Sig ante r.body) x

variable {L : Language} {E : U → Prop} {t : τ} {w : World U τ} {x : U}

/-- `𝒜` (mutual exclusivity of the two colours) holds in both languages. -/
theorem background_holds (L : Language) (E : U → Prop) (t : τ) (w : World U τ) (x : U) :
    𝒜.toCtx (valOf (L.interp E t w) x) := by
  have h : ¬ (L.ref t w x ∧ L.other t w x) := by
    cases L
    · exact w.incompatible x
    · rintro ⟨h₁, h₂⟩
      by_cases hT : w.T t x
      · exact w.incompatible x ⟨(gruesome_inside hT).mp h₁, (gruesome_inside hT).mp h₂⟩
      · exact w.incompatible x ⟨(gruesome_outside hT).mp h₂, (gruesome_outside hT).mp h₁⟩
  simp only [CtxB.toCtx, 𝒜, valOf, reading, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  exact Classical.not_and_iff_not_or_not.mp h

/-- As-written report of the mentioned predicate. -/
theorem asWritten_referent (hx : E x) : asWritten L E t .referent w x ↔ L.ref t w x := by
  refine (imp_congr_left (ante_holds.trans (iff_true_intro hx))).trans (true_implies _ ▸ ?_)
  simp only [Reported.body, ← evalD_iff]
  simp [evalD, evalC, Lit.eval, valOf, reading]

/-- As-written report of the gruesome predicate. -/
theorem asWritten_gruesome (hx : E x) :
    asWritten L E t .gruesome w x ↔ Gruesome (w.T t) (L.ref t w) (L.other t w) x := by
  refine (imp_congr_left (ante_holds.trans (iff_true_intro hx))).trans (true_implies _ ▸ ?_)
  simp only [Reported.body, ← evalD_iff]
  simp [cons, evalD, evalC, Lit.eval, valOf, reading, Gruesome]

/-- The report of the mentioned predicate is unpruned (`referent_unpruned` in Part 4). -/
theorem afterPruning_referent (hx : E x) : afterPruning L E t .referent w x ↔ L.ref t w x := by
  rw [afterPruning, Reported.body, referent_unpruned]
  simp [outHolds, nameHolds, valOf_pos, reading, hx]

/-- **The report of the gruesome predicate is pruned to "examined before `t` and satisfies the mentioned predicate"** (`grue_pruned` in Part 4). -/
theorem afterPruning_gruesome (hx : E x) :
    afterPruning L E t .gruesome w x ↔ w.T t x ∧ L.ref t w x := by
  rw [afterPruning, Reported.body, grue_pruned]
  simp [outHolds, nameHolds, valOf_pos, reading, hx]

/-- Inside the boundary, the mentioned predicate of either language coincides with green. -/
theorem Language.ref_inside (hT : w.T t x) : L.ref t w x ↔ w.G x := by
  cases L
  · exact Iff.rfl
  · exact gruesome_inside hT

/-- Consequent of the pruned tree `∀x(Ex → (Tx ∧ Gx))`, shared by both languages (next theorem). -/
abbrev World.pruned (w : World U τ) (t : τ) (x : U) : Prop := w.T t x ∧ w.G x

/-- §5.1: **The pruned trees of the two languages assert the same proposition**: pruning grue
in `GB` (`∀x(Ex → (Tx ∧ Gx))`) and pruning green in `GB'` (`∀x(Ex → (Tx ∧ 𝔊x))`) coincide. -/
theorem pruned_trees_coincide (hx : E x) : afterPruning L E t .gruesome w x ↔ w.pruned t x :=
  (afterPruning_gruesome hx).trans (and_congr_right Language.ref_inside)

/-- §5.1: In the grue–bleen language, green is paraphrased as `(Tx ∧ 𝔊x) ∨ (¬Tx ∧ 𝔅x)`. -/
theorem green_in_GB' (T G B : U → Prop) (x : U) :
    G x ↔ Gruesome T (𝔊 T G B) (𝔅 T G B) x := by
  by_cases h : T x
  · exact ((gruesome_inside h).trans (gruesome_inside h)).symm
  · exact ((gruesome_outside h).trans (gruesome_outside h)).symm

/-- Consequently, expanded green in `GB'` says the same thing as written as green in `GB`,
yet diverges after pruning: unpruned in `GB`, life-limited in `GB'` (verdicts target expressions,
not properties). -/
theorem same_property_other_language (hx : E x) :
    asWritten .GB' E t .gruesome w x ↔ asWritten .GB E t .referent w x := by
  rw [asWritten_gruesome hx, asWritten_referent hx]
  exact (green_in_GB' _ _ _ _).symm
end Languages

/-! ## 5.7 The riddle and declared lifespan (§2.2, §3.2.1, §3.2.2, §4)

C1–C3 are evaluated relative to the time of projection (§3.2.1), and apply to pruned reports
rather than as-written reports (the Observedness Thesis, §3.2.2: C2 holds of the pruned tree, not
of `h`). Here we compute both to exhibit what pruning changes. -/

section Order
variable {U τ : Type} [LE τ] [Std.IsLinearOrder τ] {w₀ : World U τ} {E : U → Prop} {x : U} {o s t : τ}

/-- For any object examined by time `s`, whether it is examined before `t` is settled by experience. -/
theorem Experience.T_iff {w : World U τ} (hw : Experience w₀ s w) (hs : w₀.T s x) :
    w.T t x ↔ w₀.T t x := by
  obtain ⟨r, hr, hx⟩ := hs
  rcases Std.le_total (a := s) (b := t) with hst | hts
  · have h₀ : w₀.T t x := ⟨r, Std.le_trans hr hst, hx⟩
    exact ⟨fun _ => h₀, fun _ => ⟨r, Std.le_trans hr hst, (hw.exam x r hr).mpr hx⟩⟩
  · exact ⟨fun ⟨q, hq, h⟩ => ⟨q, hq, (hw.exam x q (Std.le_trans hq hts)).mp h⟩,
      fun ⟨q, hq, h⟩ => ⟨q, hq, (hw.exam x q (Std.le_trans hq hts)).mpr h⟩⟩

/-- Before pruning, the projective class of grue is also the set of all unexamined emeralds, which is why it conflicts with green. -/
theorem class_of_grue :
    Undetermined (Experience w₀ s) E (fun w => w.grue t) x ↔ E x ∧ ¬ w₀.T s x := by
  constructor
  · rintro ⟨hx, h₁, h₂⟩
    refine ⟨hx, fun hs => ?_⟩
    have key : ∀ w, Experience w₀ s w → (w.grue t x ↔ w₀.grue t x) := fun w hw => by
      simp only [Gruesome, hw.T_iff hs, hw.G x hs, hw.B x hs]
    by_cases hg : w₀.grue t x
    · exact h₁ fun w hw => (key w hw).mpr hg
    · exact h₂ fun w hw h => hg ((key w hw).mp h)
  · rintro ⟨hx, hs⟩
    have out : ∀ {g b : Prop} {h : ¬ (g ∧ b)},
        ((w₀.imagine s x (fun _ => False) g b h).grue t x ↔ b) := fun {g b h} =>
      (gruesome_outside fun hT => let ⟨_, _, f⟩ := (imagine_T hs).mp hT; f).trans imagine_B
    refine ⟨hx, fun h => ?_, fun h => ?_⟩
    · exact out.mp (h _ (imagine_experience (g := False) (b := False) (h := fun h => h.1) hs
        (fun _ h => h.elim)))
    · exact h _ (imagine_experience (g := False) (b := True) (h := fun h => h.1) hs
        (fun _ h => h.elim)) (out.mpr trivial)

/-- **Without pruning, C1–C3 cannot distinguish green from grue** (Goodman's riddle): at every
time up to `t`, grue and green have the exact same positive, negative, and undetermined instances. -/
theorem unpruned_same (hst : s ≤ t) :
    (Positive (Experience w₀ s) E (fun w => w.grue t) x ↔ Positive (Experience w₀ s) E World.G x) ∧
    (Negative (Experience w₀ s) E (fun w => w.grue t) x ↔ Negative (Experience w₀ s) E World.G x) ∧
    (Undetermined (Experience w₀ s) E (fun w => w.grue t) x ↔
      Undetermined (Experience w₀ s) E World.G x) := by
  refine ⟨and_congr_right fun hx => ?_, and_congr_right fun hx => ?_,
    class_of_grue.trans class_of_green.symm⟩
  all_goals
    by_cases hs : w₀.T s x
    · have key : ∀ w, Experience w₀ s w → (w.grue t x ↔ w.G x) := fun w hw =>
        gruesome_inside ((hw.T_iff hs).mpr (evidence_inside hst hs))
      constructor
      · intro h w hw; have := h w hw; simpa only [key w hw] using this
      · intro h w hw; have := h w hw; simpa only [key w hw] using this
    · have h₁ := (class_of_grue (t := t)).mpr ⟨hx, hs⟩
      have h₂ := class_of_green.mpr ⟨hx, hs⟩
      first
        | exact ⟨fun h => absurd h h₁.2.1, fun h => absurd h h₂.2.1⟩
        | exact ⟨fun h => absurd h h₁.2.2, fun h => absurd h h₂.2.2⟩

/-- Whenever green is projected, unpruned grue is projected as well. -/
theorem unpruned_projected (hst : s ≤ t) :
    Commitments (Experience w₀ s) E (fun w => w.grue t) ↔ Commitments (Experience w₀ s) E World.G :=
  Commitments.congr fun _ => unpruned_same hst


omit [Std.IsLinearOrder τ] in
/-- Every as-written report in either language agrees with either green or grue. -/
theorem written_is_green_or_grue (L : Language) (r : Reported) (E : U → Prop) (t : τ) :
    (∀ (w : World U τ) x, E x → (asWritten L E t r w x ↔ w.G x)) ∨
      ∀ (w : World U τ) x, E x → (asWritten L E t r w x ↔ w.grue t x) := by
  cases L <;> cases r
  · exact .inl fun _ _ => asWritten_referent
  · exact .inr fun _ _ => asWritten_gruesome
  · exact .inr fun _ _ => asWritten_referent
  · exact .inl fun _ _ hx => (same_property_other_language hx).trans (asWritten_referent hx)

/-- The undetermined instances of every as-written report are all unexamined emeralds. -/
theorem class_of_written (L : Language) (r : Reported) :
    Undetermined (Experience w₀ s) E (asWritten L E t r) x ↔ E x ∧ ¬ w₀.T s x := by
  rcases written_is_green_or_grue L r E t with h | h
  · exact (judged_congr h x).2.2.trans class_of_green
  · exact (judged_congr h x).2.2.trans class_of_grue

/-- Every positive instance of either report has already been observed. -/
theorem positive_is_observed {L : Language} {r : Reported}
    (h : Positive (Experience w₀ s) E (asWritten L E t r) x) : w₀.T s x :=
  Classical.byContradiction fun hs => ((class_of_written L r).mpr ⟨h.1, hs⟩).2.1 h.2

/-- **Derivation of `Σ⁺ = {Tx⁺}`** (§4): given `t ≥ o`, what experience up to `o` settles
about any observed instance `x` forms a positive-instance situation (`Situation` in Part 3)
satisfying `Σ⁺ = {Tx⁺}`. Thus `Σ⁺` is derived from `t ≥ o` rather than stipulated separately, in
both languages. -/
theorem sigma_from_experience (hot : o ≤ t) (L : Language) (E : U → Prop) (hs : w₀.T o x) :
    ∃ s : Situation 𝒜.toCtx, s.Satisfies (Sig.map RowB.toRow) ∧
      ∀ X, s.Est X ↔ Settled (Experience w₀ o) fun w => X (valOf (L.interp E t w) x) :=
  let ⟨s, h⟩ := settled_situation ⟨w₀, .refl w₀ o⟩ (background_holds L E t · x)
  ⟨s, fun r hr => by
    cases List.mem_singleton.mp hr
    exact (h _).mpr fun w hw => (valOf_pos (a := Sym.T)).mpr ((hw.T_iff hs).mpr (evidence_inside hot hs)), h⟩

/-- **Goodman's riddle** (§2.2): evaluating C1–C3 on as-written reports projects both the mentioned predicate and the gruesome predicate whenever green is projected. -/
theorem written_projected (L : Language) (r : Reported) (hst : s ≤ t) :
    Commitments (Experience w₀ s) E (asWritten L E t r) ↔ Commitments (Experience w₀ s) E World.G := by
  rcases written_is_green_or_grue L r E t with h | h
  · exact Commitments.congr (judged_congr h)
  · exact (Commitments.congr (judged_congr h)).trans (unpruned_projected hst)

/-- Up to `t`, the pruned tree of the mentioned predicate is projected iff green is. -/
theorem pruned_referent_projected (L : Language) (hst : s ≤ t) :
    Commitments (Experience w₀ s) E (afterPruning L E t .referent) ↔ Commitments (Experience w₀ s) E World.G := by
  have h : ∀ (w : World U τ) x, E x → (afterPruning L E t .referent w x ↔ asWritten L E t .referent w x) :=
    fun _ _ hx => (afterPruning_referent hx).trans (asWritten_referent hx).symm
  exact (Commitments.congr (judged_congr h)).trans (written_projected L _ hst)

/-- After the declared lifespan expires (`t ≤ s`), the pruned tree has no undetermined
instances, and every emerald not examined before `t` (whether examined later or still unexamined)
is a negative instance (§4: when projected past `t`, the predicted instance is necessarily a
negative instance). -/
theorem lifespan_after (hts : t ≤ s) :
    ¬ Undetermined (Experience w₀ s) E (fun w => w.pruned t) x ∧
    (E x → ¬ w₀.T t x → Negative (Experience w₀ s) E (fun w => w.pruned t) x) := by
  have neg : ¬ w₀.T t x → Settled (Experience w₀ s) fun w => ¬ w.pruned t x := by
    rintro ht w hw ⟨⟨r, hr, h⟩, _⟩
    exact ht ⟨r, hr, (hw.exam x r (Std.le_trans hr hts)).mp h⟩
  refine ⟨fun ⟨hx, h₁, h₂⟩ => ?_, fun hx ht => ⟨hx, neg ht⟩⟩
  by_cases hs : w₀.T s x
  · have key : ∀ w, Experience w₀ s w → (w.pruned t x ↔ w₀.pruned t x) := fun w hw => by
      simp only [World.pruned, hw.T_iff hs, hw.G x hs]
    by_cases hp : w₀.pruned t x
    · exact h₁ fun w hw => (key w hw).mpr hp
    · exact h₂ fun w hw h => hp ((key w hw).mp h)
  · exact h₂ (neg fun ht => hs (evidence_inside hts ht))

/-- §4: Once `t` is passed, C3 is violated whenever any emerald is not examined before `t` (the exact condition required for `conflict` in Part 1). -/
theorem expired_breaks_C3 (hts : t ≤ s) (hnew : ∃ x, E x ∧ ¬ w₀.T t x) :
    ∃ x, Negative (Experience w₀ s) E (fun w => w.pruned t) x :=
  hnew.imp fun _ h => (lifespan_after hts).2 h.1 h.2

variable [LT τ] [Std.LawfulOrderLT τ]

/-- **During the declared lifespan** (`s < t`): the pruned tree has the exact same positive, negative, and undetermined instances as green. -/
theorem lifespan_before (hst : s < t) :
    (Positive (Experience w₀ s) E (fun w => w.pruned t) x ↔ Positive (Experience w₀ s) E World.G x) ∧
    (Negative (Experience w₀ s) E (fun w => w.pruned t) x ↔ Negative (Experience w₀ s) E World.G x) ∧
    (Undetermined (Experience w₀ s) E (fun w => w.pruned t) x ↔
      Undetermined (Experience w₀ s) E World.G x) := by
  have hle : s ≤ t := Std.le_of_lt hst
  have hnle : ¬ t ≤ s := Std.not_le.mpr hst
  have seenT : w₀.T s x → ∀ w, Experience w₀ s w → w.T t x := fun hs w hw =>
    (hw.T_iff hs).mpr (evidence_inside hle hs)
  have pos : (Settled (Experience w₀ s) fun w => w.pruned t x) ↔
      Settled (Experience w₀ s) fun w => w.G x := by
    refine ⟨fun h => h.deduce fun _ => (·.2), fun h w hw => ⟨?_, h w hw⟩⟩
    by_cases hs : w₀.T s x
    · exact seenT hs w hw
    · exact absurd (h _ (imagine_experience (later := fun _ => False) (g := False) (b := False)
        (h := fun h => h.1) hs (fun _ h => h.elim))) (fun h => imagine_G.mp h)
  have neg : (Settled (Experience w₀ s) fun w => ¬ w.pruned t x) ↔
      Settled (Experience w₀ s) fun w => ¬ w.G x := by
    refine ⟨fun h w hw hg => ?_, fun h => h.deduce fun _ hn hp => hn hp.2⟩
    by_cases hs : w₀.T s x
    · exact h w hw ⟨seenT hs w hw, hg⟩
    · exact h _ (imagine_experience (later := (· = t)) (g := True) (b := False)
        (h := fun h => h.2) hs (fun r e hr => hnle (e ▸ hr)))
        ⟨(imagine_T hs).mpr ⟨t, Std.le_refl t, rfl⟩, imagine_G.mpr trivial⟩
  exact ⟨and_congr_right fun _ => pos, and_congr_right fun _ => neg,
    and_congr_right fun _ => and_congr (not_congr pos) (not_congr neg)⟩

/-- **The pruned tree is a projection of green with a declared lifespan ending at `t`** (§4):
before `t`, it is projected iff green is; at or after `t`, it is never projected regardless of green. -/
theorem life_limited :
    (s < t → (Commitments (Experience w₀ s) E (fun w => w.pruned t) ↔
      Commitments (Experience w₀ s) E World.G)) ∧
    (t ≤ s → ¬ Commitments (Experience w₀ s) E fun w => w.pruned t) :=
  ⟨fun h => Commitments.congr fun _ => lifespan_before h,
   fun h c => let ⟨_, hx⟩ := c.C1; (lifespan_after h).1 hx⟩

/-- The same declared-lifespan result stated directly for `afterPruning` in both languages:
* before `t`, the gruesome pruned tree is projected iff the mentioned predicate's pruned tree is;
* at or after `t`, it has no undetermined instances (violating C1), and any emerald not examined
  before `t` is a negative instance (violating C3). -/
theorem lifespan (L : Language) :
    (s < t → (Commitments (Experience w₀ s) E (afterPruning L E t .gruesome) ↔
      Commitments (Experience w₀ s) E (afterPruning L E t .referent))) ∧
    (t ≤ s → (¬ ∃ x, Undetermined (Experience w₀ s) E (afterPruning L E t .gruesome) x) ∧
      ((∃ x, E x ∧ ¬ w₀.T t x) → ∃ x, Negative (Experience w₀ s) E (afterPruning L E t .gruesome) x)) := by
  have h : ∀ x, _ := judged_congr (Exp := Experience w₀ s) (E := E) (K := afterPruning L E t .gruesome)
    (K' := fun w => w.pruned t) fun _ _ => pruned_trees_coincide
  refine ⟨fun hst => ?_, fun hts => ⟨fun ⟨x, hx⟩ => (lifespan_after hts).1 ((h x).2.2.mp hx),
    fun hnew => (expired_breaks_C3 hts hnew).imp fun x => (h x).2.1.mpr⟩⟩
  exact (Commitments.congr h).trans ((life_limited.1 hst).trans (pruned_referent_projected L (Std.le_of_lt hst)).symm)
end Order

/-! ## 5.8 Restriction of the projective class and subsumption (§4, §7) -/

section Repaint
variable {U τ : Type}

/-- **`v` differs from `w` at most in the colour of `x`**: all examination times, existence times, and colours of all other objects are identical. -/
structure OnlyColour (w v : World U τ) (x : U) : Prop where
  exam : v.exam = w.exam
  unexamined : v.unexamined = w.unexamined
  G : ∀ y, y ≠ x → (v.G y ↔ w.G y)
  B : ∀ y, y ≠ x → (v.B y ↔ w.B y)

/-- World identical to `w` except that objects satisfying `P` are repainted with colours `g`/`b`. -/
def World.repaint (w : World U τ) (P g b : U → Prop) (h : ∀ x, ¬ (g x ∧ b x)) : World U τ where
  exam := w.exam
  unexamined := w.unexamined
  G := Gruesome P g w.G
  B := Gruesome P b w.B
  incompatible y := by
    rintro ⟨h₁, h₂⟩
    by_cases hP : P y
    · exact h y ⟨(gruesome_inside hP).mp h₁, (gruesome_inside hP).mp h₂⟩
    · exact w.incompatible y ⟨(gruesome_outside hP).mp h₁, (gruesome_outside hP).mp h₂⟩

variable {w : World U τ} {x : U} {P g b : U → Prop} {h : ∀ x, ¬ (g x ∧ b x)}

theorem OnlyColour.refl (w : World U τ) (x : U) : OnlyColour w w x :=
  ⟨rfl, rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- Colours of repainted objects match `g` and `b`. -/
theorem repaint_colours (hP : P x) : ((w.repaint P g b h).G x ↔ g x) ∧ ((w.repaint P g b h).B x ↔ b x) :=
  ⟨gruesome_inside (X := g) hP, gruesome_inside (X := b) hP⟩

/-- Colours of unrepainted objects are unchanged. -/
theorem repaint_kept (hP : ¬ P x) : ((w.repaint P g b h).G x ↔ w.G x) ∧ ((w.repaint P g b h).B x ↔ w.B x) :=
  ⟨gruesome_outside (Y := w.G) hP, gruesome_outside (Y := w.B) hP⟩

/-- Repainting only `x` yields a world differing from `w` solely in `x`'s colour. -/
theorem repaint_only : OnlyColour w (w.repaint (· = x) g b h) x :=
  ⟨rfl, rfl, fun _ hy => (repaint_kept (P := (· = x)) hy).1, fun _ hy => (repaint_kept (P := (· = x)) hy).2⟩

/-- Repainting only unexamined objects preserves consistency with prior experience. -/
theorem repaint_experience [LE τ] {o : τ} (hP : ∀ y, P y → ¬ w.T o y) : Experience w o (w.repaint P g b h) :=
  ⟨fun _ _ _ => Iff.rfl, fun y hy => (repaint_kept fun hp => hP y hp hy).1,
    fun y hy => (repaint_kept fun hp => hP y hp hy).2⟩
end Repaint

section Class
variable {U τ : Type} [LE τ]

/-- **Effective projective class at time `o`**: undetermined instances at `o` excluding those
that **can only be negative instances regardless of colour**.

While the projective class consists of undetermined instances (§3.2.1), any instance of the
antecedent that fails the consequent whether green or blue is "necessarily a negative instance"
(§4) and cannot be projected without violating C3 (`excluded_breaks_C3`). This formalises
"effectively restricted by C3" in §4 without mentioning `t`, Monday, grue, or the choice of
language. Because "colour" means the colour predicates, this definition is tailored to reports
predicting colour predicates; applied to a colour-independent consequent, it retains only
instances already satisfying the consequent. -/
def EffectiveClass (w : World U τ) (o : τ) (E : U → Prop) (K : World U τ → U → Prop) (x : U) : Prop :=
  Undetermined (Experience w o) E K x ∧ ∃ v, OnlyColour w v x ∧ K v x

variable {w : World U τ} {E : U → Prop} {K K' : World U τ → U → Prop} {x : U} {o t : τ}

/-- Consequents agreeing on all instances of the antecedent have the same effective projective class. -/
theorem EffectiveClass.congr (h : ∀ w x, E x → (K w x ↔ K' w x)) :
    EffectiveClass w o E K x ↔ EffectiveClass w o E K' x :=
  ⟨fun ⟨hu, v, hv, hk⟩ => ⟨(judged_congr h x).2.2.mp hu, v, hv, (h v x hu.1).mp hk⟩,
   fun ⟨hu, v, hv, hk⟩ => ⟨(judged_congr h x).2.2.mpr hu, v, hv, (h v x hu.1).mpr hk⟩⟩

/-- **Excluded instances can only violate C3**: an instance failing `K` regardless of colour can never become positive, and becomes a negative instance whenever settled. -/
theorem excluded_breaks_C3 (hx : E x) (never : ∀ v, OnlyColour w v x → ¬ K v x) (s : τ) :
    ¬ Positive (Experience w s) E K x ∧
      (¬ Undetermined (Experience w s) E K x → Negative (Experience w s) E K x) := by
  have hp : ¬ Positive (Experience w s) E K x := fun h => never w (.refl w x) (h.2 w (.refl w s))
  exact ⟨hp, fun hu => Classical.byContradiction fun hn => hu ⟨hx, fun h => hp ⟨hx, h⟩, fun h => hn ⟨hx, h⟩⟩⟩

/-- Green's projection suffers no restriction, since every undetermined instance can be green. -/
theorem effective_class_green : EffectiveClass w o E World.G x ↔ E x ∧ ¬ w.T o x :=
  ⟨fun h => class_of_green.mp h.1, fun h => ⟨class_of_green.mpr h,
    w.repaint (· = x) (fun _ => True) (fun _ => False) (fun _ h => h.2), repaint_only,
    (repaint_colours (P := (· = x)) rfl).1.mpr trivial⟩⟩

/-- **Harmless boundary**: a property `Q` co-occurring with green that restricts the projective
class (e.g. "examined before `t`" in §4, "exists on a Monday" in §7.2):
* all observed emeralds are settled as satisfying `Q` (corresponding to `Σ⁺ = {Qx⁺}`), so `Q` is
  harmless on the evidence;
* whether `Q` holds is independent of colour. -/
structure HarmlessBoundary (w₀ : World U τ) (o : τ) (E : U → Prop) (Q : World U τ → U → Prop) : Prop where
  inside : ∀ w, Experience w₀ o w → ∀ x, E x → w.T o x → Q w x
  colourless : ∀ w v : World U τ, v.exam = w.exam → v.unexamined = w.unexamined → ∀ x, Q v x ↔ Q w x

/-- **Restriction by a harmless boundary**: for any harmless boundary `Q`, the effective
projective class of `∀x(Ex → (Qx ∧ Gx))` is precisely the unexamined emeralds satisfying `Q`.
Covers §4 grue as well as §7 `grue₂`, `GrueMon`, and abduction. -/
theorem limited_by_boundary {w₀ : World U τ} {Q : World U τ → U → Prop} (hQ : HarmlessBoundary w₀ o E Q)
    (hw : Experience w₀ o w) :
    EffectiveClass w o E (fun v x => Q v x ∧ v.G x) x ↔ (E x ∧ ¬ w.T o x) ∧ Q w x := by
  constructor
  · rintro ⟨⟨hx, h₁, h₂⟩, v, hv, hq, _⟩
    refine ⟨⟨hx, fun hs => ?_⟩, (hQ.colourless w v hv.exam hv.unexamined x).mp hq⟩
    -- Observed objects have settled truth values
    by_cases hg : w.G x
    · exact h₁ fun v hv => ⟨hQ.inside v (hw.trans hv) x hx (hv.seen hs), (hv.G x hs).mpr hg⟩
    · exact h₂ fun v hv h => hg ((hv.G x hs).mp h.2)
  · rintro ⟨⟨hx, hs⟩, hq⟩
    have new : ∀ y, y = x → ¬ w.T o y := fun _ e => e ▸ hs
    let green := w.repaint (· = x) (fun _ => True) (fun _ => False) fun _ h => h.2
    have hg : Q green x ∧ green.G x := ⟨(hQ.colourless w green rfl rfl x).mpr hq,
      (repaint_colours (P := (· = x)) rfl).1.mpr trivial⟩
    refine ⟨⟨hx, fun h => ?_, fun h => h green (repaint_experience new) hg⟩, green, repaint_only, hg⟩
    exact (repaint_colours (P := (· = x)) rfl).1.mp
      (h (w.repaint (· = x) (fun _ => False) (fun _ => False) fun _ h => h.1) (repaint_experience new)).2

variable [Std.IsLinearOrder τ]

/-- "Examined before `t`" is a harmless boundary whenever `t ≥ o`. -/
theorem time_is_harmless (hot : o ≤ t) : HarmlessBoundary w o E fun v => v.T t where
  inside _ _ _ _ := evidence_inside hot
  colourless w v h _ x := by simp only [World.T, SeenBy, h]

/-- As-written reports suffer no restriction in either language: every undetermined instance can satisfy the consequent depending on colour, so the two projections conflict. -/
theorem effective_class_written (L : Language) (r : Reported) :
    EffectiveClass w o E (asWritten L E t r) x ↔ E x ∧ ¬ w.T o x := by
  rcases written_is_green_or_grue L r E t with h | h
  · exact (EffectiveClass.congr h).trans effective_class_green
  · refine (EffectiveClass.congr h).trans ⟨fun h => class_of_grue.mp h.1, fun h => ⟨class_of_grue.mpr h, ?_⟩⟩
    -- Painting green if examined before `t` and blue otherwise makes `x` grue
    have c := repaint_colours (w := w) (P := (· = x)) (g := w.T t) (b := fun y => ¬ w.T t y) (h := fun _ h => h.2 h.1) rfl
    exact ⟨_, repaint_only, (Classical.em (w.T t x)).imp (fun hT => ⟨hT, c.1.mpr hT⟩) fun hT => ⟨hT, c.2.mpr hT⟩⟩

/-- The pruned tree of the mentioned predicate suffers no restriction either. -/
theorem effective_class_referent (L : Language) :
    EffectiveClass w o E (afterPruning L E t .referent) x ↔ E x ∧ ¬ w.T o x :=
  (EffectiveClass.congr fun _ _ hx => (afterPruning_referent hx).trans (asWritten_referent hx).symm).trans
    (effective_class_written (t := t) L .referent)

/-- **§4: The pruned tree's projective class is effectively restricted by C3 to instances up
to `t`**: derived from `EffectiveClass` rather than stipulated, because an emerald not examined
before `t` fails `Tx ∧ Gx` whether green or blue. -/
theorem effective_class_pruned (hot : o ≤ t) (L : Language) :
    EffectiveClass w o E (afterPruning L E t .gruesome) x ↔ (E x ∧ ¬ w.T o x) ∧ w.T t x :=
  (EffectiveClass.congr fun _ _ => pruned_trees_coincide).trans
    (limited_by_boundary (time_is_harmless hot) (.refl w o))
end Class

section Restriction
variable {U : Type}

/-- A projection: what is predicted (`content`) and over which range of instances (`cls`). -/
structure Projection (U : Type) where
  content : U → Prop
  cls : U → Prop

/-- What a projection predicts: every instance in its class satisfies `content`. -/
def Projection.claim (p : Projection U) : Prop := Hyp p.cls p.content

/-- Extending projection `q` beyond `p`'s range (the difference of projective classes, §7). -/
def Projection.beyond (p q : Projection U) : Prop := Hyp (fun x => q.cls x ∧ ¬ p.cls x) q.content

/-- `p` is a restriction of projection `q`: its class is contained in `q`'s, and on that class both predict the same content. -/
structure Restricts (p q : Projection U) : Prop where
  narrower : ∀ x, p.cls x → q.cls x
  same : ∀ x, p.cls x → (p.content x ↔ q.content x)

/-- A restricted projection is subsumed under the original projection: whenever `q`'s predictions hold, so do `p`'s, and no conflicting prediction arises. -/
theorem Restricts.subsumed {p q : Projection U} (h : Restricts p q) (hq : q.claim) : p.claim :=
  fun x hx => (h.same x hx).mpr (hq x (h.narrower x hx))

/-- The original projection equals the restricted projection plus its extension beyond the restriction. -/
theorem Restricts.splits {p q : Projection U} (h : Restricts p q) :
    q.claim ↔ p.claim ∧ p.beyond q := by
  constructor
  · exact fun hq => ⟨h.subsumed hq, fun x hx => hq x hx.1⟩
  · rintro ⟨hp, hb⟩ x hx
    by_cases hc : p.cls x
    · exact (h.same x hc).mp (hp x hc)
    · exact hb x ⟨hx, hc⟩
end Restriction

section Subsumption
variable {U τ : Type} [LE τ]

/-- Projection of consequent `K` at time `o` in world `w`: every instance in the effective projective class satisfies `K`. -/
def projectionAt (o : τ) (E : U → Prop) (K : World U τ → U → Prop) (w : World U τ) : Projection U :=
  ⟨K w, EffectiveClass w o E K⟩

/-- **§4: As a projection of green with a restricted projective class, the pruned tree is subsumed under the projection of green** (in both languages). -/
theorem pruned_restricts [Std.IsLinearOrder τ] {o t : τ} (hot : o ≤ t)
    (L : Language) (E : U → Prop) (w : World U τ) :
    Restricts (projectionAt o E (afterPruning L E t .gruesome) w)
      (projectionAt o E (afterPruning L E t .referent) w) where
  narrower _ hx := (effective_class_referent L).mpr ((effective_class_pruned hot L).mp hx).1
  same _ hx :=
    let ⟨⟨hE, _⟩, hT⟩ := (effective_class_pruned hot L).mp hx
    (afterPruning_gruesome hE).trans
      ((and_iff_right hT).trans (afterPruning_referent hE).symm)
end Subsumption

/-! ## 5.9 Hume's question and reduction of the question (§5)

Hume's question asks simply: **why may an observed property be extended to unexamined instances,
when neither deductive entailment nor direct observation reports warrant it?** -/

section Hume
variable {W U : Type}

/-- **A prediction subject to Hume's question**: settled neither as true nor as false by prior experience (neither established nor refuted by observation reports or deduction). -/
def Humean (Exp P : W → Prop) : Prop := ¬ Settled Exp P ∧ ¬ Settled Exp fun w => ¬ P w

/-- Undetermined instances are precisely those instances of the antecedent whose prediction is subject to Hume's question. -/
theorem undetermined_iff_humean {Exp : W → Prop} {E : U → Prop} {K : W → U → Prop} {x : U} :
    Undetermined Exp E K x ↔ E x ∧ Humean Exp fun w => K w x := Iff.rfl

/-- **Hume's question answered**: reading `J P` as "`P` is justified", if every observed
instance has satisfied `K`, then extending `K` to any sub-region `R` of the projective class `cls`
is justified.

* Neutral on *why* such extensions are justified; assumes no laws on `J`.
* Applied to **pruned reports** (`Setting.Answered` in Part 7), since pruning normalises
  observation reports prior to Hume's question (for what happens without pruning, see `without_pruning`).
* Does not require a positive instance in the definition, as Hume's question itself does not mention it. -/
def HumeAnswered (J : (W → Prop) → Prop) (Exp : W → Prop) (E : U → Prop) (seen cls K : W → U → Prop) : Prop :=
  Settled Exp (fun w => Hyp (fun x => E x ∧ seen w x) (K w)) →
    ∀ R : W → U → Prop, Humean Exp (fun w => Hyp (fun x => cls w x ∧ R w x) (K w)) →
      J fun w => Hyp (fun x => cls w x ∧ R w x) (K w)

/-- A prediction that remains unsettled even when an extra condition is added to experience is unsettled by experience alone. -/
theorem Humean.weaken {Exp C P : W → Prop} (h : Humean (fun w => Exp w ∧ C w) P) : Humean Exp P :=
  ⟨fun hs => h.1 fun w hw => hs w hw.1, fun hs => h.2 fun w hw => hs w hw.1⟩
end Hume

section Beyond
variable {U τ : Type} [LE τ]

/-- **Extending predicate `X` beyond `t`**: emeralds not examined before `t` also satisfy `X`. -/
def ExtendBeyond (E : U → Prop) (t : τ) (X : World U τ → U → Prop) (w : World U τ) : Prop :=
  ∀ x, E x → ¬ w.T t x → X w x

variable {w₀ : World U τ} {E : U → Prop} {o t : τ}

/-- If green is projected, it is settled by experience that all emeralds examined so far are green (C3). -/
theorem seen_is_green (h : Commitments (Experience w₀ o) E World.G) {w : World U τ} (hw : Experience w₀ o w)
    {x : U} (hx : E x) (hs : w.T o x) : w.G x := by
  obtain ⟨r, hr, hxr⟩ := hs
  have ho : w₀.T o x := ⟨r, hr, (hw.exam x r hr).mp hxr⟩
  exact (hw.G x ho).mpr <| Classical.byContradiction fun hg =>
    h.C3 ⟨x, hx, fun v hv hvg => hg ((hv.G x ho).mp hvg)⟩

/-- C1–C3 hold for green iff there is an unexamined emerald, there is an examined emerald, and every examined emerald is green. -/
theorem commitments_iff_evidence : Commitments (Experience w₀ o) E World.G ↔
    (∃ x, E x ∧ ¬ w₀.T o x) ∧ (∃ x, E x ∧ w₀.T o x) ∧ ∀ x, E x → w₀.T o x → w₀.G x := by
  constructor
  · intro h
    exact ⟨h.C1.imp fun _ => class_of_green.mp,
      h.C2.imp fun x hx => ⟨hx.1, Classical.byContradiction fun hs => (class_of_green.mpr ⟨hx.1, hs⟩).2.1 hx.2⟩,
      fun x hx hs => seen_is_green h (Experience.refl w₀ o) hx hs⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy, hs⟩, hall⟩
    refine ⟨⟨x, class_of_green.mpr hx⟩, ⟨y, hy, fun w hw => (hw.G y hs).mpr (hall y hy hs)⟩, ?_⟩
    rintro ⟨z, hz, hn⟩
    by_cases hs : w₀.T o z
    · exact hn w₀ (Experience.refl w₀ o) (hall z hz hs)
    · exact (class_of_green.mpr ⟨hz, hs⟩).2.2 hn

/-- **Reduction of the question** (§5): the portion of the mentioned predicate's projection
lying outside the pruned tree's projective class (the difference of projective classes) is
precisely extending the mentioned predicate beyond `t` (in `GB`, "why may green be extended beyond `t`?"). -/
theorem beyond_is_extension [Std.IsLinearOrder τ] (hot : o ≤ t) (L : Language)
    (E : U → Prop) (w : World U τ) :
    (projectionAt o E (afterPruning L E t .gruesome) w).beyond (projectionAt o E (afterPruning L E t .referent) w) ↔
      ExtendBeyond E t (L.ref t) w := by
  constructor
  · intro h x hx ht
    have hs : ¬ w.T o x := fun hs => ht (evidence_inside hot hs)
    exact (afterPruning_referent hx).mp (h x ⟨(effective_class_referent L).mpr ⟨hx, hs⟩,
      fun hc => ht ((effective_class_pruned hot L).mp hc).2⟩)
  · rintro h x ⟨hc, hn⟩
    have hc' := (effective_class_referent L).mp hc
    exact (afterPruning_referent hc'.1).mpr (h x hc'.1 fun ht => hn ((effective_class_pruned hot L).mpr ⟨hc', ht⟩))

/-- **That extension is subject to Hume's question** (§5): even given prior experience and
all predictions of the pruned tree, whether the mentioned predicate extends beyond `t` is settled
neither as true nor as false. -/
/-- Whether the mentioned predicate may be extended beyond `t` is settled neither true nor false by experience so far.
The same holds when any condition `C` that holds in situations with no further observations is added to experience. -/
theorem extension_open [Std.IsLinearOrder τ] (hot : o ≤ t) (L : Language) (new : ∃ x, E x ∧ ¬ w₀.T o x)
    {C : World U τ → Prop} (rest : ∀ g b h, C (w₀.imagineRest o g b h)) :
    Humean (fun w => Experience w₀ o w ∧ C w) (ExtendBeyond E t (L.ref t)) := by
  obtain ⟨x, hx, hs⟩ := new
  have ok : ∀ {g b : U → Prop} {h : ∀ x, ¬ (g x ∧ b x)},
      Experience w₀ o (w₀.imagineRest o g b h) ∧ C (w₀.imagineRest o g b h) := ⟨imagineRest_experience, rest _ _ _⟩
  -- Colours of unexamined individuals can be chosen either way
  cases L
  · refine ⟨fun hset => ?_, fun hset => ?_⟩
    · exact (imagineRest_colours hs).1.mp <|
        hset _ (ok (g := fun _ => False) (b := fun _ => False) (h := fun _ h => h.1)) x hx fun hT =>
          hs (imagineRest_T (h := fun _ h => h.1) hT).2
    · exact hset _ (ok (g := fun _ => True) (b := fun _ => False) (h := fun _ h => h.2)) fun y _ hy =>
        (imagineRest_colours fun hs => hy (evidence_inside hot (imagineRest_seen hs))).1.mpr trivial
  · refine ⟨fun hset => ?_, fun hset => ?_⟩
    · have hT : ¬ (w₀.imagineRest o (fun _ => False) (fun _ => False) fun _ h => h.1).T t x := fun hT => hs (imagineRest_T hT).2
      exact (imagineRest_colours hs).2.mp <| (gruesome_outside hT).mp <|
        hset _ (ok (g := fun _ => False) (b := fun _ => False) (h := fun _ h => h.1)) x hx hT
    · exact hset _ (ok (g := fun _ => False) (b := fun _ => True) (h := fun _ h => h.1)) fun y _ hy => (gruesome_outside hy).mpr <|
        (imagineRest_colours fun hs => hy (evidence_inside hot (imagineRest_seen hs))).2.mpr trivial

/-- **That extension is the object of Hume's question** (§5). Even if every prediction of the pruned tree is granted in addition to experience so far,
whether the mentioned predicate may be extended beyond `t` is settled neither true nor false. -/
theorem extension_is_humean [Std.IsLinearOrder τ] (hot : o ≤ t) (L : Language)
    (new : ∃ x, E x ∧ ¬ w₀.T o x) :
    Humean (fun w => Experience w₀ o w ∧ (projectionAt o E (afterPruning L E t .gruesome) w).claim)
      (ExtendBeyond E t (L.ref t)) :=
  -- In a situation with no further observations, the pruned tree makes no predictions, so its claim holds vacuously
  extension_open hot L new fun _ _ _ _ hy =>
    let ⟨⟨_, hn⟩, hT⟩ := (effective_class_pruned hot L).mp hy
    absurd (imagineRest_T hT).1 hn
end Beyond

/-! ## 5.10 Adopting a language (§5.1, §6.1) -/

section Adoption
variable {U τ : Type} [LE τ] {E : U → Prop} {t : τ} {w : World U τ}

/-- §5.1: Extending the rival predicate beyond `t` is precisely extending the mentioned
predicate of the rival language (extending blue beyond `t` in `GB` is extending grue beyond `t` in `GB'`). -/
theorem rival_is_the_other_language :
    (ExtendBeyond E t (Language.GB.other t) w ↔ ExtendBeyond E t (Language.GB'.ref t) w) ∧
    (ExtendBeyond E t (Language.GB'.other t) w ↔ ExtendBeyond E t (Language.GB.ref t) w) :=
  ⟨forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hT => (gruesome_outside hT).symm,
   forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hT => gruesome_outside hT⟩

/-- The extensions of the two languages conflict whenever there is an emerald not examined before `t`; Projection Analysis does not choose between languages (§6.1). -/
theorem extensions_conflict (new : ∃ x, E x ∧ ¬ w.T t x) :
    ¬ (ExtendBeyond E t (Language.GB.ref t) w ∧ ExtendBeyond E t (Language.GB'.ref t) w) :=
  fun ⟨h₁, h₂⟩ => let ⟨x, hx, ht⟩ := new
    w.incompatible x ⟨h₁ x hx ht, (gruesome_outside ht).mp (h₂ x hx ht)⟩
end Adoption

/-! ## 5.11 Mutual mention (§6.1 end)

Without adopting either language—explaining green via grue and grue via green—no formula under
analysis can be fixed. -/

/-- Colour terms. -/
inductive Word | green | blue | grue | bleen

/-- Lexicon specifying whether a colour term is primitive (`none`) or expanded in terms of a list of other colour terms. -/
abbrev Glossary := Word → Option (List Word)

/-- The mention structure of word `a` terminates in primitive terms. -/
inductive Expandable (d : Glossary) : Word → Prop
  | asIs {a : Word} : d a = none → Expandable d a
  | unfold {a : Word} {l : List Word} : d a = some l → (∀ b, b ∈ l → Expandable d b) → Expandable d a

/-- The green–blue language: green and blue are primitive; grue and bleen expand via green and blue. -/
def glossaryGB : Glossary
  | .green | .blue => none
  | .grue | .bleen => some [.green, .blue]

/-- The grue–bleen language: grue and bleen are primitive; green and blue expand via grue and bleen. -/
def glossaryGB' : Glossary
  | .grue | .bleen => none
  | .green | .blue => some [.grue, .bleen]

/-- Mutual mention: green/blue expand via grue/bleen and vice versa. -/
def glossaryMutual : Glossary
  | .green | .blue => some [.grue, .bleen]
  | .grue | .bleen => some [.green, .blue]

/-- **§6.1: Under mutual mention, expansion cycles and fails to fix a formula under analysis**:
adopting either language allows every colour term to expand to primitives, whereas under mutual
mention no colour term terminates. -/
theorem mutual_reference_never_bottoms_out :
    (∀ a, Expandable glossaryGB a) ∧ (∀ a, Expandable glossaryGB' a) ∧ ∀ a, ¬ Expandable glossaryMutual a := by
  refine ⟨fun a => ?_, fun a => ?_, fun a h => ?_⟩
  · cases a
    · exact .asIs rfl
    · exact .asIs rfl
    all_goals exact .unfold (l := [.green, .blue]) rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> exact .asIs rfl)
  · cases a
    case grue => exact .asIs rfl
    case bleen => exact .asIs rfl
    all_goals exact .unfold (l := [.grue, .bleen]) rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> exact .asIs rfl)
  · induction h with
    | @asIs a h => cases a <;> cases h
    | @unfold a l h _ ih =>
      have : ∃ b, b ∈ l := by cases a <;> cases h <;> exact ⟨_, .head _⟩
      exact this.elim ih

end Grue
