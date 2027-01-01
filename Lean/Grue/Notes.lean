import Grue.Variants
/-!
# Part 8: Supplementary Propositions and Boundary Conditions

Verifies supplementary propositions concerning the argument's premises and boundary conditions:

1. Whole-formula pruning from the outset leaves the verdict on grue unchanged (8.1).
2. "Examined before `t`" is harmless with respect to the evidence (8.2).
3. Distinction between establishment and adoption, and normalisation of tautologies (8.3).
4. The language is fixed by how the question is written (8.4).
5. "Dog or cat" in the dark (8.5).
6. Comparison with a narrower reading of "settled truth value" (8.6).
7. Comparison of readings of projective-class restriction (8.7).
8. Polyadic predicates, including linked instances such as "married couples love one another" (8.8).
-/

namespace Grue
open Lit

/-! ## 8.1 Per-disjunct pruning vs. whole-formula pruning (§3.3, §7.4) -/

section Rules
variable {A : Type} [DecidableEq A] [Atoms A]

/-- Parameterises F1–F5 by the pruning stage (`stage`) used in F2 and F3.
The paper uses `twoStage` (per-disjunct pruning followed by whole-formula pruning); substituting
`wholeStage` prunes the whole formula from the outset. -/
def analyzeWith (stage : CtxB A → List (Cell A) → Option (List (Cell A)))
    (𝒜 : CtxB A) (Sig : List (RowB A)) (φ ψ : DNFL A) : List (List (CaseL A) × List (List (CaseL A))) :=
  List.map (fun b : Branch A => (b.ante.names, b.cons.map (·.names))) <|
    match stage 𝒜 (φ.map .plain), stage 𝒜 (ψ.map .plain) with
    | some as, some bs =>
      (as.filterMap fun a =>
        (stage (fun v => 𝒜 v && evalC v a.lits) bs).map fun cs => (⟨a, cs⟩ : Branch A))
      |>.map (fun b => { b with cons := b.cons.filter fun c => !clashB 𝒜 Sig (b.ante.lits ++ c.lits) })
      |>.filter fun b => !b.cons.isEmpty
    | _, _ => []

/-- Instantiating with `twoStage` recovers the paper's exact procedure. -/
theorem analyzeWith_paper (𝒜 : CtxB A) (Sig : List (RowB A)) (φ ψ : DNFL A) :
    analyzeWith twoStage 𝒜 Sig φ ψ = analyze 𝒜 Sig φ ψ := rfl
end Rules

open Sym in
/-- Whole-formula pruning from the outset leaves the pruned tree of grue unchanged (and
likewise for green in the grue–bleen language, reading `fst`/`snd` as `𝔊`/`𝔅`), because the blue
disjunct is dropped in F4, which already operates on the disjunction `1 ∨ 2` as a whole. -/
theorem grue_from_the_whole :
    analyzeWith wholeStage 𝒜 Sig ante cons = [([[pos E]], [[[pos T, pos fst]]])] ∧
    analyzeWith wholeStage 𝒜 Sig ante [[pos fst]] = [([[pos E]], [[[pos fst]]])] := by
  constructor <;> decide

open Examples Zoo in
/-- Cases where the two strategies diverge: for `corgi → (dog ∨ friendly)`, per-disjunct
pruning drops `dog` (entailed for corgis) and retains `friendly`, whereas whole-formula pruning
sees the entire disjunction as entailed and collapses it to `∅` (unprojected). -/
theorem corgi_dog_or_friendly :
    analyze (fun v => imp (v corgi) (v dog)) [] [[pos corgi]] [[pos dog], [pos friendly]] =
      [([[pos corgi]], [[[pos friendly]]])] ∧
    analyzeWith wholeStage (fun v => imp (v corgi) (v dog)) [] [[pos corgi]]
      [[pos dog], [pos friendly]] = [] := by
  constructor <;> decide

/-! ## 8.2 Harmlessness of "examined before `t`" on the evidence (§2.2, §3.3.3) -/

section Harmless
variable {U : Type}

/-- A green emerald is also grue iff it is examined before `t`. -/
theorem agreement_iff_examined {T G B : U → Prop} (hGB : ∀ x, ¬ (G x ∧ B x)) {x : U} (hG : G x) :
    𝔊 T G B x ↔ T x :=
  ⟨fun h => h.elim (·.1) fun h => absurd ⟨hG, h.2⟩ (hGB x), fun h => .inl ⟨h, hG⟩⟩

/-- **Necessary condition for the riddle**: §2.2 defines the boundary `Q` as a predicate
holding of all evidence at the time of projection. This condition is not merely sufficient but
necessary: a body of green evidence `Ev` simultaneously serves as evidence for grue iff every
instance in `Ev` is examined before `t`. Anyone posing the riddle therefore already grants `Tx`
for the evidence. -/
theorem riddle_needs_examined {Ev T G B : U → Prop} (hGB : ∀ x, ¬ (G x ∧ B x))
    (hG : ∀ x, Ev x → G x) : (∀ x, Ev x → 𝔊 T G B x) ↔ ∀ x, Ev x → T x :=
  ⟨fun h x hx => (agreement_iff_examined hGB (hG x hx)).mp (h x hx),
   fun h x hx => (agreement_iff_examined hGB (hG x hx)).mpr (h x hx)⟩
end Harmless

/-- **`Tx` is harmless on the evidence**: once `Tx` is established, conjoining `Tx` with any
content `X` does not alter whether it is established. (That it is *not* harmless for projection is
shown by `life_limited` and `effective_class_pruned` in Part 5.) -/
theorem examined_is_harmless {A : Type} {𝒜 : Ctx A} (s : Situation 𝒜) {Q : Val A → Prop}
    (hQ : s.Est Q) (X : Val A → Prop) : (s.Est fun v => Q v ∧ X v) ↔ s.Est X :=
  ⟨fun h v hv => (h v hv).2, fun h v hv => ⟨hQ v hv, h v hv⟩⟩

open Sym in
/-- **`Σ⁺ = {Tx⁺}` need not be assumed separately**: putting only the riddle's own premise
(that both green and grue are established for the positive instances, §3.3.3) into `Σ⁺` yields
the same pruning. -/
theorem grue_pruned_from_same_evidence :
    analyze 𝒜 [.est (· fst), .est fun v => evalD v cons] ante cons =
      [([[pos E]], [[[pos T, pos fst]]])] := by decide

/-! ## 8.3 Establishment vs. adoption

Two distinct notions appear in `∀X(X → X⁺)`:

* **Establishment** (`X⁺`) concerns the positive instances: `X` holds in every possibility left
  open by observation.
* **Adoption** (unmarked `X`) concerns what the report asserts: whatever is adopted is
  established, but not conversely.

Equivalent reports fall into two kinds (§3.4 end):

* those that prune to the same formula (e.g. `corgi` and `(F ∧ corgi) ∨ (¬F ∧ corgi)`), which
  are normalised to the same report by the definition of hollow schemas and pruning alone, with
  no separate assumption rejecting tautologies (`pruning_keeps_the_report`);
* those that do not prune to the same formula (e.g. `person` and `male ∨ female`), which remain
  distinct reports (`person_report`). -/

section Adoption
variable {A : Type}

open Examples Zoo in
/-- **Being established does not entail being adopted** (one-way dependence, §3.3.3):
adopting the report `corgi` entails that `dog` is established, but not that the report `dog` is adopted. -/
theorem corgi_report :
    let Γ : CtxB Zoo := fun v => imp (v corgi) (v dog)
    (∀ m : Model₃ Γ.toCtx [], m.Adopt (toCase [pos corgi]) → m.sit.Est fun v => v dog = true) ∧
    ∃ m : Model₃ Γ.toCtx [], m.Adopt (toCase [pos corgi]) ∧ ¬ m.Adopt (toCase [pos dog]) := by
  intro Γ
  constructor
  · intro m h v hv
    have h₁ : v corgi = true := m.bridge _ h v hv _ (.head _)
    have h₂ : Γ v = true := m.sit.analytic v hv
    simpa [Γ, imp, h₁] using h₂
  · have h : ¬ Clash Γ.toCtx [] (toCase [pos corgi]) := fun h =>
      absurd (clashB_iff (Sig := []).mpr h) (by decide)
    obtain ⟨m, hm⟩ := exists_only_of_not_clash h
    exact ⟨m, (hm _).mpr rfl, fun h' => absurd (sameCase_iff.mpr ((hm _).mp h')) (by decide)⟩

/-- **Report `D` is adopted**: following the paper, adoption is evaluated after pruning `D`
down to its deletion-minimal formulas—some cell pair of the pruned formula is adopted (if pruning
leaves `∅`, nothing is reported, §3.2.2). Under co-description, all co-description terms are read
conjunctively as adopted (§3.3.4). -/
def Model₃.Reports {𝒜 : Ctx A} {Sig : List (Row A)} (m : Model₃ 𝒜 Sig) (D : Formula A) : Prop :=
  ∀ N, PruningFrame.DeletionMinimal (𝔽 := dnfFrame 𝒜) D N → ∃ c, c ∈ N.1 ∧ (∃ l, l ∈ c) ∧ m.Adopt c

/-- **Pruning does not alter what is reported**: follows solely from the definition of hollow
schemas and pruning, with no assumptions on `m` (adoption). -/
theorem pruning_keeps_the_report {𝒜 : Ctx A} {Sig : List (Row A)} (m : Model₃ 𝒜 Sig) {D P : Formula A}
    (h : PruningFrame.Prunes (𝔽 := dnfFrame 𝒜) D P) : m.Reports D ↔ m.Reports P :=
  forall_congr' fun _ => imp_congr_left h.minimal_iff

/-- **A purely tautological report reports nothing**: that formulas entailed by Γ collapse
to `∅` (§3.2.2) follows from pruning itself, without assuming that tautologies cannot be adopted. -/
theorem tautology_alone_reports_nothing {𝒜 : Ctx A} {Sig : List (Row A)} (m : Model₃ 𝒜 Sig) {D : Formula A}
    (h : ∀ v, 𝒜 v → D.1.holds v) : ¬ m.Reports D := by
  classical
  intro hD
  obtain ⟨N, hN⟩ := PruningFrame.exists_minimal (𝔽 := dnfFrame 𝒜) D
  obtain ⟨c, hc, ⟨l, hl⟩, _⟩ := hD N hN
  -- Deleting all literals from cell pair `c` of `N` and all other cell pairs still remains equivalent to `D`
  let nothing : Case A := fun _ => False
  let E : DNF A := fun d => d = nothing
  have hdel : DeletesEq E N.1 := by
    refine ⟨fun d => if d = c then some nothing else none, ?_, ?_⟩
    · intro d e he
      dsimp only at he
      split at he
      · cases he; exact fun _ hk => hk.elim
      · cases he
    · intro d
      constructor
      · intro hd
        have hd : d = nothing := hd
        exact ⟨c, hc, by simp [hd]⟩
      · rintro ⟨e, _, he⟩
        dsimp only at he
        split at he
        · cases he; rfl
        · cases he
  have hne : E ≠ N.1 := fun e => by
    have : c ∈ E := e ▸ hc
    have : c = nothing := this
    exact (this ▸ hl : l ∈ nothing).elim
  refine hN.least ⟨E, hdel.finite N.2⟩ ⟨hdel, hne⟩ fun v hv => ?_
  exact ⟨fun _ => h v hv, fun _ => ⟨nothing, rfl, fun _ hk => hk.elim⟩⟩

/-- If `M` is the core formula of `D`, then `D` is adopted iff some non-empty cell pair of `M` is adopted. -/
theorem reports_iff_core {𝒜 : Ctx A} {Sig : List (Row A)} (m : Model₃ 𝒜 Sig) {D M : Formula A}
    (h : IsCore 𝒜 D M) : m.Reports D ↔ ∃ c, c ∈ M.1 ∧ (∃ l, l ∈ c) ∧ m.Adopt c :=
  ⟨fun hD => hD M ((h M).mpr rfl), fun hM N hN => (h N).mp hN ▸ hM⟩

open Examples Zoo in
/-- Example from §3.3.1: both `(F ∧ corgi) ∨ (¬F ∧ corgi)` and `corgi ∨ (F ∧ ¬F)` normalise
to `corgi`, so adopting either is equivalent to adopting `corgi`, with no extra assumption needed
to reject tautologies. -/
theorem tautology_is_normalised (m : Model₃ (CtxB.toCtx fun _ : Val Zoo => true) []) :
    (m.Reports (toFormula [[pos F, pos corgi], [neg F, pos corgi]]) ↔ m.Adopt (toCase [pos corgi])) ∧
    (m.Reports (toFormula [[pos corgi], [pos F, neg F]]) ↔ m.Adopt (toCase [pos corgi])) := by
  have one : (∃ c, c ∈ (toFormula [[pos corgi]]).1 ∧ (∃ l, l ∈ c) ∧ m.Adopt c) ↔
      m.Adopt (toCase [pos corgi]) :=
    ⟨fun ⟨_, ⟨l, hl, e⟩, _, ha⟩ => by cases List.mem_singleton.mp hl; exact e ▸ ha,
     fun ha => ⟨_, ⟨_, .head _, rfl⟩, ⟨pos corgi, .head _⟩, ha⟩⟩
  exact ⟨(reports_iff_core m (isCore_of_coreB (by decide))).trans one,
    (reports_iff_core m (isCore_of_coreB (by decide))).trans one⟩

open Examples Person in
/-- **Equivalent formulas with different core formulas remain distinct reports** (§3.4 end):
under `𝒜 = {person ↔ (male ∨ female)}`, `person` and `male ∨ female` are established together,
yet adopting `person` does not entail adopting `male ∨ female`. -/
theorem person_report :
    (∀ s : Situation 𝒜p.toCtx,
      (s.Est fun v => (toDNF [[pos person]]).holds v) ↔ s.Est fun v => (toDNF [[pos male], [pos female]]).holds v) ∧
    ∃ m : Model₃ 𝒜p.toCtx [], m.Reports (toFormula [[pos person]]) ∧
      ¬ m.Reports (toFormula [[pos male], [pos female]]) := by
  constructor
  · intro s
    have h := person_vs_male_or_female.1
    exact ⟨fun hs v hv => (h v (s.analytic v hv)).mp (hs v hv),
      fun hs v hv => (h v (s.analytic v hv)).mpr (hs v hv)⟩
  · have h : ¬ Clash 𝒜p.toCtx [] (toCase [pos person]) := fun h =>
      absurd (clashB_iff (Sig := []).mpr h) (by decide)
    obtain ⟨m, hm⟩ := exists_only_of_not_clash h
    refine ⟨m, (reports_iff_core m person_vs_male_or_female.2.1).mpr
      ⟨_, ⟨_, .head _, rfl⟩, ⟨pos person, .head _⟩, (hm _).mpr rfl⟩, ?_⟩
    rw [reports_iff_core m person_vs_male_or_female.2.2.1]
    rintro ⟨_, ⟨l, hl, rfl⟩, _, ha⟩
    have e := sameCase_iff.mpr ((hm _).mp ha)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact absurd e (by decide)
end Adoption

/-! ## 8.4 The written form of the question fixes the language (§5.1, §6.1)

The next two lemmas support `written_form_fixes_language`. -/

theorem toCase_pair_inj {A : Type} {a b c : Lit A} (h : toCase [a, b] = toCase [a, c]) : b = c := by
  have m : ∀ l, l ∈ [a, b] ↔ l ∈ [a, c] := fun l => iff_of_eq (congrFun h l)
  have h₁ := (m b).mp (.tail _ (.head _))
  have h₂ := (m c).mpr (.tail _ (.head _))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  rcases h₁ with rfl | h₁
  · rcases h₂ with h₂ | h₂ <;> exact h₂.symm
  · exact h₁

theorem toCase_cross {A : Type} {q x y : Lit A} (h : toCase [q, x] = toCase [q.flip, y]) :
    x = q.flip ∧ y = q := by
  have hf : q ≠ q.flip := by cases q <;> nofun
  have m : ∀ l, l ∈ [q, x] ↔ l ∈ [q.flip, y] := fun l => iff_of_eq (congrFun h l)
  have h₁ := (m q).mp (.head _)
  have h₂ := (m q.flip).mpr (.head _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  exact ⟨(h₂.resolve_left hf.symm).symm, (h₁.resolve_left hf).symm⟩

/-- Although properties alone do not fix which predicate is mentioned (`not_a_function_of_property`
in Part 4), the written form of the question does: from `(Qx ∧ Xx) ∨ (¬Qx ∧ Yx)`, the predicates
`X` and `Y` on each side of boundary `Q` are uniquely determined, leaving no separate problem of
language choice (§6.1). -/
theorem written_form_fixes_language {A : Type} {q x y x' y' : Lit A}
    (h : gruesomeDNF q x y = gruesomeDNF q x' y') : x = x' ∧ y = y' := by
  have mem : ∀ {l : CaseL A} {x y : Lit A}, toCase l ∈ gruesomeDNF q x y →
      toCase l = toCase [q, x] ∨ toCase l = toCase [q.flip, y] := by
    rintro l x y ⟨k, hk, e⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact .inl e
    · exact .inr e
  have fst : ∀ x y : Lit A, toCase [q, x] ∈ gruesomeDNF q x y := fun _ _ => ⟨_, .head _, rfl⟩
  have snd : ∀ x y : Lit A, toCase [q.flip, y] ∈ gruesomeDNF q x y :=
    fun _ _ => ⟨_, .tail _ (.head _), rfl⟩
  constructor
  · rcases mem (h ▸ fst x y) with e | e
    · exact toCase_pair_inj e
    · rcases mem (h ▸ fst x' y') with e' | e'
      · exact (toCase_pair_inj e').symm
      · exact (toCase_cross e).1.trans (toCase_cross e').1.symm
  · rcases mem (h ▸ snd x y) with e | e
    · rcases mem (h ▸ snd x' y') with e' | e'
      · exact (toCase_cross e.symm).2.trans (toCase_cross e'.symm).2.symm
      · exact (toCase_pair_inj e').symm
    · exact toCase_pair_inj e

/-! ## 8.5 "Dog or cat" in the dark (§3.3.3, §6.2)

Additional example (not in the paper), computed in Part 6:
* if the inability to distinguish them is **accidental**, `dog ∨ cat` is projected as is
  (`Examples.dogcat_by_accident`);
* if it **belongs to the setup**, `dog ∨ cat` is not projected (`Examples.dogcat_not_projected`),
  whereas reporting `animal` is projected (`Examples.dogcat_as_animal`).

The next theorem states the general principle behind the first case. -/

/-- **What the setup does not specify cannot justify pruning a disjunct in the third phase**
(§3.3.3, §6.2): if `Σ⁺` contains no non-establishment row, every disjunct compatible with the
established rows survives. -/
theorem silent_setup_prunes_nothing {A : Type} {𝒜 : Ctx A} {Sig : List (Row A)} {D : DNF A}
    (silent : ∀ X, Row.notEst X ∉ Sig) (possible : ∀ c, c ∈ D → ∃ v, Remaining 𝒜 Sig c v) :
    thirdPhase 𝒜 Sig D = D := by
  funext c
  refine propext ⟨(·.1), fun hc => ⟨hc, fun hclash => ?_⟩⟩
  rcases (clash_iff 𝒜 Sig c).mp hclash with h | ⟨X, hX, _⟩
  · exact h (possible c hc)
  · exact silent X hX

/-! ## 8.6 Comparison with a narrower reading of "settled truth value" (§3.2.1, §4)

Here undetermined instances are defined as instances falling under the antecedent whose truth
value is unsettled. Since the paper writes simply "undetermined instances of `h`", one might read
this more narrowly as "unexamined instances"; this section compares the two readings. -/

section Narrow
variable {U τ : Type} [LE τ]

/-- C1–C3 under the narrow reading: undetermined = unexamined; positive/negative = examined and found to satisfy/falsify `K`. -/
structure NarrowCommitments (w₀ : World U τ) (s : τ) (E : U → Prop) (K : World U τ → U → Prop) : Prop where
  C1 : ∃ x, E x ∧ ¬ w₀.T s x
  C2 : ∃ x, E x ∧ w₀.T s x ∧ K w₀ x
  C3 : ¬ ∃ x, E x ∧ w₀.T s x ∧ ¬ K w₀ x

/-- For green, the two readings coincide, which makes the difference easy to overlook. -/
theorem narrow_agrees_on_green {w₀ : World U τ} {s : τ} {E : U → Prop} :
    NarrowCommitments w₀ s E World.G ↔ Commitments (Experience w₀ s) E World.G := by
  have seen : ∀ {x}, E x → ¬ Undetermined (Experience w₀ s) E World.G x → w₀.T s x := fun hx h =>
    Classical.byContradiction fun hs => h (class_of_green.mpr ⟨hx, hs⟩)
  have pos : ∀ x, Positive (Experience w₀ s) E World.G x ↔ E x ∧ w₀.T s x ∧ w₀.G x := fun x =>
    ⟨fun ⟨hx, h⟩ => ⟨hx, seen hx fun hu => hu.2.1 h, h w₀ (.refl w₀ s)⟩,
     fun ⟨hx, hs, hg⟩ => ⟨hx, fun _ hw => (hw.G x hs).mpr hg⟩⟩
  have neg : ∀ x, Negative (Experience w₀ s) E World.G x ↔ E x ∧ w₀.T s x ∧ ¬ w₀.G x := fun x =>
    ⟨fun ⟨hx, h⟩ => ⟨hx, seen hx fun hu => hu.2.2 h, h w₀ (.refl w₀ s)⟩,
     fun ⟨hx, hs, hg⟩ => ⟨hx, fun _ hw h => hg ((hw.G x hs).mp h)⟩⟩
  constructor
  · exact fun ⟨c₁, c₂, c₃⟩ => ⟨c₁.imp fun _ => class_of_green.mpr, c₂.imp fun x => (pos x).mpr,
      fun h => c₃ (h.imp fun x => (neg x).mp)⟩
  · exact fun ⟨c₁, c₂, c₃⟩ => ⟨c₁.imp fun _ => class_of_green.mp, c₂.imp fun x => (pos x).mp,
      fun h => c₃ (h.imp fun x => (neg x).mpr)⟩

/-- For the pruned tree, however, they diverge: under the narrow reading, C1–C3 can remain
satisfied even past `t` until a new emerald is examined, so the declared lifespan may fail to expire.
The claim in §4 that passing `t` violates C3 holds under the unsettled-truth-value reading
(`expired_breaks_C3` in Part 5). -/
theorem narrow_reading_outlives_t : ∃ (w₀ : World Bool Nat) (t s : Nat), t < s ∧
    NarrowCommitments w₀ s (fun _ => True) (fun w => w.pruned t) ∧
    ¬ Commitments (Experience w₀ s) (fun _ => True) fun w => w.pruned t := by
  -- `false` is a green emerald examined at time `0`; `true` is an emerald that is never examined
  let w₀ : World Bool Nat := ⟨fun x r => x = false ∧ r = 0, fun x _ => x = true, fun _ => True, fun _ => False,
    fun _ h => h.2⟩
  have hf : ∀ r, w₀.T r false := fun r => ⟨0, Nat.zero_le r, rfl, rfl⟩
  refine ⟨w₀, 1, 2, by decide, ⟨⟨true, trivial, fun ⟨_, _, h⟩ => nomatch h.1⟩,
    ⟨false, trivial, hf 2, hf 1, trivial⟩, ?_⟩, life_limited.2 (by decide)⟩
  rintro ⟨x, _, ⟨_, _, hx⟩, h⟩
  exact h ⟨hx.1 ▸ hf 1, trivial⟩
end Narrow

/-! ## 8.7 Comparing readings of projective-class restriction (§4, §7.2)

`EffectiveClass` in Part 5 excludes instances that can only be negative instances regardless of
colour. One could alternatively read "effectively restricted by C3" (§4) temporally, excluding
instances that become negative instances before being examined. This section compares the two. -/

section Reading
variable {U τ : Type} {w v : World U τ} {E : U → Prop} {x : U} {o t : τ}

/-- **"Regardless of colour" is language-invariant**: varying green/blue freely is equivalent
to varying grue/bleen freely, so `EffectiveClass` does not favour the green–blue language. -/
theorem colour_in_either_language [LE τ] (t : τ) : OnlyColour w v x ↔
    v.exam = w.exam ∧ v.unexamined = w.unexamined ∧ ∀ y, y ≠ x →
      (𝔊 (v.T t) v.G v.B y ↔ 𝔊 (w.T t) w.G w.B y) ∧ (𝔅 (v.T t) v.G v.B y ↔ 𝔅 (w.T t) w.G w.B y) := by
  have T : v.exam = w.exam → v.T t = w.T t := fun h => by simp only [World.T, h]
  constructor
  · rintro ⟨h₁, h₂, hG, hB⟩
    exact ⟨h₁, h₂, fun y hy => by simp only [Gruesome, T h₁, hG y hy, hB y hy, and_self]⟩
  · rintro ⟨h₁, h₂, h⟩
    have key : ∀ y, y ≠ x → (v.G y ↔ w.G y) ∧ (v.B y ↔ w.B y) := fun y hy => by
      have := h y hy
      by_cases hT : w.T t y <;> simp_all [Gruesome]
    exact ⟨h₁, h₂, fun y hy => (key y hy).1, fun y hy => (key y hy).2⟩

/-- **Scope of `EffectiveClass`**: applied to a colour-independent consequent, it retains
only instances already satisfying the consequent, because it treats all non-colour conditions as
projective-class boundaries. Every application in Parts 5 and 7 concerns reports predicting colour predicates. -/
theorem colourless_content [LE τ] {K : World U τ → U → Prop} (hK : ∀ v, OnlyColour w v x → (K v x ↔ K w x))
    (h : EffectiveClass w o E K x) : K w x :=
  let ⟨_, v, hv, hk⟩ := h; (hK v hv).mp hk

/-- Temporal reading of the effective class: currently undetermined instances that never become negative instances before being examined. -/
def ExpiryClass [LE τ] (w : World U τ) (o : τ) (E : U → Prop) (K : World U τ → U → Prop) (x : U) : Prop :=
  Undetermined (Experience w o) E K x ∧
    ∀ s, o ≤ s → ¬ w.T s x → ¬ Negative (Experience w s) E K x

/-- **In §4, the temporal reading gives the same range** for both as-written and pruned reports, in both languages. -/
theorem expiry_agrees [LE τ] [LT τ] [Std.IsLinearOrder τ] [Std.LawfulOrderLT τ] (hot : o ≤ t) (L : Language) (r : Reported) :
    (ExpiryClass w o E (asWritten L E t r) x ↔ EffectiveClass w o E (asWritten L E t r) x) ∧
      (ExpiryClass w o E (afterPruning L E t r) x ↔ EffectiveClass w o E (afterPruning L E t r) x) := by
  have written : ∀ r, ExpiryClass w o E (asWritten L E t r) x ↔ EffectiveClass w o E (asWritten L E t r) x := fun r =>
    Iff.trans ⟨fun h => (class_of_written L r).mp h.1, fun h => ⟨(class_of_written L r).mpr h,
      fun _ _ hs hn => ((class_of_written L r).mpr ⟨h.1, hs⟩).2.2 hn.2⟩⟩ (effective_class_written L r).symm
  refine ⟨written r, ?_⟩
  cases r with
  | referent =>
    have h : ∀ (w : World U τ) x, E x → (afterPruning L E t .referent w x ↔ asWritten L E t .referent w x) :=
      fun _ _ hx => (afterPruning_referent hx).trans (asWritten_referent hx).symm
    exact (and_congr (judged_congr h x).2.2 (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      not_congr (judged_congr h x).2.1)).trans ((written _).trans (EffectiveClass.congr h).symm)
  | gruesome =>
    have h : ∀ s, _ := fun s => judged_congr (Exp := Experience w s) (E := E) (K := afterPruning L E t .gruesome)
      (K' := fun w => w.pruned t) (fun _ _ => pruned_trees_coincide) x
    refine ⟨fun ⟨hu, hn⟩ => ⟨hu, Classical.byContradiction fun hc => ?_⟩, fun hc => ⟨hc.1, fun s _ hs hn => ?_⟩⟩
    · -- An instance not examined before `t` becomes a negative instance at `t` while still unexamined
      have hs : ¬ w.T t x := fun hT => hc ⟨w.repaint (· = x) (fun _ => True) (fun _ => False) fun _ h => h.2, repaint_only,
        (pruned_trees_coincide hu.1).mpr ⟨hT, (repaint_colours (P := (· = x)) rfl).1.mpr trivial⟩⟩
      exact hn t hot hs ((h t).2.1.mpr ((lifespan_after (Std.le_refl t)).2 hu.1 hs))
    · obtain ⟨⟨hx, _⟩, hT⟩ := (effective_class_pruned hot L).mp hc
      exact ((h s).2.2.mpr ((lifespan_before (Std.not_le.mp fun hts => hs (evidence_inside hts hT))).2.2.mpr
        (class_of_green.mpr ⟨hx, hs⟩))).2.2 hn.2

/-- **For `GrueMon`, the temporal reading fails to narrow the range**: because whether an
unexamined emerald exists on a Monday is never settled before examination (`unseen_monday_open`
in Part 7), every unexamined emerald remains in `ExpiryClass`. What is restricted in
`GrueMon` is the range, not the time. -/
theorem expiry_misses_monday [LE τ] {Monday : τ → Prop} (hM : ∃ r, Monday r) (hx : E x) (hs : ¬ w.T o x) :
    ExpiryClass w o E (fun v x => OnMonday Monday v x ∧ v.G x) x := by
  -- While unexamined, the instance could still be a green emerald existing on a Monday
  have open' : ∀ s, ¬ w.T s x → ¬ Settled (Experience w s) fun v => ¬ (OnMonday Monday v x ∧ v.G x) := fun s hs h => by
    let u := w.imagineLife s x (fun _ => True)
    have hu : ∀ y, y = x → ¬ u.T s y := fun y e ⟨r, hr, _, h⟩ => hs ⟨r, hr, e ▸ h⟩
    exact h (u.repaint (· = x) (fun _ => True) (fun _ => False) fun _ h => h.2)
      (imagineLife_experience.trans (repaint_experience hu))
      ⟨(imagineLife_monday hs).mpr (hM.imp fun _ h => ⟨h, trivial⟩), (repaint_colours (P := (· = x)) rfl).1.mpr trivial⟩
  refine ⟨⟨hx, fun h => ?_, open' o hs⟩, fun s _ hs hn => open' s hs hn.2⟩
  exact (repaint_colours (P := (· = x)) rfl).1.mp
    (h (w.repaint (· = x) (fun _ => False) (fun _ => False) fun _ h => h.1) (repaint_experience fun _ e => e ▸ hs)).2
end Reading

/-! ## 8.8 Polyadic Predicates (§2.1)

The paper restricts notation to monadic predicates "to avoid cluttering the notation" and notes that "all arguments in this paper should be read as extending to polyadic predicates in general."
Because the main theorem does not depend on the type of instances `C`, treating an `n`-tuple of individuals as a single instance turns an `n`-ary predicate into a monadic predicate over `C`,
so the main theorem applies directly. The same holds for the variant theorems in §7.

What counts as a single instance depends on the predicate:
* For order-sensitive predicates such as "x is a parent of y", `(a, b)` and `(b, a)` are distinct instances (`argument_for_pairs`).
* For symmetric predicates such as "x and y love each other", observing that `a` and `b` love each other settles `(b, a)` as well; hence one may treat an unordered pair `{a, b}` as a single instance (`argument_for_couples`),
  or treat `(a, b)` and `(b, a)` as separate linked instances where one cannot be changed without the other (`linked_pairs_are_possible`).

**Even when instances are linked**, the main theorem applies whenever the five premises hold, because Premise 4 speaks of each unsettled instance without requiring other instances to remain fixed.
What matters here is not the arity of the predicate, but the linkage among instances:
* Any instance settled deductively from observed instances is also a positive instance of green, and so must lie inside the boundary (Premise 2; the condition on `Q` in §2.2).
* Even if some instances outside the boundary are deductively settled to be green, Premise 5 can still hold: those instances remain part of the difference, and clause 6 states that the difference *as a whole* is neither settled true nor settled false.
  Premise 5 excludes only cases where granting that every emerald inside the boundary is green already settles whether green may be extended outside the boundary. -/

section Relations
variable {D : Type}

/-- A hypothesis over pairs `(x, y)` states the same thing as `∀x∀y(Mxy → Lxy)` (§2.1). -/
theorem pair_hypothesis (M L : D → D → Prop) :
    Hyp (fun p : D × D => M p.1 p.2) (fun p => L p.1 p.2) ↔ ∀ x y, M x y → L x y :=
  ⟨fun h x y hx => h (x, y) hx, fun h p hp => h p.1 p.2 hp⟩

/-- **The argument for `n`-ary predicates.** States the concluding clauses of `argument` for `n`-tuples of individuals:
the difference between the two projections is extending the mentioned predicate beyond the boundary, which is the object of Hume's question and closes in tandem with any answer to it. -/
theorem argument_for_relations {n : Nat} (Q : Question (Fin n → D)) (L : Language) :
    (∀ w, Q.known w → (Q.difference L w ↔ w.extension L)) ∧
      (Q.Extendable L →
        Humean (fun w => Q.known w ∧ (Q.projection (State.pruned L .gruesome) w).claim) (Q.difference L) ∧
        ∀ J, (∀ r, Q.Answered (State.pruned L r) J) → J (Q.difference L)) :=
  let ⟨_, _, _, _, h₅, h⟩ := argument Q L
  ⟨fun w hw => (h₅ w hw).2, h⟩

/-- **The binary case written explicitly with `x` and `y`.** Read `E` as "x is a parent of y", `G` as "x loves y", and `T` as "(x, y) is examined before `t`".
The gruesome report is pruned to "(x, y) is examined before `t` and x loves y", and the remaining difference is extending "x loves y" to pairs not examined before `t`. -/
theorem argument_for_pairs (Q : Question (D × D)) :
    (∀ (w : State (D × D)) x y, w.E (x, y) → (w.pruned .GB .gruesome (x, y) ↔ w.T (x, y) ∧ w.G (x, y))) ∧
      (∀ w, Q.known w → (Q.difference .GB w ↔ ∀ x y, w.E (x, y) → ¬ w.T (x, y) → w.G (x, y))) ∧
      (Q.Extendable .GB →
        Humean (fun w => Q.known w ∧ (Q.projection (State.pruned .GB .gruesome) w).claim) (Q.difference .GB) ∧
        ∀ J, (∀ r, Q.Answered (State.pruned .GB r) J) → J (Q.difference .GB)) :=
  let ⟨_, ⟨_, h₂⟩, _, _, h₅, h⟩ := argument Q .GB
  ⟨fun w x y hx => (h₂ w (x, y) hx).2,
    fun w hw => (h₅ w hw).2.trans ⟨fun h x y => h (x, y), fun h p => h p.1 p.2⟩, h⟩

/-- **Unordered pair** `{x, y}`, identifying `(x, y)` with `(y, x)`. -/
def Couple (D : Type) : Type := Quot fun p q : D × D => q = (p.2, p.1)

/-- The unordered pair `{x, y}` formed from `x` and `y`. -/
def couple (x y : D) : Couple D := Quot.mk _ (x, y)

/-- `{x, y}` and `{y, x}` are the same unordered pair. -/
theorem couple_comm (x y : D) : couple x y = couple y x := Quot.sound rfl

/-- Lifts a symmetric binary predicate `M` to unordered pairs. -/
def onCouple (M : D → D → Prop) (sym : ∀ x y, M x y → M y x) : Couple D → Prop :=
  Quot.lift (fun p => M p.1 p.2) fun p q h => by subst h; exact propext ⟨sym _ _, sym _ _⟩

/-- The §2.1 example "married couples love one another" read over unordered pairs `{x, y}` states the same thing as `∀x∀y(Mxy → Lxy)`. -/
theorem couple_hypothesis {M L : D → D → Prop} (hM : ∀ x y, M x y → M y x) (hL : ∀ x y, L x y → L y x) :
    Hyp (onCouple M hM) (onCouple L hL) ↔ ∀ x y, M x y → L x y :=
  ⟨fun h x y hx => h (couple x y) hx, fun h p => by
    induction p using Quot.ind with
    | _ q => exact h q.1 q.2⟩

/-- **The argument for unordered pairs.** Read `E` as "x and y are married" and `G` as "x and y love each other".
Since `{a, b}` counts as a single instance, observing `{a, b}` settles `{b, a}` as well (final two conjuncts). -/
theorem argument_for_couples (Q : Question (Couple D)) :
    (∀ (w : State (Couple D)) x y, w.E (couple x y) → (w.pruned .GB .gruesome (couple x y) ↔ w.T (couple x y) ∧ w.G (couple x y))) ∧
      (∀ w, Q.known w → (Q.difference .GB w ↔ ∀ x y, w.E (couple x y) → ¬ w.T (couple x y) → w.G (couple x y))) ∧
      (Q.Extendable .GB →
        Humean (fun w => Q.known w ∧ (Q.projection (State.pruned .GB .gruesome) w).claim) (Q.difference .GB) ∧
        ∀ J, (∀ r, Q.Answered (State.pruned .GB r) J) → J (Q.difference .GB)) ∧
      ∀ (w : State (Couple D)) x y, (w.T (couple x y) ↔ w.T (couple y x)) ∧ (w.G (couple x y) ↔ w.G (couple y x)) :=
  let ⟨_, ⟨_, h₂⟩, _, _, h₅, h⟩ := argument Q .GB
  ⟨fun w x y hx => (h₂ w (couple x y) hx).2,
    fun w hw => (h₅ w hw).2.trans ⟨fun h x y => h (couple x y), fun h p => by
      induction p using Quot.ind with
      | _ q => exact h q.1 q.2⟩, h,
    fun w x y => by rw [couple_comm x y]; exact ⟨.rfl, .rfl⟩⟩

/-- A temporal setting also exists for ordered pairs, so all five premises of the main theorem are satisfied (Part 7(b) `Setting.question`, `Setting.extendable`). -/
theorem pairs_are_possible : ∃ S : Setting (Bool × Bool) Nat, S.o < S.t ∧ ∃ x y, S.E (x, y) ∧ ¬ S.actual.T S.t (x, y) := by
  let w : World (Bool × Bool) Nat := ⟨fun p r => p = (false, false) ∧ r = 0, fun p _ => p ≠ (false, false), fun _ => True, fun _ => False,
    fun _ h => h.2⟩
  have unseen : ∀ s, ¬ w.T s (false, true) := fun _ ⟨_, _, h, _⟩ => nomatch h
  exact ⟨⟨⟨fun _ => True, w, 0, commitments_iff_evidence.mpr ⟨⟨(false, true), trivial, unseen 0⟩,
    ⟨(false, false), trivial, 0, Nat.le_refl 0, rfl, rfl⟩, fun _ _ _ => trivial⟩⟩, 1, Nat.zero_le 1⟩, Nat.zero_lt_one, false, true, trivial, unseen 1⟩

/-- Two married couples: 0 with 1, and 2 with 3. -/
abbrev married (x y : Fin 4) : Prop := (x, y) ∈ [((0 : Fin 4), (1 : Fin 4)), (1, 0), (2, 3), (3, 2)]

/-- A temporal setting also exists for unordered pairs, satisfying all five premises: couple {0, 1} is observed to love each other, while {2, 3} is not examined before `t`.
Since {0, 1} is examined, {1, 0} is examined too. -/
theorem couples_are_possible : ∃ S : Setting (Couple (Fin 4)) Nat, S.o < S.t ∧ (∀ x y, S.E (couple x y) ↔ married x y) ∧
    S.actual.T S.o (couple 0 1) ∧ S.actual.T S.o (couple 1 0) ∧ ¬ S.actual.T S.t (couple 2 3) := by
  have sym : ∀ x y, married x y → married y x := by decide +revert
  have ne : couple (2 : Fin 4) 3 ≠ couple 0 1 := fun e => by
    have := congrArg (onCouple (fun x y => x.val + y.val = 5) fun _ _ h => (Nat.add_comm ..).trans h) e
    exact absurd (this.mp rfl) (by show ¬ (0 + 1 = 5); decide)
  let w : World (Couple (Fin 4)) Nat := ⟨fun p r => p = couple 0 1 ∧ r = 0, fun p _ => p ≠ couple 0 1, fun _ => True, fun _ => False, fun _ h => h.2⟩
  have unseen : ∀ s, ¬ w.T s (couple 2 3) := fun _ ⟨_, _, h, _⟩ => ne h
  exact ⟨⟨⟨onCouple married sym, w, 0, commitments_iff_evidence.mpr ⟨⟨couple 2 3, (by decide : married 2 3), unseen 0⟩,
    ⟨couple 0 1, (by decide : married 0 1), 0, Nat.le_refl 0, rfl, rfl⟩, fun _ _ _ => trivial⟩⟩, 1, Nat.zero_le 1⟩, Nat.zero_lt_one,
    fun _ _ => .rfl, ⟨0, Nat.le_refl 0, rfl, rfl⟩, ⟨0, Nat.le_refl 0, couple_comm 1 0, rfl⟩, unseen 1⟩

/-- **Witness with linked instances.** For the same two couples, we now count `(x, y)` and `(y, x)` as distinct instances while loving each other remains symmetric.
Observing that 0 and 1 love each other makes both `(0, 1)` and `(1, 0)` positive instances, while the unsettled `(2, 3)` and `(3, 2)` cannot be changed independently.
Even so, all five premises of the main theorem hold in both languages. -/
theorem linked_pairs_are_possible : ∃ Q : Question (Fin 4 × Fin 4), (∀ L, Q.Extendable L) ∧
    (∀ w, Q.known w → ∀ x y, (w.E (x, y) ↔ married x y) ∧ (w.G (x, y) ↔ w.G (y, x))) ∧
    Q.Positive State.G (0, 1) ∧ Q.Positive State.G (1, 0) ∧ Q.Open (2, 3) ∧ Q.Open (3, 2) := by
  -- Observed ordered pairs
  let seen (p : Fin 4 × Fin 4) : Prop := p = (0, 1) ∨ p = (1, 0)
  -- State in which `x` and `y` love each other iff `m x y`
  let w (m : Fin 4 → Fin 4 → Prop) : State (Fin 4 × Fin 4) :=
    ⟨fun p => married p.1 p.2, seen, fun p => m p.1 p.2, fun p => ¬ m p.1 p.2, fun _ h => h.2 h.1⟩
  -- Beyond who is married and which pairs were observed, all that is known is symmetry of loving and that 0 and 1 love each other
  let known (v : State (Fin 4 × Fin 4)) : Prop := ∃ m, (∀ x y, m x y → m y x) ∧ m 0 1 ∧ v = w m
  -- Situation where everyone loves everyone, and situation where only 0 and 1 love each other
  have all : known (w fun _ _ => True) := ⟨fun _ _ => True, fun _ _ => id, trivial, rfl⟩
  have only : known (w fun x y => seen (x, y)) := ⟨fun x y => seen (x, y), by simp only [seen]; decide, .inl rfl, rfl⟩
  have positive : ∀ c, seen c → Settled known fun v => v.E c ∧ v.G c := by
    rintro _ (rfl | rfl) _ ⟨m, sym, h, rfl⟩
    · exact ⟨(by decide : married 0 1), h⟩
    · exact ⟨(by decide : married 1 0), sym _ _ h⟩
  have opened : ∀ c, ¬ seen c → (⟨known, w fun _ _ => True⟩ : Scene (Fin 4 × Fin 4)).Open c :=
    fun c hc => ⟨fun h => hc (h _ only), fun h => h _ all trivial⟩
  have new : ¬ seen (2, 3) ∧ ¬ seen (3, 2) := by simp only [seen]; decide
  have wed : married 2 3 := by decide
  let Q : Question (Fin 4 × Fin 4) := {
    known := known
    actual := w fun _ _ => True
    projected := {
      C1 := ⟨(2, 3), wed, fun h => (opened _ new.1).1 fun v hv => (h v hv).2, fun h => (opened _ new.1).2 fun v hv => (h v hv).2⟩
      C2 := ⟨(0, 1), positive _ (.inl rfl)⟩
      C3 := fun ⟨_, h⟩ => (h _ all).2 trivial }
    same_evidence := fun c hc v hv => by
      have hs : seen c := Classical.byContradiction fun hs => (opened c hs).1 fun v hv => (hc v hv).2
      have hT : v.T c := by obtain ⟨m, _, _, rfl⟩ := hv; exact hs
      exact ⟨(hc v hv).1, .inl ⟨hT, (hc v hv).2⟩⟩
    free := fun c hc v hv => by
      have hs : ¬ seen c := fun hs => hc.1 fun v hv => (positive c hs v hv).2
      obtain ⟨m, _, _, rfl⟩ := hv
      exact ⟨⟨_, all, .rfl, trivial⟩, _, only, .rfl, hs⟩ }
  refine ⟨Q, fun L => ?_, ?_, positive _ (.inl rfl), positive _ (.inr rfl), opened _ new.1, opened _ new.2⟩
  · cases L
    · exact ⟨⟨_, all, fun _ _ => trivial, (2, 3), wed, new.1⟩, _, only, fun _ _ h => h, (2, 3), wed, new.1, new.1⟩
    · exact ⟨⟨_, only, fun c _ => (Classical.em (seen c)).imp (fun h => ⟨h, h⟩) fun h => ⟨h, h⟩, (2, 3), wed, new.1⟩,
        _, all, fun _ _ _ => trivial, (2, 3), wed, new.1, fun h => h.elim (fun h => new.1 h.1) fun h => h.2 trivial⟩
  · rintro _ ⟨m, sym, _, rfl⟩ x y
    exact ⟨.rfl, sym x y, sym y x⟩
end Relations

end Grue
