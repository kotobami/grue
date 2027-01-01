import Grue.Riddle
import Grue.Procedure
/-!
# Part 4: Analysing the Projection of grue (Paper §§4, 5.1, 3.3.3)

We prove F1–F5 of §4 of the paper step by step as theorems. On that basis, we establish:
* that the same result holds for gruesome predicates in general—both when X and Y are written as single atomic predicates (4.4 `gruesome_survivors`) and when they are arbitrarily compound (4.6 `gruesome_in_general`);
* that bad-faith weakening in general is pruned from its trigger condition (the added property is not established) together with the fact that the original content is observed (4.7);
* that both gruesome antecedents and pruning by non-establishment can be treated within a single unified framework (4.8);
* what the conclusion depends on (one-way dependence, order of pruning, and the ethics of formalisation).
-/

namespace Grue
open Lit

/-! ## 4.1 Setup (F1) -/

/-- The atomic predicates of §2.2. `fst` and `snd` represent the two colour predicates.
In the **green–blue language**, `fst` is read as green and `snd` as blue; in the **grue–bleen language**, `fst` is read as 𝔊 (grue) and `snd` as 𝔅 (bleen).
The calculation does not know which reading is intended, so the computational theorems below hold simultaneously for both languages (§5.1). -/
inductive Sym
  /-- is an emerald -/
  | E
  /-- is examined before t -/
  | T
  /-- the first colour (green / 𝔊) -/
  | fst
  /-- the second colour (blue / 𝔅) -/
  | snd
  deriving DecidableEq, Repr

instance : Atoms Sym := ⟨[.E, .T, .fst, .snd], by intro a; cases a <;> simp⟩

open Sym

/-- 𝒜 = {Gx → ¬Bx}: the two colours are incompatible. -/
def 𝒜 : CtxB Sym := fun v => !v fst || !v snd

/-- Σ⁺ = {Tx⁺}: it is established that the positive instances were examined before t. -/
def Sig : List (RowB Sym) := [.est (· T)]

/-- Antecedent content `Ex`. -/
def ante : DNFL Sym := [[pos E]]
/-- Consequent content `(Tx ∧ Gx) ∨ (¬Tx ∧ Bx)`. Following the ethics of formalisation (§3.1.3), the mention structure is unfolded and made explicit. -/
def cons : DNFL Sym := [[pos T, pos fst], [neg T, pos snd]]

/-! ## 4.2 F2 and F3: No Pruning Occurs -/

/-- F2 antecedent content: `Ex` remains unchanged. -/
theorem F2_ante : IsCore 𝒜.toCtx (toFormula ante) (toFormula ante) :=
  isCore_of_coreB (by decide)

/-- F2 consequent content (per disjunct): neither `Tx ∧ Gx` nor `¬Tx ∧ Bx` is pruned on its own. -/
theorem F2_cells : ∀ c, c ∈ cons → IsCore 𝒜.toCtx (toFormula [c]) (toFormula [c]) := by
  intro c hc
  simp only [cons, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact isCore_of_coreB (by decide)

/-- F2 consequent content (as a whole): unchanged. -/
theorem F2_cons : IsCore 𝒜.toCtx (toFormula cons) (toFormula cons) :=
  isCore_of_coreB (by decide)

/-- Context of the second pruning phase: Γ = 𝒜 ∪ {Ex′}. -/
def Γ₂ : CtxB Sym := fun v => 𝒜 v && v E

/-- F3 (per cell pair): unchanged. -/
theorem F3_cells : ∀ c, c ∈ cons → IsCore Γ₂.toCtx (toFormula [c]) (toFormula [c]) := by
  intro c hc
  simp only [cons, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact isCore_of_coreB (by decide)

/-- F3 (per branch): unchanged. -/
theorem F3_cons : IsCore Γ₂.toCtx (toFormula cons) (toFormula cons) :=
  isCore_of_coreB (by decide)

/-! ## 4.3 F4: The Third Pruning Phase -/

/-- Cell pair 1: `Ex′ ∧ (Tx ∧ Gx)`. -/
def pair₁ : CaseL Sym := [pos E, pos T, pos fst]
/-- Cell pair 2: `Ex′ ∧ (¬Tx ∧ Bx)`. -/
def pair₂ : CaseL Sym := [pos E, neg T, pos snd]

/-- §4: 'cell pair 2 is inconsistent with Γ'. -/
theorem pair₂_clash : Clash 𝒜.toCtx (Sig.map RowB.toRow) (toCase pair₂) :=
  clashB_iff.mp (by decide)

/-- The same point derived solely from the laws of Part 3, 3.1: confronting 'not examined before t and blue' directly with Σ⁺ = {Tx⁺} yields a contradiction.
All that is used is 'an inconsistent positive-instance situation such as X⁺∧(¬X)⁺ is impossible' and ∀X(X → X⁺), both of which are stated in the paper (§3.3.3). -/
theorem pair₂_not_adopted (R : Report 𝒜.toCtx) (hT : R.Est fun v => v T = true) :
    ¬ R.Adopt (toCase pair₂) := R.not_adopt_of_est hT fun v _ hc hv => by
  have : v T = false := hc (neg T) (.tail _ (.head _))
  rw [hv] at this; cases this

/-- Cell pair 1 is not inconsistent with Γ. -/
theorem pair₁_no_clash : ¬ Clash 𝒜.toCtx (Sig.map RowB.toRow) (toCase pair₁) :=
  fun h => absurd (clashB_iff.mpr h) (by decide)

/-- F4: 'the disjunction of cell pairs 1 and 2 is pruned to cell pair 1'. -/
theorem F4 : thirdPhase 𝒜.toCtx (Sig.map RowB.toRow) (toDNF [pair₁, pair₂]) = toDNF [pair₁] := by
  refine DNF.ext fun c => ⟨?_, ?_⟩
  · rintro ⟨⟨l, hl, rfl⟩, hc⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩
    · exact absurd pair₂_clash hc
  · rintro ⟨l, hl, rfl⟩
    cases List.mem_singleton.mp hl
    exact ⟨⟨_, List.mem_cons_self, rfl⟩, pair₁_no_clash⟩

/-- The full F1–F5 calculation: the pruned tree is `∀x(Ex → (Tx ∧ Gx))`. -/
theorem grue_pruned :
    analyze 𝒜 Sig ante cons = [([[pos E]], [[[pos T, pos fst]]])] := by decide

/-- The projection of the mentioned predicate (green in the green–blue language, 𝔊 in the grue–bleen language) undergoes no pruning. -/
theorem referent_unpruned :
    analyze 𝒜 Sig ante [[pos fst]] = [([[pos E]], [[[pos fst]]])] := by decide

/-- The same result stated not for the calculator, but for the paper's procedure itself (Part 2(g) `Run`).
Regardless of the pruning phase or the order in which pruning is performed, the only cell pair remaining at the end has antecedent `Ex` and consequent `Tx ∧ Gx`. -/
theorem grue_run {V : Case Sym → Case Sym → Prop}
    (h : Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF ante) (toDNF cons) V) (a c : Case Sym) :
    V a c ↔ a = toCase [pos E] ∧ c = toCase [pos T, pos fst] := by
  rw [h.iff_analyze, show analyzeCells 𝒜 Sig ante cons =
    [⟨⟨[pos E], [[pos E]], false⟩, [⟨[pos T, pos fst], [[pos T, pos fst]], false⟩]⟩] by decide]
  exact hasPair_single

/-- For the projection of the mentioned predicate, the only remaining cell pair has antecedent `Ex` and consequent `Gx`. -/
theorem referent_run {V : Case Sym → Case Sym → Prop}
    (h : Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF ante) (toDNF [[pos fst]]) V) (a c : Case Sym) :
    V a c ↔ a = toCase [pos E] ∧ c = toCase [pos fst] := by
  rw [h.iff_analyze, show analyzeCells 𝒜 Sig ante [[pos fst]] =
    [⟨⟨[pos E], [[pos E]], false⟩, [⟨[pos fst], [[pos fst]], false⟩]⟩] by decide]
  exact hasPair_single

/-! ## 4.4 Gruesome Predicates in General -/

variable {A : Type}

/-- Negation of a literal. -/
def Lit.flip : Lit A → Lit A
  | .pos a => .neg a
  | .neg a => .pos a

theorem Lit.flip_holds {v : Val A} {l : Lit A} : l.flip.holds v ↔ ¬ l.holds v := by
  cases l <;> simp [Lit.flip, Lit.holds]

/-- §2.2 `(Qx∧Xx)∨(¬Qx∧Yx)`. -/
def gruesomeDNF (q x y : Lit A) : DNF A := toDNF [[q, x], [q.flip, y]]

theorem gruesomeDNF_holds {q x y : Lit A} {v : Val A} :
    (gruesomeDNF q x y).holds v ↔ (q.holds v ∧ x.holds v) ∨ (¬ q.holds v ∧ y.holds v) := by
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact .inl ⟨h q (by simp [toCase, Membership.mem]; exact .head _),
        h x (by exact .tail _ (.head _))⟩
    · exact .inr ⟨Lit.flip_holds.mp (h q.flip (.head _)), h y (.tail _ (.head _))⟩
  · rintro (⟨hq, hx⟩ | ⟨hq, hy⟩)
    · refine ⟨_, ⟨_, List.mem_cons_self, rfl⟩, fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hq
      · cases List.mem_singleton.mp hl; exact hx
    · refine ⟨_, ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩, fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Lit.flip_holds.mpr hq
      · cases List.mem_singleton.mp hl; exact hy

/-- **General theorem for gruesome predicates** (§§2.2, 4, 7).
Suppose Q, X, and Y are each written as a single atomic predicate (or its negation). For any context Γ, assume only:
* `hXY`: X and Y are incompatible under Γ (§2.2: 'any predicate Y incompatible with X');
* `hne`: the formula under analysis is not entailed by Γ (if it were, it would prune to ∅ and would not be projected at all).

For any Γ-equivalent formula D obtained from `(Qx ∧ Xx) ∨ (¬Qx ∧ Yx)` solely by deletion (i.e. without conjunctive overlay), any case compatible with `Q` is Γ-equivalent to `Qx ∧ Xx`. Taking Γ = 𝒜 ∪ {antecedent cell}, a 'case compatible with Q' is precisely a case that survives the third pruning phase under Σ⁺ = {Qx⁺}.
Thus, as long as X and Y are written as single predicates, no matter what Y is chosen, no arbitrary prediction induced by `Y` survives.
The case where X and Y are compound is examined in 4.6. -/
theorem gruesome_survivors {Γ : Ctx A} {q x y : Lit A} {D : DNF A}
    (hXY : ∀ v, Γ v → ¬ (x.holds v ∧ y.holds v))
    (hne : ¬ ∀ v, Γ v → (gruesomeDNF q x y).holds v)
    (hd : DeletesEq D (gruesomeDNF q x y)) (he : GEquiv Γ D (gruesomeDNF q x y))
    {c : Case A} (hc : c ∈ D) (hcomp : ∃ v, Γ v ∧ c.holds v ∧ q.holds v) :
    ∀ v, Γ v → (c.holds v ↔ q.holds v ∧ x.holds v) := by
  have ent : ∀ v, Γ v → c.holds v → (q.holds v ∧ x.holds v) ∨ (¬ q.holds v ∧ y.holds v) :=
    fun v hv h => gruesomeDNF_holds.mp ((he v hv).mp ⟨c, hc, h⟩)
  have hnonempty : ∃ l, l ∈ c := Classical.byContradiction fun hn => hne fun v hv =>
    (he v hv).mp ⟨c, hc, fun l hl => absurd ⟨l, hl⟩ hn⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, hsub⟩ := hd.sub hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  intro v hv
  rcases hm with rfl | rfl
  · -- c is a subset of {Q, X}
    constructor
    · intro h
      rcases ent v hv h with h' | ⟨hnq, hy⟩
      · exact h'
      · -- c does not contain Q, so it consists solely of X; then X and Y would be compatible
        obtain ⟨l, hl⟩ := hnonempty
        rcases List.mem_cons.mp (hsub l hl) with rfl | hl'
        · exact absurd (h _ hl) hnq
        · cases List.mem_singleton.mp hl'
          exact absurd ⟨h _ hl, hy⟩ (hXY v hv)
    · rintro ⟨hq, hx⟩ l hl
      rcases List.mem_cons.mp (hsub l hl) with rfl | hl'
      · exact hq
      · cases List.mem_singleton.mp hl'; exact hx
  · -- c is a subset of {¬Q, Y}; if it is compatible with Q, it is contradictory
    exfalso
    obtain ⟨w, hw, hcw, hqw⟩ := hcomp
    obtain ⟨l, hl⟩ := hnonempty
    rcases ent w hw hcw with ⟨_, hx⟩ | ⟨hnq, _⟩
    · rcases List.mem_cons.mp (hsub l hl) with rfl | hl'
      · exact Lit.flip_holds.mp (hcw _ hl) hqw
      · cases List.mem_singleton.mp hl'
        exact hXY w hw ⟨hx, hcw _ hl⟩
    · exact hnq hqw

/-- A surviving case does in fact exist (provided `Q ∧ X` is possible). Combined with the theorem above,
what survives the third pruning phase is precisely `Qx ∧ Xx`. -/
theorem gruesome_survivor_exists {Γ : Ctx A} {q x y : Lit A} {D : DNF A}
    (he : GEquiv Γ D (gruesomeDNF q x y)) (hpos : ∃ v, Γ v ∧ q.holds v ∧ x.holds v) :
    ∃ c, c ∈ D ∧ ∃ v, Γ v ∧ c.holds v ∧ q.holds v := by
  obtain ⟨v, hv, hq, hx⟩ := hpos
  obtain ⟨c, hc, h⟩ := (he v hv).mpr (gruesomeDNF_holds.mpr (.inl ⟨hq, hx⟩))
  exact ⟨c, hc, v, hv, h, hq⟩

/-- The assumption that 'X and Y are incompatible' cannot be omitted. If Y is taken to be X itself (the extreme case of compatibility),
the formula under analysis is pruned to X and the boundary Q does not survive. This is the '(F ∧ corgi) ∨ (¬F ∧ corgi)' example of §3.3.1,
showing that a report that merely writes green by cases acquires no declared lifespan. -/
theorem case_split_green_is_green :
    analyze 𝒜 Sig ante [[pos T, pos fst], [neg T, pos fst]] = [([[pos E]], [[[pos fst]]])] := by
  decide

/-! ## 4.5 What This Conclusion Depends On -/

/-- **Role of one-way dependence** (§3.3.3). If ∀X(X → X⁺) is replaced by the biconditional X ↔ X⁺, then under Σ⁺ = {Tx⁺}
'adopting Tx ∧ Gx' and 'adopting Gx' become indistinguishable. Then Tx is pruned as hollow,
grue collapses into plain green, and the declared lifespan disappears. The lifespan remains because the condition is one-way. -/
theorem two_way_would_erase_lifespan (m : Model₃ 𝒜.toCtx (Sig.map RowB.toRow))
    (two_way : ∀ c, m.Adopt c ↔ m.sit.Est fun v => c.holds v) :
    m.Adopt (toCase pair₁) ↔ m.Adopt (toCase [pos E, pos fst]) := by
  have hT : ∀ v, m.sit.isOpen v → v T = true := m.rows _ (List.mem_singleton.mpr rfl)
  rw [two_way, two_way]
  constructor
  · intro h v hv l hl
    refine h v hv l ?_
    rcases List.mem_cons.mp hl with rfl | hl
    · exact .head _
    · cases List.mem_singleton.mp hl; exact .tail _ (.tail _ (.head _))
  · intro h v hv l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h v hv _ (.head _)
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact hT v hv
      · cases List.mem_singleton.mp hl; exact h v hv _ (.tail _ (.head _))

/-- Under one-way dependence, the two adoptions remain distinct. -/
theorem one_way_keeps_lifespan :
    ∃ m : Model₃ 𝒜.toCtx (Sig.map RowB.toRow),
      m.Adopt (toCase [pos E, pos fst]) ∧ ¬ m.Adopt (toCase pair₁) := by
  have h : ¬ Clash 𝒜.toCtx (Sig.map RowB.toRow) (toCase [pos E, pos fst]) :=
    fun h => absurd (clashB_iff.mpr h) (by decide)
  obtain ⟨m, hm⟩ := exists_only_of_not_clash h
  exact ⟨m, (hm _).mpr rfl, fun h' => absurd (sameCase_iff.mpr ((hm _).mp h')) (by decide)⟩

/-- **Role of order** (§§3.3, 7.4). If Tx is placed in the ordinary context from the outset (rather than as an established matter in Σ⁺),
the consequent of grue is pruned to plain green `Gx`, and no declared lifespan remains. -/
theorem sigma_too_early_erases_lifespan :
    IsCore (CtxB.toCtx fun v => 𝒜 v && v T) (toFormula cons) (toFormula [[pos fst]]) :=
  isCore_of_coreB (by decide)

/-- **Role of the ethics of formalisation** (§§3.1.3, 6.1). If grue is written as a primitive predicate `𝔊x` (with its definition placed in 𝒜),
Projection Analysis prunes nothing—just as the paper remarks that this is 'not a rule internal to the system, but an ethics of formalisation'. -/
inductive Sym'
  | E | T | G | B | gr
  deriving DecidableEq, Repr

instance : Atoms Sym' := ⟨[.E, .T, .G, .B, .gr], by intro a; cases a <;> simp⟩

/-- 𝒜={𝔊x↔((Tx∧Gx)∨(¬Tx∧Bx)), Gx→¬Bx} -/
def 𝒜' : CtxB Sym' := fun v =>
  (v .gr == ((v .T && v .G) || (!v .T && v .B))) && (!v .G || !v .B)

theorem primitive_grue_unpruned :
    analyze 𝒜' [.est (· .T)] [[pos .E]] [[pos .gr]] = [([[pos .E]], [[[pos .gr]]])] := by decide

/-- **The verdict applies to expressions, not properties** (§§5.1, 3.2.2). `𝔊x` and `(Tx ∧ Gx) ∨ (¬Tx ∧ Bx)` are equivalent under 𝒜,
yet Projection Analysis yields different results for them. -/
theorem not_a_function_of_property :
    GEquiv 𝒜'.toCtx (toDNF [[pos .gr]]) (toDNF [[pos .T, pos .G], [neg .T, pos .B]]) ∧
    analyze 𝒜' [.est (· .T)] [[pos .E]] [[pos .gr]] ≠
      analyze 𝒜' [.est (· .T)] [[pos .E]] [[pos .T, pos .G], [neg .T, pos .B]] :=
  ⟨equivB_iff.mp (by decide), by decide⟩

/-! ## 4.6 When X and Y Are Compound (§§2.2, 3.1.3, 7)

In the general theorem of 4.4, X and Y were single atomic predicates (or their negations). Here we allow X and Y to be arbitrarily compound
and examine the result of running the entire procedure F1–F5 (`Run`). -/

/-- A pruning phase adds nothing: every case remaining after pruning entails the original formula under analysis. -/
theorem eachCase_sound {Γ : Ctx A} {D D' : DNF A} {U U' : Mark A} (h : EachCase Γ D U D' U') {d : Case A} (hd : d ∈ D')
    {v : Val A} (hv : Γ v) (hh : d.holds v) : D.holds v := by
  obtain ⟨H, hH, h₁, _⟩ := h
  obtain ⟨c, hc, hn, hd⟩ := (h₁ d).mp hd
  obtain ⟨S, hS, hp, _⟩ := hH c hc hn
  exact ⟨c, hc, only_holds.mp (hS ▸ (PruningFrame.sound hp v hv).mp ⟨d, hd, hh⟩)⟩

/-- If the formula under analysis is not entailed by Γ, a pruning phase loses nothing. -/
theorem eachCase_covers {Γ : Ctx A} {D D' : DNF A} {U U' : Mark A} (h : EachCase Γ D U D' U')
    (hn : ¬ ∀ v, Γ v → D.holds v) {v : Val A} (hv : Γ v) (hh : D.holds v) : D'.holds v := by
  obtain ⟨H, hH, h₁, _⟩ := h
  obtain ⟨c, hc, hcv⟩ := hh
  have hvac : ¬ Vacuous Γ (only c) := by
    rintro (h' | h')
    · exact hn fun w hw => ⟨c, hc, only_holds.mp (h' w hw)⟩
    · exact h' v hv (only_holds.mpr hcv)
  obtain ⟨S, hS, hp, _⟩ := hH c hc hvac
  obtain ⟨d, hd, hdv⟩ := (PruningFrame.sound hp v hv).mpr (hS ▸ only_holds.mpr hcv)
  exact ⟨d, (h₁ d).mpr ⟨c, hc, hvac, hd⟩, hdv⟩

theorem whole_equiv {Γ : Ctx A} {D : Formula A} {U U' : Mark A} {D' : DNF A} (hv : ¬ Vacuous Γ D.1)
    (h : Whole Γ D U D' U') : GEquiv Γ D' D.1 := by
  obtain ⟨H, hp, _, ⟨_, rfl, _⟩ | ⟨_, R, R', hE, hq, _, rfl⟩⟩ := h
  · exact PruningFrame.sound hp
  · have eH : GEquiv Γ H.1 D.1 := PruningFrame.sound hp
    have eO : GEquiv Γ (OverlayU Γ U H) D.1 := (overlayU_equiv Γ U H).trans eH
    refine GEquiv.trans (PruningFrame.sound hq : GEquiv Γ R'.1 R.1) fun v hΓ =>
      ⟨fun ⟨d, hd, hh⟩ => (eO v hΓ).mp (eachCase_sound hE hd hΓ hh), fun hh =>
        eachCase_covers hE (fun h' => hv (.inl fun w hw => (eO w hw).mp (h' w hw))) hΓ ((eO v hΓ).mpr hh)⟩

theorem phase_sound {Γ : Ctx A} {D D' : DNF A} {U U' : Mark A} (h : Phase Γ D U D' U') {d : Case A} (hd : d ∈ D')
    {v : Val A} (hv : Γ v) (hh : d.holds v) : D.holds v := by
  obtain ⟨D₁, U₁, hE, ⟨_, hn, _⟩ | ⟨hvac, hW⟩⟩ := h
  · exact absurd hd (hn d)
  · obtain ⟨e, he, hev⟩ := (whole_equiv hvac hW v hv).mp ⟨d, hd, hh⟩
    exact eachCase_sound hE he hv hev

theorem phase_covers {Γ : Ctx A} {D D' : DNF A} {U U' : Mark A} (h : Phase Γ D U D' U')
    (hn : ¬ ∀ v, Γ v → D.holds v) {v : Val A} (hv : Γ v) (hh : D.holds v) : D'.holds v := by
  obtain ⟨D₁, U₁, hE, ⟨h₁ | h₁, _⟩ | ⟨hvac, hW⟩⟩ := h
  · exact absurd (fun w hw => let ⟨_, hd, hdw⟩ := h₁ w hw; eachCase_sound hE hd hw hdw) hn
  · exact absurd (eachCase_covers hE hn hv hh) (h₁ v hv)
  · exact (whole_equiv hvac hW v hv).mpr (eachCase_covers hE hn hv hh)

section Compound
variable {𝒜 : Ctx A} {q : A} {X Y : Val A → Prop} {φ ψ : DNF A} {V : Case A → Case A → Prop}

/-- **Every consequent cell that survives to the end is one of two kinds**. Suppose the consequent content, however written, is equivalent under 𝒜 to `(q ∧ X) ∨ (¬q ∧ Y)`.
X and Y may be arbitrarily compound, with no further assumptions.
1. It entails 'q and X'—the projection of the mentioned predicate restricted to the inside of the boundary.
2. It extends outside the boundary. In that case, the cell **is itself a gruesome predicate** (entailing X inside the boundary and Y outside it).

A cell of type 2 is nothing other than a gruesome predicate written as a single unexpanded word. Because adopting a language means expanding the rival language's predicates in one's own vocabulary
(the ethics of formalisation, §3.1.3), any such word is already expanded at the stage of writing the formula under analysis (F1). This theorem shows that this is the only route by which arbitrary predictions could survive. -/
theorem survivor_limited_or_gruesome {Sig : List (Row A)}
    (hψ : ∀ v, 𝒜 v → (ψ.holds v ↔ (v q = true ∧ X v) ∨ (v q = false ∧ Y v)))
    (h : Run 𝒜 Sig φ ψ V) {a c : Case A} (hV : V a c) :
    (∀ v, 𝒜 v → a.holds v → c.holds v → v q = true ∧ X v) ∨
    ((∃ v, 𝒜 v ∧ a.holds v ∧ c.holds v ∧ v q = false) ∧
      ∀ v, 𝒜 v → a.holds v → c.holds v → (v q = true → X v) ∧ (v q = false → Y v)) := by
  obtain ⟨As, Bs, _, _, Cs, _, _, hB, hC, hiff⟩ := h
  obtain ⟨ha, hc, _⟩ := (hiff a c).mp hV
  have ent : ∀ v, 𝒜 v → a.holds v → c.holds v → (v q = true ∧ X v) ∨ (v q = false ∧ Y v) := fun v hv hav hcv =>
    let ⟨_, hb, hbv⟩ := phase_sound (hC a ha) hc (v := v) ⟨hv, hav⟩ hcv
    (hψ v hv).mp (phase_sound hB hb hv hbv)
  by_cases hout : ∃ v, 𝒜 v ∧ a.holds v ∧ c.holds v ∧ v q = false
  · refine .inr ⟨hout, fun v hv hav hcv => ?_⟩
    rcases ent v hv hav hcv with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨fun _ => h₂, fun h => absurd (h₁.symm.trans h) (by decide)⟩
    · exact ⟨fun h => absurd (h₁.symm.trans h) (by decide), fun _ => h₂⟩
  · refine .inl fun v hv hav hcv => ?_
    rcases ent v hv hav hcv with h' | ⟨h', _⟩
    · exact h'
    · exact absurd ⟨v, hv, hav, hcv, h'⟩ hout

variable [DecidableEq A]

/-- The valuation obtained from v by flipping only the truth value of q. -/
def flipAt (q : A) (v : Val A) : Val A := fun a => if a = q then !v a else v a

/-- If a case c says nothing about q, whether c holds is unaffected by flipping the truth value of q. -/
theorem holds_flipAt {c : Case A} (hp : Lit.pos q ∉ c) (hn : Lit.neg q ∉ c) {v : Val A}
    (h : c.holds v) : c.holds (flipAt q v) := by
  intro l hl
  cases l with
  | pos a =>
    have ne : a ≠ q := fun e => hp (e ▸ hl)
    show flipAt q v a = true
    rw [flipAt, ite_eq_right ne]; exact h _ hl
  | neg a =>
    have ne : a ≠ q := fun e => hn (e ▸ hl)
    show flipAt q v a = false
    rw [flipAt, ite_eq_right ne]; exact h _ hl

theorem flipAt_self {v : Val A} : flipAt q v q = !v q := ite_eq_left rfl

/-- **The consequent content ψ expresses a gruesome predicate** (§2.2): inside the boundary it is X, and outside the boundary it is Y.
X is the mentioned predicate and Y is any predicate incompatible with X; both may be arbitrarily compound. -/
structure GruesomeForm (𝒜 : Ctx A) (q : A) (X Y : Val A → Prop) (ψ : DNF A) : Prop where
  /-- However written, it is equivalent under 𝒜 to `(q ∧ X) ∨ (¬q ∧ Y)`. -/
  form : ∀ v, 𝒜 v → (ψ.holds v ↔ (v q = true ∧ X v) ∨ (v q = false ∧ Y v))
  /-- X and Y are incompatible: an object that is identical in all other respects to something that is X inside the boundary, except that it lies outside the boundary, is not Y.
  A pair that fails to be co-satisfied merely because one lies inside the boundary and the other outside does not count as incompatible. -/
  exclusive : ∀ v, 𝒜 v → v q = true → ¬ (X v ∧ Y (flipAt q v))
  /-- 𝒜 says nothing about the boundary q. This corresponds to writing in expanded form in the chosen language (the ethics of formalisation). If an unexpanded gruesome word is present,
  𝒜 must say something about q in order to fix its meaning (see `compound_Y_survives` below). -/
  expanded : ∀ v, 𝒜 v → 𝒜 (flipAt q v)

/-- **General pruning theorem for gruesome predicates** (including compound X and Y; §§2.2, 4, 7).
Under Σ⁺ = {q⁺}, in whatever order F1–F5 are executed, and for any antecedent content:
1. The consequent of every surviving branch entails 'q and X'. No arbitrary prediction induced by `Y` survives.
2. Provided the branch is not one whose antecedent alone settles the consequent content, the consequents of the surviving branches together amount to precisely 'q and X'.

That is, the pruned tree is the projection of the mentioned predicate restricted to the inside of the boundary. Reading this as a projection and connecting it to the reduction of the question is carried out in
Part 7(c) `gruesome_returns`. -/
theorem gruesome_in_general (g : GruesomeForm 𝒜 q X Y ψ) (h : Run 𝒜 [.est fun v => v q = true] φ ψ V)
    {a : Case A} (ha : ∃ c, V a c) :
    (∀ c, V a c → ∀ v, 𝒜 v → a.holds v → c.holds v → v q = true ∧ X v) ∧
    ((∃ w, 𝒜 w ∧ a.holds w ∧ ¬ ψ.holds w) →
      ∀ v, 𝒜 v → a.holds v → ((∃ c, V a c ∧ c.holds v) ↔ v q = true ∧ X v)) := by
  obtain ⟨hψ, exclusive, expanded⟩ := g
  obtain ⟨As, Bs, _, _, Cs, _, hA, hB, hC, hiff⟩ := h
  have haA : a ∈ As := let ⟨c, hc⟩ := ha; ((hiff a c).mp hc).1
  have ent : ∀ {c}, c ∈ Cs a → ∀ w, 𝒜 w → a.holds w → c.holds w → ψ.holds w := fun hc w hw haw hcw =>
    let ⟨_, hb, hbw⟩ := phase_sound (hC a haA) hc ⟨hw, haw⟩ hcw
    phase_sound hB hb hw hbw
  -- The consequent content cannot be true under both valuations that differ only on q
  have clash : ∀ w, 𝒜 w → w q = true → ¬ (ψ.holds w ∧ ψ.holds (flipAt q w)) := by
    rintro w hw hq ⟨h₁, h₂⟩
    have x : X w := ((hψ w hw).mp h₁).elim (·.2) fun h => absurd (hq.symm.trans h.1) (by decide)
    have y : Y (flipAt q w) := ((hψ _ (expanded w hw)).mp h₂).elim
      (fun h => absurd (h.1.symm.trans (flipAt_self.trans (by rw [hq]))) (by decide)) (·.2)
    exact exclusive w hw hq ⟨x, y⟩
  have inside : ∀ c, V a c → ∀ v, 𝒜 v → a.holds v → c.holds v → v q = true ∧ X v := by
    intro c hV v hv hav hcv
    obtain ⟨_, hc, hcl⟩ := (hiff a c).mp hV
    -- Since the branch is consistent with Σ⁺ = {q⁺}, it also holds under some valuation w where q is true
    obtain ⟨w, hw, hpair, hrow⟩ : ∃ w, Remaining 𝒜 [.est fun v => v q = true] (fun l => l ∈ a ∨ l ∈ c) w :=
      Classical.byContradiction fun hn => hcl ((clash_iff ..).mpr (.inl hn))
    have hq : w q = true := hrow _ (.head _)
    have haw : a.holds w := fun l hl => hpair l (.inl hl)
    have hcw : c.holds w := fun l hl => hpair l (.inr hl)
    have an : Lit.neg q ∉ a := fun hl => absurd (hq.symm.trans (haw _ hl)) (by decide)
    have cn : Lit.neg q ∉ c := fun hl => absurd (hq.symm.trans (hcw _ hl)) (by decide)
    -- If the branch did not mention q, flipping q in w would still satisfy the branch, making X and Y compatible
    have hvq : v q = true := Classical.byContradiction fun hne =>
      clash w hw hq ⟨ent hc w hw haw hcw, ent hc _ (expanded w hw)
        (holds_flipAt (fun hl => hne (hav _ hl)) an haw) (holds_flipAt (fun hl => hne (hcv _ hl)) cn hcw)⟩
    exact ⟨hvq, ((hψ v hv).mp (ent hc v hv hav hcv)).elim (·.2) fun h => absurd (hvq.symm.trans h.1) (by decide)⟩
  refine ⟨inside, fun ⟨u, hu, hau, hnu⟩ v hv hav => ⟨fun ⟨c, hV, hcv⟩ => inside c hV v hv hav hcv, fun ⟨hq, hx⟩ => ?_⟩⟩
  have eB : ∀ w, 𝒜 w → (Bs.holds w ↔ ψ.holds w) := fun w hw =>
    ⟨fun ⟨_, hb, hbw⟩ => phase_sound hB hb hw hbw,
      phase_covers hB (fun hall => hnu (hall u hu)) hw⟩
  obtain ⟨c, hc, hcv⟩ := phase_covers (hC a haA) (fun hall => hnu ((eB u hu).mp (hall u ⟨hu, hau⟩)))
    ⟨hv, hav⟩ ((eB v hv).mpr ((hψ v hv).mpr (.inl ⟨hq, hx⟩)))
  refine ⟨c, (hiff a c).mpr ⟨haA, hc, fun hcl => ?_⟩, hcv⟩
  rcases (clash_iff ..).mp hcl with hn | ⟨_, hX, _⟩
  · refine hn ⟨v, hv, fun l hl => hl.elim (hav l) (hcv l), fun Z hZ => ?_⟩
    cases List.mem_singleton.mp hZ; exact hq
  · cases List.mem_singleton.mp hX
end Compound

/-! ### When an Unexpanded Word Hides Inside Y

We illustrate by example what the condition `expanded` above rules out. Let `P` be a predicate that itself analytically entails grue.
If we record 'P entails grue' in 𝒜 yet use `P` unexpanded inside Y, an arbitrary prediction survives.
The incompatibility of Y with X is respected; what fails is that 𝒜 no longer says nothing about the boundary.
This is the same kind of formulation as writing grue as a primitive predicate in §6.1 (4.5 `primitive_grue_unpruned`),
and is ruled out by adopting a language (the ethics of formalisation), not by the calculation of Projection Analysis itself. -/

inductive Hidden | E | T | G | B | P
  deriving DecidableEq, Repr
instance : Atoms Hidden := ⟨[.E, .T, .G, .B, .P], by intro a; cases a <;> simp⟩

/-- 𝒜 = {Gx → ¬Bx, Px → ((Tx ∧ Gx) ∨ (¬Tx ∧ Bx))}: P analytically entails grue. -/
def 𝒜P : CtxB Hidden := fun v => (!v .G || !v .B) && (!v .P || ((v .T && v .G) || (!v .T && v .B)))

/-- `(Tx ∧ Gx) ∨ (¬Tx ∧ (Bx ∧ Px))` is pruned to `(Tx ∧ Gx) ∨ Px`. The surviving `Px` continues to predict blueness
for objects not examined before t (falling under clause 2 of `survivor_limited_or_gruesome`). -/
theorem compound_Y_survives :
    analyze 𝒜P [.est (· .T)] [[pos .E]] [[pos .T, pos .G], [neg .T, pos .B, pos .P]] =
      [([[pos .E]], [[[pos .T, pos .G]], [[pos .P]]])] ∧
    ∀ v, 𝒜P v = true → v .T = false → v .P = true → v .B = true := by
  refine ⟨by decide, fun v h ht hp => ?_⟩
  simp only [𝒜P, Bool.and_eq_true] at h
  have := h.2
  rw [hp, ht] at this
  simpa using this

/-- If the entailment for P is omitted from 𝒜 (i.e. if P is merely an independent predicate), it is pruned as usual. -/
theorem compound_Y_pruned :
    analyze (fun v => !v .G || !v .B) [.est (· .T)] [[pos Hidden.E]] [[pos .T, pos .G], [neg .T, pos .B, pos .P]] =
      [([[pos .E]], [[[pos .T, pos .G]]])] := by decide

/-- If P is written out in expanded form according to what it entails, it is likewise pruned. -/
theorem compound_Y_expanded :
    analyze (fun v => !v .G || !v .B) [.est (· .T)] [[pos Hidden.E]]
      [[pos .T, pos .G], [neg .T, pos .B, pos .T, pos .G], [neg .T, pos .B, neg .T, pos .B]] =
      [([[pos .E]], [[[pos .T, pos .G]]])] := by decide

/-! ## 4.7 Weakening in Bad Faith in General (§§3.3.3, 7.2)

Weakening in bad faith consists in adding as a disjunct a property whose non-establishment belongs to the setup (§3.3.3). The paper states that Projection Analysis 'prunes bad-faith weakening in general' (§7.2).
Here we derive that result **from this trigger condition**. Only two facts are used:

* **Trigger condition**: the added property is not established—it is unobserved, its non-possession is observed, or it is analytically impossible (`Unconfirmed`).
* The original content prior to weakening is **observed** (`Observed`).

From these two facts it follows that the result is identical to that without weakening (`weakening_in_general`). There is no need to assume separately that the added property does not blend with the original content:
if any disjunct absorbed the original content, then since the original content is observed, that disjunct would also be observed, contradicting the trigger condition (`absorbing_is_confirmed`). -/

section Weakening
variable {𝒜 : Ctx A} {Sig : List (Row A)} {M N X Z : Val A → Prop} {a c : Case A} {φ₀ ψ₀ φ ψ As : DNF A} {Cs : Case A → DNF A}
  {V₀ V : Case A → Case A → Prop}

/-- **The non-establishment of N belongs to the setup**: in every positive-instance situation conforming to the setup, N is not established. -/
def Unconfirmed (𝒜 : Ctx A) (Sig : List (Row A)) (N : Val A → Prop) : Prop :=
  ∀ s : Situation 𝒜, s.Satisfies Sig → ¬ s.Est N

/-- **Unobserved**: if ¬(Z⁺) is in Σ⁺ and everything that is N is Z, then the non-establishment of N belongs to the setup. -/
theorem Unconfirmed.of_notEst (hZ : Row.notEst Z ∈ Sig) (h : ∀ v, 𝒜 v → N v → Z v) : Unconfirmed 𝒜 Sig N :=
  fun s hs hN => hs _ hZ fun v hv => h v (s.analytic v hv) (hN v hv)

/-- **Non-possession observed**: if Z⁺ is in Σ⁺ and nothing that is N is Z, then the non-establishment of N belongs to the setup.
This is the case of 'not examined before t and blue' for grue in §4 (Σ⁺ = {Tx⁺}). -/
theorem Unconfirmed.of_est (hZ : Row.est Z ∈ Sig) (h : ∀ v, 𝒜 v → N v → ¬ Z v) : Unconfirmed 𝒜 Sig N :=
  fun s hs hN => let ⟨v, hv⟩ := s.nonempty; h v (s.analytic v hv) (hN v hv) (hs _ hZ v hv)

/-- **Analytically impossible**: if N is impossible under 𝒜, its non-establishment follows without needing Σ⁺ (the parenthetical remark in §3.3.3). -/
theorem Unconfirmed.of_impossible (h : ∀ v, 𝒜 v → ¬ N v) : Unconfirmed 𝒜 Sig N :=
  fun s _ hN => let ⟨v, hv⟩ := s.nonempty; h v (s.analytic v hv) (hN v hv)

/-- Anything that entails a property that is not established is itself not established: if 'is a spaceship part' is not established, then 'is an apple and a spaceship part' is not established either. -/
theorem Unconfirmed.mono (h : Unconfirmed 𝒜 Sig N) (hMN : ∀ v, 𝒜 v → M v → N v) : Unconfirmed 𝒜 Sig M :=
  fun s hs hM => h s hs fun v hv => hMN v (s.analytic v hv) (hM v hv)

/-- Whether the non-establishment of N belongs to the setup can be decided by inspecting the rows of Σ⁺: either N is impossible under 𝒜 together with the 'established' rows,
or one of the 'not established' rows follows from it. -/
theorem unconfirmed_iff : Unconfirmed 𝒜 Sig N ↔
    (¬ ∃ v, 𝒜 v ∧ N v ∧ ∀ Z, Row.est Z ∈ Sig → Z v) ∨
      ∃ Z, Row.notEst Z ∈ Sig ∧ ∀ v, 𝒜 v → N v → (∀ Z, Row.est Z ∈ Sig → Z v) → Z v := by
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    rw [not_or, Classical.not_not] at hn
    obtain ⟨hne, hN⟩ := hn
    refine h ⟨fun v => 𝒜 v ∧ N v ∧ ∀ Z, Row.est Z ∈ Sig → Z v, hne, fun _ hv => hv.1⟩ (fun r hr => ?_) fun _ hv => hv.2.1
    cases r with
    | est Z => exact fun v hv => hv.2.2 Z hr
    | notEst Z => exact fun hZ => hN ⟨Z, hr, fun v h₁ h₂ h₃ => hZ v ⟨h₁, h₂, h₃⟩⟩
  · rintro (h | ⟨Z, hZ, h⟩) s hs hN
    · obtain ⟨v, hv⟩ := s.nonempty
      exact h ⟨v, s.analytic v hv, hN v hv, fun Z hZ => hs _ hZ v hv⟩
    · exact hs _ hZ fun v hv => h v (s.analytic v hv) (hN v hv) fun Z hZ => hs _ hZ v hv

/-- **This exhausts the work of the third pruning phase**: a cell pair is inconsistent with Γ iff the non-establishment of its content belongs to the setup. -/
theorem clash_iff_unconfirmed : Clash 𝒜 Sig c ↔ Unconfirmed 𝒜 Sig fun v => c.holds v :=
  ⟨fun h s hs hc => h ⟨s, hs, fun d => d = c, fun _ e => e ▸ hc⟩ rfl, fun h m ha => h m.sit m.rows (m.bridge c ha)⟩

theorem pair_holds {v : Val A} : Case.holds v (fun l => l ∈ a ∨ l ∈ c) ↔ a.holds v ∧ c.holds v :=
  ⟨fun h => ⟨fun l hl => h l (.inl hl), fun l hl => h l (.inr hl)⟩, fun h l hl => hl.elim (h.1 l) (h.2 l)⟩

/-- **The tree upon entering the third pruning phase**: after completing the first and second pruning phases (F2 and F3), `As` are the standing antecedent cells and `Cs a` are the consequent cells standing on the branch of antecedent cell `a`.
Up to this point, Σ⁺ has not been used. -/
def Standing (𝒜 : Ctx A) (φ ψ : DNF A) (As : DNF A) (Cs : Case A → DNF A) : Prop :=
  ∃ (Bs : DNF A) (UA UB : Mark A) (UC : Case A → Mark A), Phase 𝒜 φ noUnits As UA ∧ Phase 𝒜 ψ noUnits Bs UB ∧
    ∀ a, a ∈ As → Phase (fun v => 𝒜 v ∧ a.holds v) Bs UB (Cs a) (UC a)

/-- The result of pruning is this tree with all cell pairs whose non-establishment belongs to the setup removed. -/
theorem run_iff_standing : Run 𝒜 Sig φ ψ V ↔ ∃ As Cs, Standing 𝒜 φ ψ As Cs ∧
    ∀ a c, V a c ↔ a ∈ As ∧ c ∈ Cs a ∧ ¬ Unconfirmed 𝒜 Sig fun v => a.holds v ∧ c.holds v := by
  have e : ∀ a c : Case A, Clash 𝒜 Sig (fun l => l ∈ a ∨ l ∈ c) ↔ Unconfirmed 𝒜 Sig fun v => a.holds v ∧ c.holds v := fun a c =>
    clash_iff_unconfirmed.trans (iff_of_eq (congrArg (Unconfirmed 𝒜 Sig) (funext fun v => propext pair_holds)))
  simp only [Run, Standing, e]
  exact ⟨fun ⟨As, Bs, UA, UB, Cs, UC, hA, hB, hC, h⟩ => ⟨As, Cs, ⟨Bs, UA, UB, UC, hA, hB, hC⟩, h⟩,
    fun ⟨As, Cs, ⟨Bs, UA, UB, UC, hA, hB, hC⟩, h⟩ => ⟨As, Bs, UA, UB, Cs, UC, hA, hB, hC, h⟩⟩

/-- **Added disjuncts**: those standing in the post-addition tree that did not stand in the original tree. -/
def Added (E₀ E : DNF A) : DNF A := fun d => d ∈ E ∧ d ∉ E₀

/-- **Weakening in bad faith** (§3.3.3): adding as a disjunct to the content of an original projection `∀x(φ₀ → ψ₀)` a property whose non-establishment belongs to the setup, yielding `∀x(φ → ψ)`.
The addition may be made to the antecedent content, to the consequent content, or to both.

The added property is the union of the disjuncts standing upon entering the third pruning phase that did not stand in the original tree. It is counted in its standing form rather than as literally written in the formula under analysis,
because what is checked against Σ⁺ is the content after 'the positive-instance content has been specified on the basis of its internal relations' (§3.3.3). For instance, 'red ∨ (¬red ∧ spaceship part)'
is pruned in the first pruning phase to 'red ∨ spaceship part', so what was added is 'spaceship part' (Part 6, 6.3 `trigger_on_standing`). -/
structure Malicious (𝒜 : Ctx A) (Sig : List (Row A)) (φ₀ ψ₀ φ ψ : DNF A) : Prop where
  /-- It is a weakening: the original content entails the post-addition content. -/
  weaker : ∀ v, 𝒜 v → (φ₀.holds v → φ.holds v) ∧ (ψ₀.holds v → ψ.holds v)
  /-- **Trigger condition**: the non-establishment of the added property belongs to the setup—both for what was added to the antecedent and for what was added to the consequent of an original branch `a`. -/
  trigger : ∀ As₀ Cs₀ As Cs, Standing 𝒜 φ₀ ψ₀ As₀ Cs₀ → Standing 𝒜 φ ψ As Cs →
    Unconfirmed 𝒜 Sig (fun v => (Added As₀ As).holds v) ∧
      ∀ a, a ∈ As₀ → a ∈ As → Unconfirmed 𝒜 Sig fun v => a.holds v ∧ (Added (Cs₀ a) (Cs a)).holds v

/-- **The tree consists of a single branch**: upon entering the third pruning phase, the only standing cells are antecedent cell `a` and its consequent cell `c`. -/
def OneBranch (𝒜 : Ctx A) (φ ψ : DNF A) (a c : Case A) : Prop :=
  ∀ As Cs, Standing 𝒜 φ ψ As Cs → (∀ x, x ∈ As → x = a) ∧ ∀ y, y ∈ Cs a → y = c

/-- **Non-triviality (says something)**: neither the antecedent content nor the consequent content on branch `a` holds trivially. Content such as 'red or not red' says nothing. -/
def Says (𝒜 : Ctx A) (φ ψ : DNF A) (a : Case A) : Prop :=
  (∃ v, 𝒜 v ∧ ¬ φ.holds v) ∧ ∃ v, 𝒜 v ∧ a.holds v ∧ ¬ ψ.holds v

/-- **The original content is observed**: there is a positive-instance situation conforming to the setup in which the positive-instance content (antecedent content and consequent content) is established.
In a projection setting, a positive instance from C2 supplies this (Part 7(c) `FromPositives.observed`). -/
def Observed (𝒜 : Ctx A) (Sig : List (Row A)) (φ ψ : DNF A) : Prop :=
  ∃ s : Situation 𝒜, s.Satisfies Sig ∧ s.Est fun v => φ.holds v ∧ ψ.holds v

/-- The non-establishment of observed content cannot belong to the setup, and conversely. -/
theorem observed_iff : Observed 𝒜 Sig φ ψ ↔ ¬ Unconfirmed 𝒜 Sig fun v => φ.holds v ∧ ψ.holds v := by
  simp only [Observed, Unconfirmed, Classical.not_forall, Classical.not_not, exists_prop]

/-- **A disjunct that absorbs the original content becomes observed**: if there is a positive-instance situation `s` in which the original content X is observed and everything that is X is N,
then the non-establishment of N cannot belong to the setup. Hence no property satisfying the trigger condition can survive by absorbing the original content. -/
theorem absorbing_is_confirmed {s : Situation 𝒜} (hs : s.Satisfies Sig) (hX : s.Est X) (h : ∀ v, 𝒜 v → X v → N v) :
    ¬ Unconfirmed 𝒜 Sig N := fun hN => hN s hs fun v hv => h v (s.analytic v hv) (hX v hv)

/-- **Nothing added survives**: if for each added disjunct its non-establishment belongs to the setup, then every surviving cell pair also survives in the result of the original projection.
This holds regardless of how many properties were added, and even if their union would be established. -/
theorem added_pruned (h₀ : Run 𝒜 Sig φ₀ ψ₀ V₀) (h : Run 𝒜 Sig φ ψ V)
    (each : ∀ As₀ Cs₀ As Cs, Standing 𝒜 φ₀ ψ₀ As₀ Cs₀ → Standing 𝒜 φ ψ As Cs →
      (∀ x, x ∈ Added As₀ As → Unconfirmed 𝒜 Sig fun v => x.holds v) ∧
        ∀ a, a ∈ As₀ → a ∈ As → ∀ y, y ∈ Added (Cs₀ a) (Cs a) → Unconfirmed 𝒜 Sig fun v => a.holds v ∧ y.holds v)
    (hV : V a c) : V₀ a c := by
  obtain ⟨As₀, Cs₀, st₀, e₀⟩ := run_iff_standing.mp h₀
  obtain ⟨As, Cs, st, e⟩ := run_iff_standing.mp h
  obtain ⟨ha, hc, hn⟩ := (e a c).mp hV
  obtain ⟨t₁, t₂⟩ := each _ _ _ _ st₀ st
  have ha₀ : a ∈ As₀ := Classical.byContradiction fun h' => hn ((t₁ a ⟨ha, h'⟩).mono fun _ _ hv => hv.1)
  exact (e₀ a c).mpr ⟨ha₀, Classical.byContradiction fun h' => hn (t₂ a ha₀ ha c ⟨hc, h'⟩), hn⟩

/-- **Observed content is not lost**: suppose the content of cell pair `(a, c)` entails the content of the formula under analysis (`form`). If there is a positive-instance situation `s` in which that content is observed
and all other standing disjuncts, even taken together, are not observed, then `(a, c)` survives. -/
theorem observed_kept (st : Standing 𝒜 φ ψ As Cs) {s : Situation 𝒜} (hs : s.Satisfies Sig)
    (observed : s.Est fun v => a.holds v ∧ c.holds v) (form : ∀ v, 𝒜 v → a.holds v → c.holds v → φ.holds v ∧ ψ.holds v)
    (says : Says 𝒜 φ ψ a)
    (others : ¬ s.Est (fun v => (As.dropCase a).holds v) ∧ (a ∈ As → ¬ s.Est fun v => ((Cs a).dropCase c).holds v)) :
    a ∈ As ∧ c ∈ Cs a ∧ ¬ Unconfirmed 𝒜 Sig fun v => a.holds v ∧ c.holds v := by
  obtain ⟨Bs, _, _, _, hA, hB, hC⟩ := st
  obtain ⟨⟨u, hu, hnu⟩, w, hw, haw, hnw⟩ := says
  -- If a were not standing, the original content would be absorbed by the other standing antecedent cells
  have ha : a ∈ As := Classical.byContradiction fun h' => others.1 fun v hv => by
    have h𝒜 := s.analytic v hv
    obtain ⟨x, hx, hxv⟩ := phase_covers hA (fun hall => hnu (hall u hu)) h𝒜 (form v h𝒜 (observed v hv).1 (observed v hv).2).1
    exact ⟨x, ⟨hx, fun e => h' (e ▸ hx)⟩, hxv⟩
  -- The same holds for consequent cell c
  refine ⟨ha, Classical.byContradiction fun h' => others.2 ha fun v hv => ?_, fun hn => hn s hs observed⟩
  have h𝒜 := s.analytic v hv
  obtain ⟨hav, hcv⟩ := observed v hv
  obtain ⟨y, hy, hyv⟩ := phase_covers (hC a ha)
    (fun hall => hnw (let ⟨_, hz, hzw⟩ := hall w ⟨hw, haw⟩; phase_sound hB hz hw hzw)) ⟨h𝒜, hav⟩
    (phase_covers hB (fun hall => hnw (hall w hw)) h𝒜 (form v h𝒜 hav hcv).2)
  exact ⟨y, ⟨hy, fun e => h' (e ▸ hy)⟩, hyv⟩

/-- If the tree consists of a single branch `(a, c)`, every case falling under the original content falls under that branch. -/
theorem OneBranch.covers (one : OneBranch 𝒜 φ ψ a c) (says : Says 𝒜 φ ψ a) (st : Standing 𝒜 φ ψ As Cs) {v : Val A} (hv : 𝒜 v)
    (hφ : φ.holds v) (hψ : ψ.holds v) : (a ∈ As ∧ c ∈ Cs a) ∧ a.holds v ∧ c.holds v := by
  obtain ⟨one₁, one₂⟩ := one _ _ st
  obtain ⟨Bs, _, _, _, hA, hB, hC⟩ := st
  obtain ⟨⟨u, hu, hnu⟩, w, hw, haw, hnw⟩ := says
  obtain ⟨x, hx, hxv⟩ := phase_covers hA (fun hall => hnu (hall u hu)) hv hφ
  obtain rfl := one₁ x hx
  obtain ⟨y, hy, hyv⟩ := phase_covers (hC x hx)
    (fun hall => hnw (let ⟨_, hz, hzw⟩ := hall w ⟨hw, haw⟩; phase_sound hB hz hw hzw)) ⟨hv, hxv⟩
    (phase_covers hB (fun hall => hnw (hall w hw)) hv hψ)
  obtain rfl := one₂ y hy
  exact ⟨⟨hx, hy⟩, hxv, hyv⟩

/-- **Bad-faith weakening in general** (§3.3.3; §7.2: 'As already argued, PA prunes bad-faith weakening in general'). From the trigger condition (`Malicious`), two consequences follow,
for arbitrarily compound properties and any pruning order:
1. **Nothing added survives**: every surviving cell pair also survives in the result of the original projection.
2. **It is as though the weakening had never occurred**: since the original content is observed (`Observed`), the result of the weakened projection is identical to that of the original projection, and the original content remains intact.

We do not assume that the added property fails to blend with the original content; that follows from the trigger condition together with the fact that the original content is observed.

In 2, we assume the original tree consists of a single branch (`OneBranch`) and the weakened content still says something (`Says`). If one adds 'not red' to 'red' to form 'red or not red',
it no longer says anything and nothing is projected. The case where the original tree has multiple branches is examined in Part 6, 6.3 (`covered_by_two`). -/
theorem weakening_in_general (m : Malicious 𝒜 Sig φ₀ ψ₀ φ ψ) (h₀ : Run 𝒜 Sig φ₀ ψ₀ V₀) (h : Run 𝒜 Sig φ ψ V) :
    (∀ a c, V a c → V₀ a c) ∧
    (Observed 𝒜 Sig φ₀ ψ₀ → ∀ a c, OneBranch 𝒜 φ₀ ψ₀ a c → Says 𝒜 φ ψ a → V = V₀ ∧ V a c) := by
  have sub : ∀ a c, V a c → V₀ a c := fun a c => added_pruned h₀ h fun As₀ Cs₀ As Cs st₀ st =>
    have ⟨t₁, t₂⟩ := m.trigger As₀ Cs₀ As Cs st₀ st
    ⟨fun x hx => t₁.mono fun _ _ hv => ⟨x, hx, hv⟩, fun a ha₀ ha y hy => (t₂ a ha₀ ha).mono fun _ _ hv => ⟨hv.1, y, hy, hv.2⟩⟩
  refine ⟨sub, fun ⟨s, hs, obs⟩ a c one says => ?_⟩
  obtain ⟨As₀, Cs₀, st₀, e₀⟩ := run_iff_standing.mp h₀
  obtain ⟨As, Cs, st, e⟩ := run_iff_standing.mp h
  obtain ⟨t₁, t₂⟩ := m.trigger _ _ _ _ st₀ st
  obtain ⟨one₁, one₂⟩ := one _ _ st₀
  -- Since the original content is observed, branch (a, c) of the original tree is also observed
  have says₀ : Says 𝒜 φ₀ ψ₀ a :=
    ⟨says.1.imp fun v hv => ⟨hv.1, fun h' => hv.2 ((m.weaker v hv.1).1 h')⟩,
      says.2.imp fun v hv => ⟨hv.1, hv.2.1, fun h' => hv.2.2 ((m.weaker v hv.1).2 h')⟩⟩
  have cov := fun v (hv : s.isOpen v) => one.covers says₀ st₀ (s.analytic v hv) (obs v hv).1 (obs v hv).2
  have ha₀ : a ∈ As₀ := let ⟨v, hv⟩ := s.nonempty; (cov v hv).1.1
  have hc₀ : c ∈ Cs₀ a := let ⟨v, hv⟩ := s.nonempty; (cov v hv).1.2
  have obs' : s.Est fun v => a.holds v ∧ c.holds v := fun v hv => (cov v hv).2
  have form : ∀ v, 𝒜 v → a.holds v → c.holds v → φ.holds v ∧ ψ.holds v := fun v hv hav hcv => by
    obtain ⟨_, _, _, _, hA₀, hB₀, hC₀⟩ := st₀
    obtain ⟨_, hy, hyv⟩ := phase_sound (hC₀ a ha₀) hc₀ ⟨hv, hav⟩ hcv
    exact ⟨(m.weaker v hv).1 (phase_sound hA₀ ha₀ hv hav), (m.weaker v hv).2 (phase_sound hB₀ hy hv hyv)⟩
  -- Since the original tree has only one branch, everything else standing was added, and even taken together it is not established
  have kept : V a c := (e a c).mpr (observed_kept st hs obs' form says ⟨fun hE => t₁ s hs fun v hv => by
      obtain ⟨x, ⟨hx, ne⟩, hxv⟩ := hE v hv
      exact ⟨x, ⟨hx, fun hx₀ => ne (one₁ x hx₀)⟩, hxv⟩, fun ha hE => t₂ a ha₀ ha s hs fun v hv => by
      obtain ⟨y, ⟨hy, ne⟩, hyv⟩ := hE v hv
      exact ⟨(obs' v hv).1, y, ⟨hy, fun hy₀ => ne (one₂ y hy₀)⟩, hyv⟩⟩)
  refine ⟨funext fun b => funext fun d => propext ⟨sub b d, fun hV => ?_⟩, kept⟩
  obtain ⟨hb, hd, _⟩ := (e₀ b d).mp hV
  obtain rfl := one₁ b hb
  obtain rfl := one₂ d hd
  exact kept
end Weakening

/-! ### Checking the Trigger Condition Computationally

We decide computationally whether a concrete formula under analysis is a weakening in bad faith (`Malicious`). The paper's examples are verified by this decision procedure (Part 6, 6.3 and 6.5). -/

section Compute
variable [DecidableEq A] [Atoms A] {𝒜 : CtxB A} {Sig : List (RowB A)} {φ₀ ψ₀ φ ψ : DNFL A}

/-- Whether the non-establishment of N belongs to the setup. -/
def unconfirmedB (𝒜 : CtxB A) (Sig : List (RowB A)) (N : Val A → Bool) : Bool :=
  let left : Val A → Bool := fun v => 𝒜 v && N v && Sig.all fun | .est Z => Z v | .notEst _ => true
  !anyV left || Sig.any fun | .est _ => false | .notEst Z => allV fun v => !left v || Z v

theorem unconfirmedB_iff {N : Val A → Bool} :
    unconfirmedB 𝒜 Sig N = true ↔ Unconfirmed 𝒜.toCtx (Sig.map RowB.toRow) fun v => N v = true := by
  have rows : ∀ v, (Sig.all fun | .est Z => Z v | .notEst _ => true) = true ↔ ∀ Z, Row.est Z ∈ Sig.map RowB.toRow → Z v := fun v => by
    rw [List.all_eq_true]
    refine ⟨fun h Z hZ => ?_, fun h r hr => ?_⟩
    · obtain ⟨r, hr, e⟩ := List.mem_map.mp hZ
      cases r with
      | est Y => simp only [RowB.toRow, Row.est.injEq] at e; subst e; exact h _ hr
      | notEst Y => simp [RowB.toRow] at e
    · cases r with
      | est Y => exact h _ (List.mem_map.mpr ⟨_, hr, rfl⟩)
      | notEst Y => rfl
  rw [unconfirmed_iff]
  simp only [unconfirmedB, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true]
  refine or_congr ?_ ⟨?_, ?_⟩
  · rw [Bool.eq_false_iff, Ne, anyV_iff]
    simp only [Bool.and_eq_true, rows, and_assoc]; exact Iff.rfl
  · rintro ⟨r, hr, h⟩
    cases r with
    | est Z => cases h
    | notEst Z =>
      refine ⟨_, List.mem_map.mpr ⟨_, hr, rfl⟩, fun v h₁ h₂ h₃ => ?_⟩
      have := allV_iff.mp h v
      rw [Bool.or_eq_true, Bool.not_eq_true'] at this
      refine this.resolve_left fun h' => ?_
      rw [Bool.and_eq_true _ _ |>.mpr ⟨Bool.and_eq_true _ _ |>.mpr ⟨h₁, h₂⟩, (rows v).mpr h₃⟩] at h'
      cases h'
  · rintro ⟨Z, hZ, h⟩
    obtain ⟨r, hr, e⟩ := List.mem_map.mp hZ
    cases r with
    | est Y => simp [RowB.toRow] at e
    | notEst Y =>
      simp only [RowB.toRow, Row.notEst.injEq] at e
      subst e
      refine ⟨_, hr, allV_iff.mpr fun v => ?_⟩
      rw [Bool.or_eq_true, Bool.not_eq_true']
      refine Classical.or_iff_not_imp_left.mpr fun h' => ?_
      rw [Bool.not_eq_false] at h'
      simp only [Bool.and_eq_true, rows] at h'
      exact h v h'.1.1 h'.1.2 h'.2

/-- Whether the original content is observed can also be checked computationally. -/
theorem Observed.computed (h : unconfirmedB 𝒜 Sig (fun v => evalD v φ && evalD v ψ) = false) :
    Observed 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) := by
  rw [observed_iff]
  intro hn
  simp only [← evalD_iff, ← Bool.and_eq_true] at hn
  exact absurd ((unconfirmedB_iff.mpr hn).symm.trans h) (by decide)

/-- Antecedent cells standing upon entering the third pruning phase. -/
def standingAnte (𝒜 : CtxB A) (φ : DNFL A) : List (Cell A) := cellsOf (twoStage 𝒜 (φ.map .plain))
/-- Consequent cells standing on the branch of antecedent cell `a` upon entering the third pruning phase. -/
def standingCons (𝒜 : CtxB A) (ψ : DNFL A) (a : CaseL A) : List (Cell A) :=
  cellsOf (twoStage (fun v => 𝒜 v && evalC v a) (standingAnte 𝒜 ψ))

/-- The computed tree agrees with the tree produced by the paper's procedure. -/
theorem Standing.computed {As : DNF A} {Cs : Case A → DNF A} (h : Standing 𝒜.toCtx (toDNF φ) (toDNF ψ) As Cs) :
    As = cellsD (standingAnte 𝒜 φ) ∧ ∀ a : CaseL A, toCase a ∈ As → Cs (toCase a) = cellsD (standingCons 𝒜 ψ a) := by
  obtain ⟨Bs, UA, UB, UC, hA, hB, hC⟩ := h
  have ha := (twoStage_correct 𝒜 (φ.map .plain)).1
  have hb := (twoStage_correct 𝒜 (ψ.map .plain)).1
  rw [cellsD_plain, cellsU_plain] at ha hb
  obtain ⟨rfl, -⟩ := phase_unique (fun _ => (toDNF_finite φ).case) hA ha
  obtain ⟨rfl, rfl⟩ := phase_unique (fun _ => (toDNF_finite ψ).case) hB hb
  refine ⟨rfl, fun a h => ?_⟩
  have hc := (twoStage_correct (fun v => 𝒜 v && evalC v a) (standingAnte 𝒜 ψ)).1
  have e : (CtxB.toCtx fun v => 𝒜 v && evalC v a) = fun v => 𝒜.toCtx v ∧ (toCase a).holds v := funext fun v => by
    simp only [CtxB.toCtx, Bool.and_eq_true, evalC_iff]
  rw [e] at hc
  exact (phase_unique (fun _ => (cellsD_finite _).case) (hC _ h) hc).1

theorem exists_standing (𝒜 : CtxB A) (φ ψ : DNFL A) : ∃ As Cs, Standing 𝒜.toCtx (toDNF φ) (toDNF ψ) As Cs :=
  let ⟨As, Cs, h, _⟩ := run_iff_standing.mp (analyze_correct 𝒜 [] φ ψ); ⟨As, Cs, h⟩

/-- Whether the tree consists of a single branch can also be checked computationally. -/
theorem OneBranch.computed {l m : CaseL A} (h₁ : (standingAnte 𝒜 φ).map (·.lits) = [l]) (h₂ : (standingCons 𝒜 ψ l).map (·.lits) = [m]) :
    OneBranch 𝒜.toCtx (toDNF φ) (toDNF ψ) (toCase l) (toCase m) := by
  have cells : ∀ {E : List (Cell A)} {l : CaseL A}, E.map (·.lits) = [l] → ∀ d, d ∈ cellsD E ↔ d = toCase l := fun h d => by
    rw [← toDNF_lits, h]; exact ⟨fun ⟨_, hl, e⟩ => List.mem_singleton.mp hl ▸ e, fun e => ⟨_, .head _, e⟩⟩
  intro As Cs st
  obtain ⟨rfl, hC⟩ := st.computed
  refine ⟨fun x hx => (cells h₁ x).mp hx, fun y hy => (cells h₂ y).mp ?_⟩
  rwa [hC l ((cells h₁ _).mpr rfl)] at hy

/-- Whether case `v` falls under one of the added disjuncts. -/
def addedB (E₀ E : List (Cell A)) (v : Val A) : Bool :=
  E.any fun x => !(E₀.any fun y => sameCase x.lits y.lits) && evalC v x.lits

omit [Atoms A] in
theorem mem_cellsD_iff {E : List (Cell A)} {l : CaseL A} : toCase l ∈ cellsD E ↔ (E.any fun y => sameCase l y.lits) = true := by
  simp only [List.any_eq_true, sameCase_iff]; exact Iff.rfl

omit [Atoms A] in
theorem addedB_iff {E₀ E : List (Cell A)} {v : Val A} : addedB E₀ E v = true ↔ (Added (cellsD E₀) (cellsD E)).holds v := by
  simp only [addedB, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne]
  constructor
  · rintro ⟨x, hx, hn, hv⟩
    exact ⟨_, ⟨⟨x, hx, rfl⟩, fun h => hn (List.any_eq_true.mp (mem_cellsD_iff.mp h))⟩, evalC_iff.mp hv⟩
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hn⟩, hv⟩
    exact ⟨x, hx, fun h => hn (mem_cellsD_iff.mpr (List.any_eq_true.mpr h)), evalC_iff.mpr hv⟩

/-- **Decision procedure for weakening in bad faith**. -/
def maliciousB (𝒜 : CtxB A) (Sig : List (RowB A)) (φ₀ ψ₀ φ ψ : DNFL A) : Bool :=
  (allV fun v => !𝒜 v || (!evalD v φ₀ || evalD v φ) && (!evalD v ψ₀ || evalD v ψ)) &&
  unconfirmedB 𝒜 Sig (addedB (standingAnte 𝒜 φ₀) (standingAnte 𝒜 φ)) &&
  (standingAnte 𝒜 φ).all fun x => !((standingAnte 𝒜 φ₀).any fun y => sameCase x.lits y.lits) ||
    unconfirmedB 𝒜 Sig fun v => evalC v x.lits && addedB (standingCons 𝒜 ψ₀ x.lits) (standingCons 𝒜 ψ x.lits) v

/-- Correctness of the decision procedure. -/
theorem maliciousB_iff : maliciousB 𝒜 Sig φ₀ ψ₀ φ ψ = true ↔
    Malicious 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ₀) (toDNF ψ₀) (toDNF φ) (toDNF ψ) := by
  have weak : (allV fun v => !𝒜 v || (!evalD v φ₀ || evalD v φ) && (!evalD v ψ₀ || evalD v ψ)) = true ↔
      ∀ v, 𝒜.toCtx v → ((toDNF φ₀).holds v → (toDNF φ).holds v) ∧ ((toDNF ψ₀).holds v → (toDNF ψ).holds v) := by
    rw [allV_iff]
    refine forall_congr' fun v => ?_
    simp only [← evalD_iff, CtxB.toCtx]
    cases 𝒜 v <;> cases evalD v φ₀ <;> cases evalD v φ <;> cases evalD v ψ₀ <;> cases evalD v ψ <;> simp
  simp only [maliciousB, Bool.and_eq_true, weak, unconfirmedB_iff, addedB_iff, evalC_iff, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    refine ⟨h₁, fun As₀ Cs₀ As Cs st₀ st => ?_⟩
    obtain ⟨rfl, c₀⟩ := st₀.computed
    obtain ⟨rfl, c⟩ := st.computed
    refine ⟨h₂, ?_⟩
    rintro _ hx₀ ⟨x, hx, rfl⟩
    rw [c₀ _ hx₀, c _ ⟨x, hx, rfl⟩]
    exact (h₃ x hx).resolve_left fun h => absurd (h.symm.trans (mem_cellsD_iff.mp hx₀)) (by decide)
  · intro m
    obtain ⟨As₀, Cs₀, st₀⟩ := exists_standing 𝒜 φ₀ ψ₀
    obtain ⟨As, Cs, st⟩ := exists_standing 𝒜 φ ψ
    obtain ⟨t₁, t₂⟩ := m.trigger _ _ _ _ st₀ st
    obtain ⟨rfl, c₀⟩ := st₀.computed
    obtain ⟨rfl, c⟩ := st.computed
    refine ⟨⟨m.weaker, t₁⟩, fun x hx => ?_⟩
    rw [Classical.or_iff_not_imp_left, Bool.not_eq_false]
    intro h
    have hx₀ := mem_cellsD_iff.mpr h
    have := t₂ _ hx₀ ⟨x, hx, rfl⟩
    rw [c₀ _ hx₀, c _ ⟨x, hx, rfl⟩] at this
    exact this
end Compute

/-! ## 4.8 General Case of Content Containing Gruesome Predicates (§7)

In 4.6 we examined the case where a gruesome predicate appears in the **consequent** and is pruned by an **established** item (Σ⁺ = {q⁺}). The paper also considers:
* a gruesome **antecedent** (emerose in §7, abduction in §7.3, etc.);
* pruning by **non-establishment** ¬(X⁺) (GrueMon in §7.2).

Here we unify all of these in the following form:

> The antecedent or consequent content entails 'P or N', where P is what should survive and N is something whose non-establishment belongs to the setup.

For a gruesome predicate, P is 'inside the boundary and X', and N is 'outside the boundary and Y'. Both P and N may be arbitrarily compound.

In 4.7 we compared against the result of an original projection. Here, without setting up a reference projection to compare against, we show that everything surviving entails P regardless of how the formula under analysis is written.
For this we use the absence of disjuncts straddling P and N (`Separable`). For gruesome predicates, this is not an assumption but a theorem (`GruesomeForm.splits`). -/

section Added
variable {𝒜 Γ : Ctx A} {P N : Val A → Prop} {φ ψ D : DNF A} {V : Case A → Case A → Prop} {Sig : List (Row A)} {a c : Case A}

/-- **No disjunct straddles P and N**: every disjunct entailing 'P or N' entails either P or N. -/
def Separable (𝒜 : Ctx A) (P N : Val A → Prop) : Prop :=
  ∀ c : Case A, (∀ v, 𝒜 v → c.holds v → P v ∨ N v) →
    (∀ v, 𝒜 v → c.holds v → P v) ∨ ∀ v, 𝒜 v → c.holds v → N v

/-- Criterion for the absence of straddling disjuncts: whenever we pick one case falling solely under P and one falling solely under N,
if what they have in common can also hold in a case that is neither P nor N, then no disjunct straddles P and N—and conversely. -/
theorem separable_iff : Separable 𝒜 P N ↔ ∀ v₁ v₂, 𝒜 v₁ → 𝒜 v₂ → P v₁ → ¬ N v₁ → N v₂ → ¬ P v₂ →
    ∃ v₃, 𝒜 v₃ ∧ ¬ P v₃ ∧ ¬ N v₃ ∧ ∀ a, v₁ a = v₂ a → v₃ a = v₁ a := by
  constructor
  · intro sep v₁ v₂ h₁ h₂ p₁ n₁ n₂ p₂
    refine Classical.byContradiction fun hn => ?_
    -- Consider the disjunct listing everything shared by the two cases
    have shared : ∀ {v : Val A}, Case.holds v (fun l => l.holds v₁ ∧ l.holds v₂) → ∀ a, v₁ a = v₂ a → v a = v₁ a := by
      intro v hc a ha
      cases e : v₁ a
      · exact hc (.neg a) ⟨e, ha.symm.trans e⟩
      · exact hc (.pos a) ⟨e, ha.symm.trans e⟩
    rcases sep (fun l => l.holds v₁ ∧ l.holds v₂) (fun v hv hc => Classical.byContradiction fun h =>
        hn ⟨v, hv, fun hp => h (.inl hp), fun hn => h (.inr hn), shared hc⟩) with h | h
    · exact p₂ (h v₂ h₂ fun _ hl => hl.2)
    · exact n₁ (h v₁ h₁ fun _ hl => hl.1)
  · intro sep c ent
    refine Classical.byContradiction fun h => ?_
    simp only [not_or, Classical.not_forall] at h
    obtain ⟨⟨v₂, h₂, c₂, p₂⟩, v₁, h₁, c₁, n₁⟩ := h
    obtain ⟨v₃, h₃, p₃, n₃, same⟩ := sep v₁ v₂ h₁ h₂ ((ent v₁ h₁ c₁).resolve_right n₁) n₁ ((ent v₂ h₂ c₂).resolve_left p₂) p₂
    refine (ent v₃ h₃ fun l hl => ?_).elim p₃ n₃
    have e₁ := c₁ l hl
    have e₂ := c₂ l hl
    cases l <;> exact (same _ (e₁.trans e₂.symm)).trans e₁

/-- **Content D splits into the surviving P and an N whose non-establishment belongs to the setup**. D is either the antecedent or the consequent content. -/
structure Splits (𝒜 Γ : Ctx A) (Sig : List (Row A)) (D : DNF A) (P N : Val A → Prop) : Prop where
  /-- D, however written, entails 'P or N'. -/
  form : ∀ v, 𝒜 v → D.holds v → P v ∨ N v
  /-- No disjunct straddles P and N. -/
  separable : Separable 𝒜 P N
  /-- The non-establishment of N belongs to the setup (if D is consequent content, Γ includes the antecedent content holding). -/
  unconfirmed : Unconfirmed 𝒜 Sig fun v => Γ v ∧ N v

/-- Unmodified content is also counted under this form (with nothing added). Used for the consequent when mischief is added only to the antecedent. -/
theorem Splits.untouched : Splits 𝒜 Γ Sig D D.holds fun _ => False :=
  ⟨fun _ _ => .inl, fun _ ent => .inl fun v hv hc => (ent v hv hc).resolve_right id, .of_impossible fun _ _ h => h.2⟩

/-- **Pruning of added content (consequent)**. If the consequent content splits as above, then in whatever order F1–F5 are executed, and for any antecedent content,
the consequent of every surviving branch entails P. No prediction induced by N survives. -/
theorem consequent_pruned (s : Splits 𝒜 (fun v => 𝒜 v ∧ φ.holds v) Sig ψ P N) (h : Run 𝒜 Sig φ ψ V) (hV : V a c) :
    ∀ v, 𝒜 v → a.holds v → c.holds v → P v := by
  obtain ⟨_, _, _, _, _, _, hA, hB, hC, hiff⟩ := h
  obtain ⟨ha, hc, hcl⟩ := (hiff a c).mp hV
  have all := (s.separable (fun l => l ∈ a ∨ l ∈ c) fun v hv hh => (by
      obtain ⟨hav, hcv⟩ := pair_holds.mp hh
      obtain ⟨_, hb, hbv⟩ := phase_sound (hC a ha) hc (v := v) ⟨hv, hav⟩ hcv
      exact s.form v hv (phase_sound hB hb hv hbv))).resolve_right fun h =>
    hcl (clash_iff_unconfirmed.mpr (s.unconfirmed.mono fun v hv hh => ⟨⟨hv, phase_sound hA ha hv (pair_holds.mp hh).1⟩, h v hv hh⟩))
  exact fun v hv hav hcv => all v hv (pair_holds.mpr ⟨hav, hcv⟩)

/-- **Pruning of added content (antecedent)**. The same holds for the antecedent content (§3.3.3: 'The same holds for adding such a disjunct to the antecedent content').
The consequent content may be anything. -/
theorem antecedent_pruned (s : Splits 𝒜 𝒜 Sig φ P N) (h : Run 𝒜 Sig φ ψ V) (hV : V a c) : ∀ v, 𝒜 v → a.holds v → P v := by
  obtain ⟨_, _, _, _, _, _, hA, _, _, hiff⟩ := h
  obtain ⟨ha, _, hcl⟩ := (hiff a c).mp hV
  exact (s.separable a fun v hv hav => s.form v hv (phase_sound hA ha hv hav)).resolve_right fun h =>
    hcl (clash_iff_unconfirmed.mpr (s.unconfirmed.mono fun v hv hh => ⟨hv, h v hv (pair_holds.mp hh).1⟩))

/-- Pruning introduces no new vocabulary: every literal in a case surviving a pruning phase already occurred in the original formula under analysis. -/
theorem phase_written {D' : DNF A} {U U' : Mark A} (h : Phase Γ D U D' U') {d : Case A} (hd : d ∈ D') {l : Lit A} (hl : l ∈ d) :
    ∃ e, e ∈ D ∧ l ∈ e := by
  obtain ⟨D₁, _, ⟨H, hH, h₁, _⟩, ⟨_, hn, _⟩ | ⟨_, hW⟩⟩ := h
  · exact absurd hd (hn d)
  obtain ⟨M, c, hM, hc, hlc⟩ := whole_complete hW hd hl
  obtain ⟨d₁, hd₁, hcd⟩ : ∃ d₁, d₁ ∈ D₁.1 ∧ c ⊆ d₁ := by
    rcases hM.below with e | h'
    · exact ⟨c, e ▸ hc, fun _ h => h⟩
    · exact h'.1.plain.sub hc
  obtain ⟨e, he, hne, hde⟩ := (h₁ d₁).mp hd₁
  obtain ⟨S, hS, hp, _⟩ := hH e he hne
  obtain ⟨e', he', hs⟩ : ∃ e', e' ∈ S.1 ∧ d₁ ⊆ e' := by
    rcases hp.result_below with e' | h'
    · exact ⟨d₁, e' ▸ hde, fun _ h => h⟩
    · exact h'.1.sub hde
  obtain rfl : e' = e := by rw [hS] at he'; exact he'
  exact ⟨e', he, hs l (hcd l hlc)⟩

/-- Case `v` **conforms to every row of the setup**: everything established holds and everything not established fails. -/
def RowsHold (Sig : List (Row A)) (v : Val A) : Prop :=
  (∀ Z, Row.est Z ∈ Sig → Z v) ∧ ∀ Z, Row.notEst Z ∈ Sig → ¬ Z v

/-- For Σ⁺ = {q⁺}, the cases inside the boundary are those conforming to the setup. -/
theorem rowsHold_boundary {q : A} {v : Val A} (h : v q = true) : RowsHold [.est fun v => v q = true] v :=
  ⟨fun Z hZ => by cases List.mem_singleton.mp hZ; exact h, fun Z hZ => by cases List.mem_singleton.mp hZ⟩

/-- **What should survive is not lost**: on a branch whose antecedent alone does not settle the consequent content (`undecided`), any case `u` falling under branch `a`, the consequent content, and the setup
falls under one of the surviving consequents. Any case `v` agreeing with `u` on the vocabulary written in the consequent also falls under that same consequent (`same`; `v` may be `u` itself). -/
theorem consequent_kept (h : Run 𝒜 Sig φ ψ V) (ha : ∃ c, V a c) (undecided : ∃ w, 𝒜 w ∧ a.holds w ∧ ¬ ψ.holds w)
    {u v : Val A} (hu : 𝒜 u) (hau : a.holds u) (hψ : ψ.holds u) (rows : RowsHold Sig u)
    (same : ∀ e, e ∈ ψ → ∀ l, l ∈ e → l.holds u → l.holds v) : ∃ c, V a c ∧ c.holds v := by
  obtain ⟨As, Bs, _, _, Cs, _, _, hB, hC, hiff⟩ := h
  obtain ⟨w, hw, haw, hnw⟩ := undecided
  have haA : a ∈ As := let ⟨c, hc⟩ := ha; ((hiff a c).mp hc).1
  obtain ⟨c, hc, hcu⟩ := phase_covers (hC a haA) (fun hall => hnw (let ⟨_, hb, hbw⟩ := hall w ⟨hw, haw⟩; phase_sound hB hb hw hbw))
    ⟨hu, hau⟩ (phase_covers hB (fun hall => hnw (hall w hw)) hu hψ)
  refine ⟨c, (hiff a c).mpr ⟨haA, hc, fun hcl => ?_⟩, fun l hl => ?_⟩
  · have r : Remaining 𝒜 Sig (fun l => l ∈ a ∨ l ∈ c) u := ⟨hu, fun l hl => hl.elim (hau l) (hcu l), rows.1⟩
    rcases (clash_iff ..).mp hcl with h | ⟨Z, hZ, h⟩
    · exact h ⟨u, r⟩
    · exact rows.2 Z hZ (h u r)
  · obtain ⟨b, hb, hlb⟩ := phase_written (hC a haA) hc hl
    obtain ⟨e, he, hle⟩ := phase_written hB hb hlb
    exact same e he l hle (hcu l hl)

variable [DecidableEq A]

/-- If the surviving content is a single atom `p` and the added `Z` does not touch `p`, no disjunct straddles them. `drop` states that 𝒜 does not prevent ceasing to be `p`;
`free` states that merely ceasing to be `p` does not make something `Z`. -/
theorem separable_word {p : A} {Z : Val A → Prop} (drop : ∀ v, 𝒜 v → v p = true → 𝒜 (flipAt p v))
    (free : ∀ v, 𝒜 v → v p = true → Z (flipAt p v) → Z v) : Separable 𝒜 (fun v => v p = true) Z :=
  separable_iff.mpr fun v₁ _ h₁ _ p₁ n₁ _ p₂ =>
    ⟨flipAt p v₁, drop v₁ h₁ p₁, by simp [flipAt_self, p₁], fun h => n₁ (free v₁ h₁ p₁ h), fun a e => by
      have ne : a ≠ p := fun h => p₂ (by rw [← h, ← e, h]; exact p₁)
      rw [flipAt, ite_eq_right ne]⟩

end Added

/-! ### Gruesome Predicates (Including in the Antecedent) -/

section Boundary
variable [DecidableEq A] {𝒜 Γ : Ctx A} {φ ψ D : DNF A} {V : Case A → Case A → Prop} {Sig : List (Row A)} {a c : Case A}
  {q : A} {X Y : Val A → Prop}

/-- If content D entails X **inside** boundary q, then regardless of what it says outside, it splits into 'is X' and 'is outside the boundary'.
We assume neither 𝒜 nor X says anything about the boundary (`expanded`, `free`). -/
theorem boundary_splits (inside : ∀ v, 𝒜 v → v q = true → D.holds v → X v) (expanded : ∀ v, 𝒜 v → 𝒜 (flipAt q v))
    (free : ∀ v, X (flipAt q v) → X v) (hq : Row.est (fun v => v q = true) ∈ Sig) :
    Splits 𝒜 Γ Sig D X fun v => v q = false where
  form v hv hh := by
    by_cases e : v q = true
    · exact .inl (inside v hv e hh)
    · exact .inr (Bool.eq_false_iff.mpr e)
  separable c ent := by
    by_cases hc : Lit.neg q ∈ c
    · exact .inr fun v _ h => h _ hc
    refine .inl fun v hv h => ?_
    by_cases e : v q = true
    · exact (ent v hv h).resolve_right fun h' => absurd (e.symm.trans h') (by decide)
    -- Since c says nothing about the boundary, moving it inside the boundary preserves its truth
    have hp : Lit.pos q ∉ c := fun hl => e (h _ hl)
    have hf : flipAt q v q = true := by rw [flipAt_self, Bool.eq_false_iff.mpr e]; rfl
    exact free v ((ent _ (expanded v hv) (holds_flipAt hp hc h)).resolve_right fun h' => absurd (hf.symm.trans h') (by decide))
  unconfirmed := .of_est hq fun _ _ h h' => absurd (h'.symm.trans h.2) (by decide)

/-- **Whatever the rival predicate Y may be, everything surviving entails the mentioned predicate X** (§§2.2, 7, 7.3).
If the antecedent content (first half) or consequent content (second half) entails X inside the boundary, then regardless of what it says outside, the antecedent (consequent) of every surviving branch entails X.
Nothing is assumed about Y—not even incompatibility with X. In the abduction case of §7.3, whatever arbitrary property D is chosen, everything falling under the pruned antecedent
is C. -/
theorem arbitrary_outside_pruned (expanded : ∀ v, 𝒜 v → 𝒜 (flipAt q v)) (free : ∀ v, X (flipAt q v) → X v)
    (hq : Row.est (fun v => v q = true) ∈ Sig) (h : Run 𝒜 Sig φ ψ V) (hV : V a c) :
    ((∀ v, 𝒜 v → v q = true → φ.holds v → X v) → ∀ v, 𝒜 v → a.holds v → X v) ∧
    ((∀ v, 𝒜 v → v q = true → ψ.holds v → X v) → ∀ v, 𝒜 v → a.holds v → c.holds v → X v) :=
  ⟨fun inside => antecedent_pruned (boundary_splits inside expanded free hq) h hV,
   fun inside => consequent_pruned (boundary_splits inside expanded free hq) h hV⟩

/-- If X and Y are incompatible (`GruesomeForm`), gruesome content splits into 'inside the boundary and X' and 'outside the boundary and Y'. -/
theorem GruesomeForm.splits (g : GruesomeForm 𝒜 q X Y D) (hq : Row.est (fun v => v q = true) ∈ Sig) :
    Splits 𝒜 Γ Sig D (fun v => v q = true ∧ X v) fun v => v q = false ∧ Y v where
  form v hv := (g.form v hv).mp
  separable := separable_iff.mpr <| by
    rintro v₁ v₂ h₁ h₂ ⟨q₁, x₁⟩ _ ⟨q₂, y₂⟩ _
    have hf : flipAt q v₁ q = false := by rw [flipAt_self, q₁]; rfl
    refine ⟨flipAt q v₁, g.expanded v₁ h₁, fun h => ?_, fun h => g.exclusive v₁ h₁ q₁ ⟨x₁, h.2⟩, fun a ha => ?_⟩
    · exact absurd (hf.symm.trans h.1) (by decide)
    · have ne : a ≠ q := fun e => absurd (q₁.symm.trans (e ▸ ha) |>.trans q₂) (by decide)
      rw [flipAt, ite_eq_right ne]
  unconfirmed := .of_est hq fun _ _ h h' => absurd (h'.symm.trans h.2.1) (by decide)

/-- **When the antecedent is gruesome** (emerose in §7, etc.). Under Σ⁺ = {q⁺}, in whatever order F1–F5 are executed, and for any consequent content, the antecedent of every surviving branch
entails 'inside the boundary and X'. The projective class is restricted directly by the antecedent, without needing to rely on C3. -/
theorem gruesome_antecedent (g : GruesomeForm 𝒜 q X Y φ) (h : Run 𝒜 [.est fun v => v q = true] φ ψ V) (hV : V a c) :
    ∀ v, 𝒜 v → a.holds v → v q = true ∧ X v :=
  antecedent_pruned (g.splits (.head _)) h hV
end Boundary

/-- **In the consequent, the incompatibility of X and Y (§2.2) is indispensable**. Merely entailing X can be insufficient. If one chooses for the rival predicate a special kind of X compatible with X
(such as 'dark green' alongside green), then `(examined before t ∧ green) ∨ (dark green)` survives, continuing to predict dark green for emeralds not examined before t (first half).
If the non-establishment of being dark green belongs to the setup, that too is pruned (second half). Here the second colour `snd` is read as 'dark green'. -/
theorem special_case_survives :
    analyze (fun v => !v snd || v fst) Sig ante cons = [([[pos E]], [[[pos T, pos fst]], [[pos snd]]])] ∧
    analyze (fun v => !v snd || v fst) (.notEst (· snd) :: Sig) ante cons = [([[pos E]], [[[pos T, pos fst]]])] :=
  ⟨by decide, by decide⟩

end Grue
