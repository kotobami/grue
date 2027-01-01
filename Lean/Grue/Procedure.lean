import Grue.Calculator
/-!
# Part 2(g): Verdict Across F1–F5 (§3.3, §3.4)

§3.4 states that the verdict across F1–F5 is uniquely determined. Here we prove this in full
generality, including co-description, conjunctive overlay, and units:

1. Define the paper's procedure verbatim (`EachCase`, `Whole`, `Phase`, `Run`) without fixing any
   pruning order.
2. Prove that the output is uniquely determined regardless of pruning order (`run_unique`) and
   that no hollow element remains (`whole_complete`).
3. Prove that the computable function `analyze` agrees with this abstract procedure
   (`analyze_correct`).

It follows that the computed output is independent of both disjunct/literal order and predicate
enumeration order (`analyze_order_free`).
-/

namespace Grue
variable {A : Type}

/-! ## The paper's procedure -/

/-- The formula under analysis is either entailed by Γ or inconsistent with Γ, in which case it is rewritten to `∅` (§3.2.2). -/
def Vacuous (Γ : Ctx A) (D : DNF A) : Prop :=
  (∀ v, Γ v → D.holds v) ∨ ∀ v, Γ v → ¬ D.holds v

/-- **Per-disjunct pruning**: each case `c` of `D` is pruned in isolation until halting
(yielding `H c`), in any order. Cases entailed by or inconsistent with Γ become `∅` and are
dropped; the survivors form `D'`, inheriting unit markers (`U'`). -/
def EachCase (Γ : Ctx A) (D : DNF A) (U : Mark A) (D' : DNF A) (U' : Mark A) : Prop :=
  ∃ H : Case A → Formula A,
    (∀ c, c ∈ D → ¬ Vacuous Γ (only c) → ∃ S : Formula A, S.1 = only c ∧
      PruningFrame.Prunes (𝔽 := dnfFrame Γ) S (H c) ∧ PruningFrame.Halted (𝔽 := dnfFrame Γ) (H c)) ∧
    (∀ d, d ∈ D' ↔ ∃ c, c ∈ D ∧ ¬ Vacuous Γ (only c) ∧ d ∈ (H c).1) ∧
    (∀ d, U' d ↔ ∃ c, c ∈ D ∧ ¬ Vacuous Γ (only c) ∧ U c ∧ d ∈ (H c).1)

/-- Unit markers after conjunctive overlay (§3.3.4): an overlay conjunction `g` is a unit
when strictly narrower than (not Γ-equivalent to) one of its constituent cases, or when one of
its constituent cases is already a unit. (Since first-phase inputs have no units and no whole-formula
pruning follows the second phase, inheritance does not affect F1–F5.) -/
def overlayMark (Γ : Ctx A) (U : Mark A) (D : Formula A) : Mark A := fun g =>
  ∃ v₀, MinimalAt Γ D.1 (CasesOf (TermU Γ U D)) v₀ ∧ g = conjAll (CasesAt (CasesOf (TermU Γ U D)) v₀) ∧
    ∃ c, c ∈ CasesAt (CasesOf (TermU Γ U D)) v₀ ∧ (U c ∨ ¬ GEquiv Γ (only c) (only g))

/-- **Whole-formula pruning**: prunes the whole formula in any order without splitting units
until halting at `H`.
* If no co-description remains, `H` is the output.
* If co-description remains, `H` is rewritten to its conjunctive overlay, each overlay conjunction
  is pruned in isolation (forming `R`), and whole-formula pruning is applied to `R` treating every
  overlay conjunction as an indivisible symbol. -/
def Whole (Γ : Ctx A) (D : Formula A) (U : Mark A) (D' : DNF A) (U' : Mark A) : Prop :=
  ∃ H : Formula A, PruningFrame.Prunes (𝔽 := unitFrame Γ U) D H ∧ PruningFrame.Halted (𝔽 := unitFrame Γ U) H ∧
    ((¬ PruningFrame.CoDescribed (𝔽 := unitFrame Γ U) H ∧ D' = H.1 ∧ ∀ d, U' d ↔ d ∈ H.1 ∧ U d) ∨
     (PruningFrame.CoDescribed (𝔽 := unitFrame Γ U) H ∧ ∃ R R' : Formula A,
        EachCase Γ (OverlayU Γ U H) (overlayMark Γ U H) R.1 U' ∧
        PruningFrame.Prunes (𝔽 := unitFrame Γ fun _ => True) R R' ∧
        PruningFrame.Halted (𝔽 := unitFrame Γ fun _ => True) R' ∧ D' = R'.1))

/-- **A single pruning phase** (F2, and each antecedent cell in F3): per-disjunct pruning
followed by whole-formula pruning on the disjunction `D₁` of survivors (yielding `∅` if `D₁` is
entailed by or inconsistent with Γ). -/
def Phase (Γ : Ctx A) (D : DNF A) (U : Mark A) (D' : DNF A) (U' : Mark A) : Prop :=
  ∃ (D₁ : Formula A) (U₁ : Mark A), EachCase Γ D U D₁.1 U₁ ∧
    ((Vacuous Γ D₁.1 ∧ (∀ d, d ∉ D') ∧ ∀ d, ¬ U' d) ∨ (¬ Vacuous Γ D₁.1 ∧ Whole Γ D₁ U₁ D' U'))

/-- **Full Projection Analysis across F1–F5** for antecedent content `φ` and consequent
content `ψ`. `V a c` holds iff the cell pair `(a, c)` survives to the end; grafting the surviving
cell pairs yields the pruned tree. -/
def Run (𝒜 : Ctx A) (Sig : List (Row A)) (φ ψ : DNF A) (V : Case A → Case A → Prop) : Prop :=
  ∃ (As Bs : DNF A) (UA UB : Mark A) (Cs : Case A → DNF A) (UC : Case A → Mark A),
    Phase 𝒜 φ noUnits As UA ∧ Phase 𝒜 ψ noUnits Bs UB ∧                                 -- F2
    (∀ a, a ∈ As → Phase (fun v => 𝒜 v ∧ a.holds v) Bs UB (Cs a) (UC a)) ∧                -- F3
    ∀ a c, V a c ↔ a ∈ As ∧ c ∈ Cs a ∧ ¬ Clash 𝒜 Sig (fun l => l ∈ a ∨ l ∈ c)             -- F4 and F5

/-! ## Uniqueness of the verdict -/

theorem possible_of_not_vacuous {Γ : Ctx A} {c : Case A} (h : ¬ Vacuous Γ (only c)) :
    ∃ v, Γ v ∧ c.holds v :=
  Classical.byContradiction fun hn => h (.inr fun v hv hc => hn ⟨v, hv, only_holds.mp hc⟩)

/-- Per-disjunct pruning is order-independent and yields the union of all names (`trim`) of each case. -/
theorem eachCase_iff {Γ : Ctx A} {D D' : DNF A} {U U' : Mark A} (hD : ∀ c, c ∈ D → c.Finite) :
    EachCase Γ D U D' U' ↔
      (∀ d, d ∈ D' ↔ ∃ c, c ∈ D ∧ ¬ Vacuous Γ (only c) ∧ d = trim Γ c) ∧
      (∀ d, U' d ↔ ∃ c, c ∈ D ∧ ¬ Vacuous Γ (only c) ∧ U c ∧ d = trim Γ c) := by
  classical
  constructor
  · rintro ⟨H, hH, h₁, h₂⟩
    have key : ∀ c, c ∈ D → ¬ Vacuous Γ (only c) → ∀ d, d ∈ (H c).1 ↔ d = trim Γ c := fun c hc hv d => by
      obtain ⟨S, hS, hp, hh⟩ := hH c hc hv
      rw [single_halts hS (possible_of_not_vacuous hv) hp hh]; exact Iff.rfl
    refine ⟨fun d => (h₁ d).trans ?_, fun d => (h₂ d).trans ?_⟩
    · exact exists_congr fun c => and_congr_right fun hc => and_congr_right fun hv => key c hc hv d
    · exact exists_congr fun c => and_congr_right fun hc => and_congr_right fun hv =>
        and_congr_right fun _ => key c hc hv d
  · rintro ⟨h₁, h₂⟩
    have run : ∀ c, c ∈ D → ∃ S H : Formula A, S.1 = only c ∧
        PruningFrame.Prunes (𝔽 := dnfFrame Γ) S H ∧ PruningFrame.Halted (𝔽 := dnfFrame Γ) H := fun c hc =>
      let S : Formula A := ⟨only c, only_finite (hD c hc)⟩
      let ⟨H, h⟩ := PruningFrame.exists_halted (𝔽 := dnfFrame Γ) S
      ⟨S, H, rfl, h⟩
    let empty : Formula A := ⟨fun _ => False, [], fun _ h => h.elim⟩
    refine ⟨fun c => if hc : c ∈ D then (run c hc).choose_spec.choose else empty, fun c hc _ => ?_, ?_, ?_⟩
    · obtain ⟨hS, hp, hh⟩ := (run c hc).choose_spec.choose_spec
      exact ⟨_, hS, by simp only [hc, dite_true]; exact hp, by simp only [hc, dite_true]; exact hh⟩
    all_goals
      intro d
      have key : ∀ c, c ∈ D → ¬ Vacuous Γ (only c) →
          (d ∈ (if hc : c ∈ D then (run c hc).choose_spec.choose else empty).1 ↔ d = trim Γ c) := by
        intro c hc hv
        obtain ⟨hS, hp, hh⟩ := (run c hc).choose_spec.choose_spec
        simp only [hc, dite_true]
        rw [single_halts hS (possible_of_not_vacuous hv) hp hh]; exact Iff.rfl
    · exact (h₁ d).trans (exists_congr fun c => and_congr_right fun hc => and_congr_right fun hv =>
        (key c hc hv).symm)
    · exact (h₂ d).trans (exists_congr fun c => and_congr_right fun hc => and_congr_right fun hv =>
        and_congr_right fun _ => (key c hc hv).symm)

theorem eachCase_unique {Γ : Ctx A} {D D₁ D₂ : DNF A} {U U₁ U₂ : Mark A} (hD : ∀ c, c ∈ D → c.Finite)
    (h₁ : EachCase Γ D U D₁ U₁) (h₂ : EachCase Γ D U D₂ U₂) : D₁ = D₂ ∧ U₁ = U₂ := by
  obtain ⟨a₁, b₁⟩ := (eachCase_iff hD).mp h₁
  obtain ⟨a₂, b₂⟩ := (eachCase_iff hD).mp h₂
  exact ⟨DNF.ext fun d => (a₁ d).trans (a₂ d).symm, funext fun d => propext ((b₁ d).trans (b₂ d).symm)⟩

/-- Unit markers after conjunctive overlay are independent of which halted formula pruning reached. -/
theorem overlayMark_path_independent {Γ : Ctx A} {U : Mark A} {D H : Formula A}
    (h : PruningFrame.Prunes (𝔽 := unitFrame Γ U) D H) : overlayMark Γ U H = overlayMark Γ U D := by
  have hT : TermU Γ U H = TermU Γ U D := funext fun M => propext h.minimal_iff.symm
  have hE : GEquiv Γ H.1 D.1 := PruningFrame.sound h
  have hM : ∀ S v₀, MinimalAt Γ H.1 S v₀ ↔ MinimalAt Γ D.1 S v₀ := fun S v₀ =>
    ⟨fun m => ⟨m.ctx, (hE v₀ m.ctx).mp m.sat, fun v hv h => m.least v hv ((hE v hv).mpr h)⟩,
     fun m => ⟨m.ctx, (hE v₀ m.ctx).mpr m.sat, fun v hv h => m.least v hv ((hE v hv).mp h)⟩⟩
  funext g
  simp only [overlayMark, hT, hM]

/-- If the formula under analysis is not vacuous, no overlay conjunction is vacuous either. -/
theorem overlay_case_not_vacuous {Γ : Ctx A} {U : Mark A} {D : Formula A} (hv : ¬ Vacuous Γ D.1) {g : Case A}
    (hg : g ∈ OverlayU Γ U D) : ¬ Vacuous Γ (only g) := by
  rintro (hall | hnone)
  · exact hv (.inl fun w hw => (overlayU_equiv Γ U D w hw).mp ⟨g, hg, only_holds.mp (hall w hw)⟩)
  · obtain ⟨v₀, h₀, rfl⟩ := hg
    exact hnone v₀ h₀.ctx (only_holds.mpr (conjAll_holds.mpr fun _ h => h.2))

/-- Whole-formula pruning after conjunctive overlay halts without deleting anything (`overlay_is_final`). -/
theorem overlay_halted {Γ : Ctx A} {U U' W : Mark A} {D R : Formula A} (hv : ¬ Vacuous Γ D.1)
    (hR : EachCase Γ (OverlayU Γ U D) W R.1 U') : PruningFrame.Halted (𝔽 := unitFrame Γ fun _ => True) R :=
  (overlay_is_final (U := U) (D := D) fun d =>
    (((eachCase_iff fun _ => (overlayU_finite Γ U D).case).mp hR).1 d).trans
      (exists_congr fun _ => and_congr_right fun hg =>
        ⟨fun h => h.2, fun h => ⟨overlay_case_not_vacuous hv hg, h⟩⟩)).2.1

theorem whole_unique {Γ : Ctx A} {D : Formula A} {D₁ D₂ : DNF A} {U U₁ U₂ : Mark A} (hv : ¬ Vacuous Γ D.1)
    (h₁ : Whole Γ D U D₁ U₁) (h₂ : Whole Γ D U D₂ U₂) : D₁ = D₂ ∧ U₁ = U₂ := by
  obtain ⟨H₁, p₁, s₁, r₁⟩ := h₁
  obtain ⟨H₂, p₂, s₂, r₂⟩ := h₂
  by_cases hc : PruningFrame.CoDescribed (𝔽 := unitFrame Γ U) D
  · obtain ⟨_, R₁, R₁', e₁, q₁, _, rfl⟩ := r₁.resolve_left fun h => h.1 (p₁.coDescribed_iff.mp hc)
    obtain ⟨_, R₂, R₂', e₂, q₂, _, rfl⟩ := r₂.resolve_left fun h => h.1 (p₂.coDescribed_iff.mp hc)
    rw [overlayU_path_independent p₁, overlayMark_path_independent p₁] at e₁
    rw [overlayU_path_independent p₂, overlayMark_path_independent p₂] at e₂
    obtain rfl := (overlay_halted hv e₁).eq_of_prunes q₁
    obtain rfl := (overlay_halted hv e₂).eq_of_prunes q₂
    exact eachCase_unique (fun c hc => (overlayU_finite Γ U D).case hc) e₁ e₂
  · obtain ⟨_, d₁, u₁⟩ := r₁.resolve_right fun h => hc (p₁.coDescribed_iff.mpr h.1)
    obtain ⟨_, d₂, u₂⟩ := r₂.resolve_right fun h => hc (p₂.coDescribed_iff.mpr h.1)
    obtain rfl := PruningFrame.confluent hc p₁ s₁ p₂ s₂
    exact ⟨d₁.trans d₂.symm, funext fun d => propext ((u₁ d).trans (u₂ d).symm)⟩

/-- **Uniqueness per pruning phase** (§3.4). -/
theorem phase_unique {Γ : Ctx A} {D D₁ D₂ : DNF A} {U U₁ U₂ : Mark A} (hD : ∀ c, c ∈ D → c.Finite)
    (h₁ : Phase Γ D U D₁ U₁) (h₂ : Phase Γ D U D₂ U₂) : D₁ = D₂ ∧ U₁ = U₂ := by
  obtain ⟨E₁, V₁, e₁, r₁⟩ := h₁
  obtain ⟨E₂, V₂, e₂, r₂⟩ := h₂
  obtain ⟨hE, rfl⟩ := eachCase_unique hD e₁ e₂
  obtain rfl : E₁ = E₂ := Subtype.ext hE
  rcases r₁ with ⟨hv, d₁, u₁⟩ | ⟨hv, w₁⟩
  · obtain ⟨_, d₂, u₂⟩ := r₂.resolve_right fun h => h.1 hv
    exact ⟨DNF.ext fun d => ⟨fun h => absurd h (d₁ d), fun h => absurd h (d₂ d)⟩,
      funext fun d => propext ⟨fun h => absurd h (u₁ d), fun h => absurd h (u₂ d)⟩⟩
  · exact whole_unique hv w₁ (r₂.resolve_left fun h => hv h.1).2

/-- **Completeness (combining pruning and conjunctive overlay)**: every literal surviving in
the core formula occurs in at least one deletion-minimal formula of the formula under analysis;
hence no hollow element remains (§3.4).
* Without co-description, the core formula is the unique deletion-minimal formula itself.
* With co-description, the conjunctive overlay is built solely from cases occurring in co-description terms.

Note that this is not claimed for intermediate halted formulas (`Halted`) under co-description:
because duplicate cases are merged as sets here, a literal that might otherwise be deleted can
occasionally linger in an intermediate halted formula, but never in the final core formula. -/
theorem whole_complete {Γ : Ctx A} {D : Formula A} {U U' : Mark A} {D' : DNF A} (h : Whole Γ D U D' U')
    {d : Case A} (hd : d ∈ D') {l : Lit A} (hl : l ∈ d) : ∃ M c, TermU Γ U D M ∧ c ∈ M.1 ∧ l ∈ c := by
  obtain ⟨H, hp, hh, ⟨hc, rfl, _⟩ | ⟨_, R, R', hE, hq, _, rfl⟩⟩ := h
  · obtain ⟨M, hM⟩ := PruningFrame.exists_minimal (𝔽 := unitFrame Γ U) D
    obtain rfl := PruningFrame.halted_eq_minimal (fun h' => hc (hp.coDescribed_iff.mp h')) hp hh hM
    exact ⟨_, d, hM, hd, hl⟩
  · have hR : ∃ c, c ∈ R.1 ∧ d ⊆ c := by
      rcases hq.result_below with e | h'
      · exact ⟨d, e ▸ hd, fun _ h => h⟩
      · exact h'.1.plain.sub hd
    obtain ⟨c, hcR, hdc⟩ := hR
    obtain ⟨g, ⟨v₀, _, rfl⟩, _, rfl⟩ :=
      (((eachCase_iff fun _ => (overlayU_finite Γ U H).case).mp hE).1 c).mp hcR
    obtain ⟨c', ⟨⟨M, hM, hc'⟩, _⟩, hl'⟩ := trim_sub Γ _ l (hdc l hl)
    exact ⟨M, c', hp.minimal_iff.mpr hM, hc', hl'⟩

/-- Every case appearing in the output of a pruning phase has finitely many literals. -/
theorem phase_finite {Γ : Ctx A} {D D' : DNF A} {U U' : Mark A} (h : Phase Γ D U D' U')
    {c : Case A} (hc : c ∈ D') : c.Finite := by
  obtain ⟨D₁, U₁, _, ⟨_, hn, _⟩ | ⟨_, H, _, _, ⟨_, rfl, _⟩ | ⟨_, _, R', _, _, _, rfl⟩⟩⟩ := h
  · exact absurd hc (hn c)
  · exact H.2.case hc
  · exact R'.2.case hc

/-- **Uniqueness across F1–F5** (§3.4): pruning may proceed in any order at every phase and
for every disjunct, including when co-description, conjunctive overlay, and units occur. -/
theorem run_unique {𝒜 : Ctx A} {Sig : List (Row A)} {φ ψ : DNF A} {V₁ V₂ : Case A → Case A → Prop}
    (hφ : φ.Finite) (hψ : ψ.Finite) (h₁ : Run 𝒜 Sig φ ψ V₁) (h₂ : Run 𝒜 Sig φ ψ V₂) : V₁ = V₂ := by
  obtain ⟨As₁, Bs₁, _, UB₁, Cs₁, UC₁, a₁, b₁, c₁, v₁⟩ := h₁
  obtain ⟨As₂, Bs₂, _, UB₂, Cs₂, UC₂, a₂, b₂, c₂, v₂⟩ := h₂
  obtain ⟨rfl, _⟩ := phase_unique (fun _ => hφ.case) a₁ a₂
  obtain ⟨rfl, rfl⟩ := phase_unique (fun _ => hψ.case) b₁ b₂
  funext a c
  refine propext ((v₁ a c).trans (Iff.trans (and_congr_right fun ha => ?_) (v₂ a c).symm))
  rw [(phase_unique (fun _ => phase_finite b₁) (c₁ a ha) (c₂ a ha)).1]

/-! ## Existence of the verdict -/

theorem eachCase_exists {Γ : Ctx A} {D : DNF A} (hD : D.Finite) (U : Mark A) :
    ∃ (D' : Formula A) (U' : Mark A), EachCase Γ D U D'.1 U' :=
  ⟨⟨fun d => ∃ c, c ∈ D ∧ ¬ Vacuous Γ (only c) ∧ d = trim Γ c,
      covers_of_sub hD fun _ ⟨c, hc, _, e⟩ => ⟨c, hc, e ▸ trim_sub Γ c⟩⟩,
    fun d => ∃ c, c ∈ D ∧ ¬ Vacuous Γ (only c) ∧ U c ∧ d = trim Γ c,
    (eachCase_iff fun _ => hD.case).mpr ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩

theorem phase_exists (Γ : Ctx A) {D : DNF A} (hD : D.Finite) (U : Mark A) :
    ∃ (D' : Formula A) (U' : Mark A), Phase Γ D U D'.1 U' := by
  obtain ⟨D₁, U₁, h₁⟩ := eachCase_exists (Γ := Γ) hD U
  by_cases hv : Vacuous Γ D₁.1
  · exact ⟨⟨fun _ => False, [], fun _ h => h.elim⟩, noUnits, D₁, U₁, h₁, .inl ⟨hv, fun _ h => h, fun _ h => h⟩⟩
  obtain ⟨H, hp, hh⟩ := PruningFrame.exists_halted (𝔽 := unitFrame Γ U₁) D₁
  by_cases hc : PruningFrame.CoDescribed (𝔽 := unitFrame Γ U₁) H
  · obtain ⟨R, U', h⟩ := eachCase_exists (Γ := Γ) (overlayU_finite Γ U₁ H) (overlayMark Γ U₁ H)
    obtain ⟨R', hp', hh'⟩ := PruningFrame.exists_halted (𝔽 := unitFrame Γ fun _ => True) R
    exact ⟨R', U', D₁, U₁, h₁, .inr ⟨hv, H, hp, hh, .inr ⟨hc, R, R', h, hp', hh', rfl⟩⟩⟩
  · exact ⟨H, fun d => d ∈ H.1 ∧ U₁ d, D₁, U₁, h₁, .inr ⟨hv, H, hp, hh, .inl ⟨hc, rfl, fun _ => Iff.rfl⟩⟩⟩

/-- F1–F5 always terminates; combined with `run_unique`, the verdict exists and is unique. -/
theorem run_exists (𝒜 : Ctx A) (Sig : List (Row A)) {φ ψ : DNF A} (hφ : φ.Finite) (hψ : ψ.Finite) :
    ∃ V, Run 𝒜 Sig φ ψ V := by
  obtain ⟨As, UA, ha⟩ := phase_exists 𝒜 hφ noUnits
  obtain ⟨Bs, UB, hb⟩ := phase_exists 𝒜 hψ noUnits
  have hc := fun a : Case A => phase_exists (fun v => 𝒜 v ∧ a.holds v) Bs.2 UB
  exact ⟨_, As.1, Bs.1, UA, UB, fun a => (hc a).choose.1, fun a => (hc a).choose_spec.choose, ha, hb,
    fun a _ => (hc a).choose_spec.choose_spec, fun _ _ => Iff.rfl⟩

/-! ## Correctness of the computation

The remainder of this file proves component by component that `analyze` implements `Run`. -/

section Calculation
variable [DecidableEq A] [Atoms A]

/-- Reads a list of cells as a set of cases. -/
def cellsD (cs : List (Cell A)) : DNF A := fun d => ∃ x, x ∈ cs ∧ d = toCase x.lits

/-- Unit marker induced by a list of cells (a case is a unit if any matching cell is marked). -/
def cellsU (cs : List (Cell A)) : Mark A := fun d => ∃ x, x ∈ cs ∧ x.unit = true ∧ d = toCase x.lits

/-- The names recorded in cell `x` are precisely all names of its case. -/
def NamesOK (Γ : Ctx A) (x : Cell A) : Prop :=
  ∀ n, IsName Γ (toCase x.lits) n ↔ ∃ s, s ∈ x.names ∧ toCase s = n

/-- Case `c` is satisfiable under Γ. -/
def Possible (Γ : Ctx A) (c : Case A) : Prop := ∃ v, Γ v ∧ c.holds v

omit [DecidableEq A] [Atoms A] in
theorem dedupBy_spec {α β : Type} {same : α → α → Bool} {k : α → β}
    (h : ∀ a b, same a b = true ↔ k a = k b) : ∀ l : List α,
    (∀ x, x ∈ dedupBy same l → x ∈ l) ∧ (∀ x, x ∈ l → ∃ y, y ∈ dedupBy same l ∧ k y = k x) ∧
      (dedupBy same l).Pairwise fun a b => k a ≠ k b
  | [] => ⟨fun _ h => h, fun _ h => (nomatch h), .nil⟩
  | a :: l => by
    obtain ⟨h₁, h₂, h₃⟩ := dedupBy_spec h l
    refine ⟨fun x hx => ?_, fun x hx => ?_, List.pairwise_cons.mpr ⟨fun b hb e => ?_, h₃.filter _⟩⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .head _
      · exact .tail _ (h₁ x (List.mem_filter.mp hx).1)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, .head _, rfl⟩
      · obtain ⟨y, hy, e⟩ := h₂ x hx
        by_cases hs : same a y = true
        · exact ⟨a, .head _, ((h a y).mp hs).trans e⟩
        · exact ⟨y, .tail _ (List.mem_filter.mpr ⟨hy, by simpa using hs⟩), e⟩
    · have := (List.mem_filter.mp hb).2
      rw [(h a b).mpr e] at this; cases this

omit [DecidableEq A] [Atoms A] in
theorem eq_of_key {α β : Type} {k : α → β} {l : List α} (h : l.Pairwise fun a b => k a ≠ k b) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (e : k x = k y) : x = y := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd e (h₁ y hy')
    · exact absurd e.symm (h₁ x hx')
    · exact ih h₂ hx' hy'

omit [DecidableEq A] [Atoms A] in
theorem toDNF_single (l : CaseL A) : toDNF [l] = only (toCase l) := DNF.ext fun d =>
  ⟨fun ⟨_, h, e⟩ => by cases List.mem_singleton.mp h; exact e, fun e => ⟨l, .head _, e⟩⟩

omit [DecidableEq A] [Atoms A] in
theorem toDNF_lits (cs : List (Cell A)) : toDNF (cs.map (·.lits)) = cellsD cs := DNF.ext fun d => by
  constructor
  · rintro ⟨l, hl, rfl⟩; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩

omit [DecidableEq A] [Atoms A] in
theorem toCase_finite (l : CaseL A) : (toCase l).Finite := ⟨l, fun _ => Iff.rfl⟩

omit [DecidableEq A] [Atoms A] in
theorem cellsD_finite (cs : List (Cell A)) : (cellsD cs).Finite := toDNF_lits cs ▸ toDNF_finite _

/-! ### Per-disjunct pruning -/

/-- `namesOf` enumerates all and only the names of a case. -/
theorem mem_namesOf {Γ : CtxB A} {l : CaseL A} (hc : Possible Γ.toCtx (toCase l)) (n : Case A) :
    IsName Γ.toCtx (toCase l) n ↔ ∃ s, s ∈ namesOf Γ l ∧ toCase s = n := by
  have hS : (toFormula [l]).1 = only (toCase l) := toDNF_single l
  have hnd : NodupCases [l] := List.pairwise_singleton _ _
  constructor
  · intro hn
    let M : Formula A := ⟨only n, only_finite ((toCase_finite l).sub hn.sub)⟩
    obtain ⟨P, hP, e⟩ := (forms_correct hnd M).mp ((term_only hS hc).mpr ⟨n, rfl, hn⟩)
    have e : toDNF P = only n := congrArg Subtype.val e
    have hnP : n ∈ toDNF P := by rw [e]; rfl
    cases P with
    | nil => obtain ⟨_, h, _⟩ := hnP; cases h
    | cons s P =>
      have hs : toCase s ∈ toDNF (s :: P) := ⟨s, .head _, rfl⟩
      rw [e] at hs
      exact ⟨s, List.mem_filterMap.mpr ⟨_, hP, rfl⟩, hs⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨P, hP, hh⟩ := List.mem_filterMap.mp hs
    obtain ⟨n, e, hn⟩ := (term_only hS hc).mp ((forms_correct hnd _).mpr ⟨P, hP, rfl⟩)
    cases P with
    | nil => cases hh
    | cons t P =>
      obtain rfl : t = s := Option.some.inj hh
      have ht : toCase t ∈ toDNF (t :: P) := ⟨t, .head _, rfl⟩
      have e : toDNF (t :: P) = only n := e
      rw [e] at ht
      exact (show toCase t = n from ht) ▸ hn

theorem trimCell_spec {Γ : CtxB A} {l : CaseL A} (b : Bool) (hc : Possible Γ.toCtx (toCase l)) :
    toCase (trimCell Γ l b).lits = trim Γ.toCtx (toCase l) ∧ NamesOK Γ.toCtx (trimCell Γ l b) := by
  have e : toCase (trimCell Γ l b).lits = trim Γ.toCtx (toCase l) := Case.ext fun x => by
    show x ∈ l.filter _ ↔ ∃ n, IsName Γ.toCtx (toCase l) n ∧ x ∈ n
    simp only [List.mem_filter, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, s, hs, hx⟩; exact ⟨toCase s, (mem_namesOf hc _).mpr ⟨s, hs, rfl⟩, hx⟩
    · rintro ⟨n, hn, hx⟩
      obtain ⟨s, hs, rfl⟩ := (mem_namesOf hc _).mp hn
      exact ⟨hn.sub x hx, s, hs, hx⟩
  exact ⟨e, fun n => by rw [e, isName_trim (toCase_finite l) hc]; exact mem_namesOf hc n⟩

theorem voidB_iff {Γ : CtxB A} {l : CaseL A} : voidB Γ l = true ↔ ¬ Possible Γ.toCtx (toCase l) := by
  simp only [voidB, allV_iff, Bool.not_eq_true', Possible, not_exists, not_and, ← evalC_iff]
  exact forall_congr' fun v => by cases h : Γ v <;> simp [CtxB.toCtx, h]

theorem idleB_iff {Γ : CtxB A} {L : DNFL A} : idleB Γ L = true ↔ ∀ v, Γ.toCtx v → (toDNF L).holds v := by
  simp only [idleB, allV_iff, Bool.or_eq_true, Bool.not_eq_true', ← evalD_iff]
  exact forall_congr' fun v => by cases h : Γ v <;> simp [CtxB.toCtx, h]

theorem vacuousB_iff {Γ : CtxB A} {l : CaseL A} :
    (voidB Γ l || idleB Γ [l]) = true ↔ Vacuous Γ.toCtx (only (toCase l)) := by
  rw [Bool.or_eq_true, voidB_iff, idleB_iff, toDNF_single, or_comm]
  exact or_congr Iff.rfl ⟨fun h v hv hc => h ⟨v, hv, only_holds.mp hc⟩,
    fun h ⟨v, hv, hc⟩ => h v hv (only_holds.mpr hc)⟩

omit [DecidableEq A] [Atoms A] in
/-- Pruning a case in isolation preserves satisfiability under Γ. -/
theorem possible_trim {Γ : Ctx A} {c : Case A} (hf : c.Finite) (hc : Possible Γ c) : Possible Γ (trim Γ c) :=
  let ⟨v, hv, h⟩ := hc; ⟨v, hv, (trim_equiv hf hc v hv).mpr h⟩

theorem caseStage_correct (Γ : CtxB A) (cs : List (Cell A)) :
    EachCase Γ.toCtx (cellsD cs) (cellsU cs) (cellsD (cs.filterMap (caseStage Γ)))
      (cellsU (cs.filterMap (caseStage Γ))) ∧
    ∀ x, x ∈ cs.filterMap (caseStage Γ) → Possible Γ.toCtx (toCase x.lits) ∧ NamesOK Γ.toCtx x := by
  have some_iff : ∀ {x y}, caseStage Γ x = some y ↔
      ¬ Vacuous Γ.toCtx (only (toCase x.lits)) ∧ trimCell Γ x.lits x.unit = y := fun {x y} => by
    rw [← vacuousB_iff, caseStage]
    split <;> simp_all
  refine ⟨(eachCase_iff fun _ => (cellsD_finite cs).case).mpr ⟨fun d => ?_, fun d => ?_⟩, fun y hy => ?_⟩
  · constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, h⟩ := List.mem_filterMap.mp hy
      obtain ⟨hv, rfl⟩ := some_iff.mp h
      exact ⟨_, ⟨x, hx, rfl⟩, hv, (trimCell_spec _ (possible_of_not_vacuous hv)).1⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hv, rfl⟩
      exact ⟨_, List.mem_filterMap.mpr ⟨x, hx, some_iff.mpr ⟨hv, rfl⟩⟩,
        (trimCell_spec _ (possible_of_not_vacuous hv)).1.symm⟩
  · constructor
    · rintro ⟨y, hy, hu, rfl⟩
      obtain ⟨x, hx, h⟩ := List.mem_filterMap.mp hy
      obtain ⟨hv, rfl⟩ := some_iff.mp h
      exact ⟨_, ⟨x, hx, rfl⟩, hv, ⟨x, hx, hu, rfl⟩, (trimCell_spec _ (possible_of_not_vacuous hv)).1⟩
    · rintro ⟨_, _, hv, ⟨x, hx, hu, rfl⟩, rfl⟩
      exact ⟨_, List.mem_filterMap.mpr ⟨x, hx, some_iff.mpr ⟨hv, rfl⟩⟩, hu,
        (trimCell_spec _ (possible_of_not_vacuous hv)).1.symm⟩
  · obtain ⟨x, _, h⟩ := List.mem_filterMap.mp hy
    obtain ⟨hv, rfl⟩ := some_iff.mp h
    have hp := possible_of_not_vacuous hv
    obtain ⟨e, hn⟩ := trimCell_spec x.unit hp
    exact ⟨e ▸ possible_trim (toCase_finite _) hp, hn⟩

/-! ### Whole-formula pruning -/

/-- Invariant on the cell list passed to whole-formula pruning: duplicate cases are merged, and unit markers and names are accurate. -/
structure Merged (Γ : Ctx A) (cs : List (Cell A)) : Prop where
  nodup : cs.Pairwise fun a b => toCase a.lits ≠ toCase b.lits
  unit : ∀ x, x ∈ cs → (x.unit = true ↔ cellsU cs (toCase x.lits))
  ok : ∀ x, x ∈ cs → Possible Γ (toCase x.lits) ∧ NamesOK Γ x

omit [Atoms A] in
theorem mergeCells_spec {Γ : Ctx A} {cs : List (Cell A)}
    (h : ∀ x, x ∈ cs → Possible Γ (toCase x.lits) ∧ NamesOK Γ x) :
    cellsD (mergeCells cs) = cellsD cs ∧ cellsU (mergeCells cs) = cellsU cs ∧ Merged Γ (mergeCells cs) := by
  obtain ⟨h₁, h₂, h₃⟩ := dedupBy_spec (k := fun c : Cell A => toCase c.lits)
    (same := fun a b => sameCase a.lits b.lits) (fun _ _ => sameCase_iff) cs
  have hu : ∀ c : Cell A, (cs.any fun d => d.unit && sameCase d.lits c.lits) = true ↔
      cellsU cs (toCase c.lits) := fun c => by
    simp only [List.any_eq_true, Bool.and_eq_true, sameCase_iff, cellsU]
    exact exists_congr fun d => and_congr_right fun _ => and_congr_right fun _ => eq_comm
  have mem : ∀ x, x ∈ mergeCells cs → ∃ c, c ∈ cs ∧ x.lits = c.lits ∧ x.names = c.names ∧
      (x.unit = true ↔ cellsU cs (toCase x.lits)) := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact ⟨c, h₁ c hc, rfl, rfl, hu c⟩
  have hU : cellsU (mergeCells cs) = cellsU cs := by
    refine funext fun d => propext ⟨?_, ?_⟩
    · rintro ⟨x, hx, hxu, rfl⟩
      obtain ⟨_, _, _, _, h⟩ := mem x hx
      exact h.mp hxu
    · rintro ⟨x, hx, hxu, rfl⟩
      obtain ⟨y, hy, e⟩ := h₂ x hx
      exact ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, (hu y).mpr ⟨x, hx, hxu, e⟩, e.symm⟩
  refine ⟨DNF.ext fun d => ⟨?_, ?_⟩, hU, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc, e, _⟩ := mem x hx
    exact ⟨c, hc, by rw [e]⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, e⟩ := h₂ x hx
    exact ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, e.symm⟩
  · exact List.pairwise_map.mpr (h₃.imp fun h => h)
  · obtain ⟨_, _, _, _, h⟩ := mem x hx
    rw [hU]; exact h
  · obtain ⟨c, hc, e, en, _⟩ := mem x hx
    obtain ⟨hp, hn⟩ := h c hc
    exact ⟨by rw [e]; exact hp, by intro n; rw [e, en]; exact hn n⟩

omit [Atoms A] in
/-- Relabelling a case of a co-description term with its original cell's names and unit status preserves accuracy. -/
theorem relabel_spec {Γ : Ctx A} {cs : List (Cell A)} (h : Merged Γ cs) {D : Formula A} {P : DNFL A}
    (hP : TermU Γ (cellsU cs) D (toFormula P)) {s : CaseL A} (hs : s ∈ P) :
    toCase (relabel cs s).lits = toCase s ∧ ((relabel cs s).unit = true ↔ cellsU cs (toCase s)) ∧
      NamesOK Γ (relabel cs s) := by
  unfold relabel
  cases e : cs.find? fun c => sameCase c.lits s with
  | some c =>
    have hc := List.mem_of_find?_eq_some e
    have he : toCase c.lits = toCase s := sameCase_iff.mp (List.find?_some (p := fun c : Cell A => sameCase c.lits s) e)
    exact ⟨he, he ▸ h.unit c hc, (h.ok c hc).2⟩
  | none =>
    have hno : ¬ cellsU cs (toCase s) := fun ⟨x, hx, _, hxe⟩ =>
      List.find?_eq_none.mp e x hx (sameCase_iff.mpr hxe.symm)
    refine ⟨rfl, ⟨fun h => (nomatch h), fun h => absurd h hno⟩, fun n => ?_⟩
    refine (hP.irredundant.name_iff ⟨s, hs, rfl⟩ hno).trans ⟨fun h => ⟨s, .head _, h.symm⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩
    cases List.mem_singleton.mp ht; rfl

/-! ### Conjunctive overlay -/

omit [DecidableEq A] [Atoms A] in
theorem mem_dedup_eq {α : Type} [DecidableEq α] {l : List α} {x : α} :
    x ∈ dedupBy (fun a b => decide (a = b)) l ↔ x ∈ l := by
  obtain ⟨h₁, h₂, _⟩ := dedupBy_spec (k := id) (same := fun a b : α => decide (a = b))
    (fun _ _ => decide_eq_true_iff) l
  exact ⟨h₁ x, fun h => let ⟨_, hy, e⟩ := h₂ x h; (show _ = x from e) ▸ hy⟩

/-- `overlayL` constructs all and only the overlay conjunctions, prunes each in isolation, and assigns unit markers according to `overlayMark`. -/
theorem overlayL_correct {Γ : CtxB A} {cs : List (Cell A)} (h : Merged Γ.toCtx cs) {fs : List (DNFL A)}
    (hfs : ∀ N, TermU Γ.toCtx (cellsU cs) (toFormula (cs.map (·.lits))) N ↔ ∃ P, P ∈ fs ∧ toFormula P = N)
    (hv : ¬ Vacuous Γ.toCtx (toDNF (cs.map (·.lits)))) :
    EachCase Γ.toCtx (OverlayU Γ.toCtx (cellsU cs) (toFormula (cs.map (·.lits))))
      (overlayMark Γ.toCtx (cellsU cs) (toFormula (cs.map (·.lits))))
      (cellsD (overlayL Γ cs fs)) (cellsU (overlayL Γ cs fs)) ∧
    ∀ x, x ∈ overlayL Γ cs fs → Possible Γ.toCtx (toCase x.lits) ∧ NamesOK Γ.toCtx x := by
  let D : Formula A := toFormula (cs.map (·.lits))
  let U : Mark A := cellsU cs
  let T : DNF A := CasesOf (TermU Γ.toCtx U D)
  let S : List (Cell A) := dedupBy (fun a b => sameCase a.lits b.lits) (fs.flatMap fun P => P.map (relabel cs))
  -- `S` lists each case appearing in any co-description term exactly once
  obtain ⟨S₁, S₂, S₃⟩ := dedupBy_spec (k := fun c : Cell A => toCase c.lits)
    (same := fun a b => sameCase a.lits b.lits) (fun _ _ => sameCase_iff)
    (fs.flatMap fun P => P.map (relabel cs))
  have memS : ∀ x, x ∈ S → toCase x.lits ∈ T ∧ (x.unit = true ↔ U (toCase x.lits)) := fun x hx => by
    obtain ⟨P, hP, hx⟩ := List.mem_flatMap.mp (S₁ x hx)
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    have hT := (hfs _).mpr ⟨P, hP, rfl⟩
    obtain ⟨e, hu, _⟩ := relabel_spec h hT hs
    rw [e]; exact ⟨⟨_, hT, s, hs, rfl⟩, hu⟩
  have allS : ∀ c, c ∈ T → ∃ x, x ∈ S ∧ toCase x.lits = c := by
    rintro c ⟨M, hM, hc⟩
    obtain ⟨P, hP, rfl⟩ := (hfs M).mp hM
    obtain ⟨s, hs, rfl⟩ := hc
    obtain ⟨y, hy, e⟩ := S₂ _ (List.mem_flatMap.mpr ⟨P, hP, List.mem_map.mpr ⟨s, hs, rfl⟩⟩)
    exact ⟨y, hy, e.trans (relabel_spec h hM hs).1⟩
  -- `E v` lists `D(v)`
  let E : Val A → List (Cell A) := fun v => S.filter fun c => evalC v c.lits
  have memE : ∀ v c, c ∈ CasesAt T v ↔ ∃ x, x ∈ E v ∧ toCase x.lits = c := fun v c => by
    constructor
    · rintro ⟨hc, hcv⟩
      obtain ⟨x, hx, rfl⟩ := allS c hc
      exact ⟨x, List.mem_filter.mpr ⟨hx, evalC_iff.mpr hcv⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx, hxv⟩ := List.mem_filter.mp hx
      exact ⟨(memS x hx).1, evalC_iff.mp hxv⟩
  have subE : ∀ v w, ((E v).all fun c => decide (c ∈ E w)) = true ↔
      ∀ c, c ∈ CasesAt T v → c ∈ CasesAt T w := fun v w => by
    simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h c hc
      obtain ⟨x, hx, e⟩ := (memE v c).mp hc
      exact (memE w c).mpr ⟨x, h x hx, e⟩
    · intro h x hx
      obtain ⟨y, hy, e⟩ := (memE w _).mp (h _ ((memE v _).mpr ⟨x, hx, rfl⟩))
      exact eq_of_key S₃ (List.mem_filter.mp hy).1 (List.mem_filter.mp hx).1 e ▸ hy
  let Ds : List (List (Cell A)) :=
    ((vals A).filter fun v => Γ v && evalD v (cs.map (·.lits))).map E
  have memDs : ∀ F, F ∈ Ds ↔ ∃ v, Γ.toCtx v ∧ D.1.holds v ∧ F = E v := fun F => by
    simp only [Ds, List.mem_map, List.mem_filter, Bool.and_eq_true, evalD_iff]
    exact ⟨fun ⟨v, ⟨_, h₁, h₂⟩, e⟩ => ⟨v, h₁, h₂, e.symm⟩, fun ⟨v, h₁, h₂, e⟩ => ⟨v, ⟨mem_vals v, h₁, h₂⟩, e.symm⟩⟩
  let mins : List (List (Cell A)) := dedupBy (fun a b => decide (a = b)) <|
    Ds.filter fun F => Ds.all fun F' => !(F'.all fun c => decide (c ∈ F)) || F.all fun c => decide (c ∈ F')
  have memMins : ∀ F, F ∈ mins ↔ ∃ v, MinimalAt Γ.toCtx D.1 T v ∧ F = E v := fun F => by
    rw [mem_dedup_eq, List.mem_filter, memDs]
    constructor
    · rintro ⟨⟨v, h₁, h₂, rfl⟩, hall⟩
      refine ⟨v, ⟨h₁, h₂, fun w hw hwD hsub => ?_⟩, rfl⟩
      have := List.all_eq_true.mp hall _ ((memDs _).mpr ⟨w, hw, hwD, rfl⟩)
      rw [Bool.or_eq_true, Bool.not_eq_true'] at this
      rcases this with h | h
      · rw [(subE w v).mpr hsub] at h; cases h
      · exact (subE v w).mp h
    · rintro ⟨v, hm, rfl⟩
      refine ⟨⟨v, hm.ctx, hm.sat, rfl⟩, List.all_eq_true.mpr fun F' hF' => ?_⟩
      obtain ⟨w, hw, hwD, rfl⟩ := (memDs _).mp hF'
      rw [Bool.or_eq_true, Bool.not_eq_true']
      by_cases hs : ((E w).all fun c => decide (c ∈ E v)) = true
      · exact .inr ((subE v w).mpr (hm.least w hw hwD ((subE w v).mp hs)))
      · exact .inl (by simpa using hs)
  -- Overlay conjunction
  let g : List (Cell A) → CaseL A := fun F => dedupBy (fun a b => decide (a = b)) (F.flatMap (·.lits))
  have hg : ∀ v, toCase (g (E v)) = conjAll (CasesAt T v) := fun v => Case.ext fun l => by
    show l ∈ g (E v) ↔ ∃ c, c ∈ CasesAt T v ∧ l ∈ c
    rw [mem_dedup_eq, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, hl⟩; exact ⟨_, (memE v _).mpr ⟨x, hx, rfl⟩, hl⟩
    · rintro ⟨c, hc, hl⟩
      obtain ⟨x, hx, rfl⟩ := (memE v c).mp hc
      exact ⟨x, hx, hl⟩
  let out : List (Cell A) → Cell A := fun F =>
    trimCell Γ (g F) (F.any fun c => c.unit || !equivB Γ [c.lits] [g F])
  have hout : overlayL Γ cs fs = mins.map out := rfl
  have poss : ∀ v, MinimalAt Γ.toCtx D.1 T v → Possible Γ.toCtx (toCase (g (E v))) := fun v hm => by
    rw [hg]; exact ⟨v, hm.ctx, conjAll_holds.mpr fun _ hc => hc.2⟩
  have nonvac : ∀ v, MinimalAt Γ.toCtx D.1 T v → ¬ Vacuous Γ.toCtx (only (toCase (g (E v)))) := fun v hm => by
    rw [hg]; exact overlay_case_not_vacuous (D := D) hv ⟨v, hm, rfl⟩
  have hunit : ∀ v, (out (E v)).unit = true ↔
      ∃ c, c ∈ CasesAt T v ∧ (U c ∨ ¬ GEquiv Γ.toCtx (only c) (only (conjAll (CasesAt T v)))) := fun v => by
    show ((E v).any fun c => c.unit || !equivB Γ [c.lits] [g (E v)]) = true ↔ _
    simp only [List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne, equivB_iff,
      toDNF_single, hg]
    constructor
    · rintro ⟨x, hx, hxu⟩
      exact ⟨_, (memE v _).mpr ⟨x, hx, rfl⟩, hxu.imp_left (memS x (List.mem_filter.mp hx).1).2.mp⟩
    · rintro ⟨c, hc, hcu⟩
      obtain ⟨x, hx, rfl⟩ := (memE v c).mp hc
      exact ⟨x, hx, hcu.imp_left (memS x (List.mem_filter.mp hx).1).2.mpr⟩
  rw [hout]
  refine ⟨(eachCase_iff fun c hc => (overlayU_finite Γ.toCtx U D).case hc).mpr ⟨fun d => ?_, fun d => ?_⟩, ?_⟩
  · constructor
    · rintro ⟨_, hx, rfl⟩
      obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, hm, rfl⟩ := (memMins F).mp hF
      exact ⟨_, ⟨v, hm, rfl⟩, by rw [← hg]; exact nonvac v hm, by rw [← hg]; exact (trimCell_spec _ (poss v hm)).1⟩
    · rintro ⟨_, ⟨v, hm, rfl⟩, _, rfl⟩
      refine ⟨_, List.mem_map.mpr ⟨_, (memMins _).mpr ⟨v, hm, rfl⟩, rfl⟩, ?_⟩
      rw [(trimCell_spec _ (poss v hm)).1, hg]
  · constructor
    · rintro ⟨_, hx, hxu, rfl⟩
      obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, hm, rfl⟩ := (memMins F).mp hF
      exact ⟨_, ⟨v, hm, rfl⟩, by rw [← hg]; exact nonvac v hm, ⟨v, hm, rfl, (hunit v).mp hxu⟩,
        by rw [← hg]; exact (trimCell_spec _ (poss v hm)).1⟩
    · rintro ⟨_, _, _, ⟨v, hm, rfl, hu⟩, rfl⟩
      refine ⟨_, List.mem_map.mpr ⟨_, (memMins _).mpr ⟨v, hm, rfl⟩, rfl⟩, (hunit v).mpr hu, ?_⟩
      rw [(trimCell_spec _ (poss v hm)).1, hg]
  · intro x hx
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hm, rfl⟩ := (memMins F).mp hF
    obtain ⟨e, hn⟩ := trimCell_spec ((E v).any fun c => c.unit || !equivB Γ [c.lits] [g (E v)]) (poss v hm)
    exact ⟨e ▸ possible_trim (toCase_finite _) (poss v hm), hn⟩

/-! ### F1–F5 -/

/-- Reads an optional cell list as a list of cells (`none` = `∅` = empty list). -/
def cellsOf : Option (List (Cell A)) → List (Cell A) := fun o => o.getD []

theorem wholeStage_correct {Γ : CtxB A} {cs : List (Cell A)}
    (h : ∀ x, x ∈ cs → Possible Γ.toCtx (toCase x.lits) ∧ NamesOK Γ.toCtx x) (D : Formula A)
    (hD : D.1 = cellsD cs) :
    ((Vacuous Γ.toCtx D.1 ∧ cellsOf (wholeStage Γ cs) = []) ∨
      (¬ Vacuous Γ.toCtx D.1 ∧ Whole Γ.toCtx D (cellsU cs) (cellsD (cellsOf (wholeStage Γ cs)))
        (cellsU (cellsOf (wholeStage Γ cs))))) ∧
    ∀ x, x ∈ cellsOf (wholeStage Γ cs) → Possible Γ.toCtx (toCase x.lits) ∧ NamesOK Γ.toCtx x := by
  obtain ⟨eD, eU, hm⟩ := mergeCells_spec h
  -- After per-disjunct pruning, no cases inconsistent with Γ remain
  have hf : (mergeCells cs).filter (fun c => !voidB Γ c.lits) = mergeCells cs :=
    List.filter_eq_self.mpr fun x hx => by
      rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, voidB_iff]
      exact fun hn => hn (hm.ok x hx).1
  generalize hms : mergeCells cs = ms at *
  rw [← eU]
  obtain rfl : D = toFormula (ms.map (·.lits)) := Subtype.ext (by rw [hD, ← eD]; exact (toDNF_lits ms).symm)
  have hvac : (ms.isEmpty || idleB Γ (ms.map (·.lits))) = true ↔
      Vacuous Γ.toCtx (toDNF (ms.map (·.lits))) := by
    rw [Bool.or_eq_true, idleB_iff, or_comm]
    refine or_congr_right ⟨fun he v _ => ?_, fun hn => ?_⟩
    · rw [List.isEmpty_iff.mp he]; rintro ⟨_, ⟨_, h, _⟩, _⟩; cases h
    · cases hc : ms with
      | nil => rfl
      | cons x l =>
        obtain ⟨v, hv, hxv⟩ := (hm.ok x (hc ▸ .head _)).1
        exact absurd ⟨_, ⟨x.lits, List.mem_map.mpr ⟨x, hc ▸ .head _, rfl⟩, rfl⟩, hxv⟩ (hn v hv)
  unfold wholeStage
  simp only [hms, hf]
  by_cases hv : (ms.isEmpty || idleB Γ (ms.map (·.lits))) = true
  · rw [ite_eq_left hv]
    exact ⟨.inl ⟨hvac.mp hv, rfl⟩, fun _ hx => (nomatch hx)⟩
  rw [ite_eq_right hv]
  have hv' := fun h' => hv (hvac.mpr h')
  let L : DNFL A := ms.map (·.lits)
  let u : CaseL A → Bool := fun l => ms.any fun c => c.unit && sameCase c.lits l
  have hu : Marks u (cellsU ms) := fun l => by
    simp only [u, List.any_eq_true, Bool.and_eq_true, sameCase_iff, cellsU]
    exact exists_congr fun d => and_congr_right fun _ => and_congr_right fun _ => eq_comm
  have hL : NodupCases L := List.pairwise_map.mpr hm.nodup
  obtain ⟨F₁, F₂, F₃⟩ := dedupBy_spec (k := toDNF) (same := sameDNF) (fun _ _ => sameDNF_iff)
    (forms Γ u L)
  have hfs : ∀ N, TermU Γ.toCtx (cellsU ms) (toFormula L) N ↔
      ∃ P, P ∈ dedupBy sameDNF (forms Γ u L) ∧ toFormula P = N := fun N => by
    rw [forms_correctU hu hL]
    constructor
    · rintro ⟨P, hP, rfl⟩; obtain ⟨Q, hQ, e⟩ := F₂ P hP; exact ⟨Q, hQ, Subtype.ext e⟩
    · rintro ⟨P, hP, rfl⟩; exact ⟨P, F₁ P hP, rfl⟩
  obtain ⟨H, hp, hh⟩ := PruningFrame.exists_halted (𝔽 := unitFrame Γ.toCtx (cellsU ms)) (toFormula L)
  -- A singleton list means no co-description; two or more means co-description
  have hno : ∀ P, dedupBy sameDNF (forms Γ u L) = [P] →
      ¬ PruningFrame.CoDescribed (𝔽 := unitFrame Γ.toCtx (cellsU ms)) (toFormula L) := by
    rintro P e ⟨M₁, M₂, h₁, h₂, hne⟩
    have : ∀ M, TermU Γ.toCtx (cellsU ms) (toFormula L) M → M = toFormula P := fun M hM => by
      obtain ⟨Q, hQ, rfl⟩ := (hfs M).mp hM
      rw [e] at hQ; cases List.mem_singleton.mp hQ; rfl
    exact hne ((this M₁ h₁).trans (this M₂ h₂).symm)
  have hyes : (∀ P, dedupBy sameDNF (forms Γ u L) ≠ [P]) →
      PruningFrame.CoDescribed (𝔽 := unitFrame Γ.toCtx (cellsU ms)) (toFormula L) := fun hn => by
    obtain ⟨M, hM⟩ := PruningFrame.exists_minimal (𝔽 := unitFrame Γ.toCtx (cellsU ms)) (toFormula L)
    obtain ⟨P, hP, _⟩ := (hfs M).mp hM
    match e : dedupBy sameDNF (forms Γ u L) with
    | [] => rw [e] at hP; cases hP
    | [P] => exact absurd e (hn P)
    | P :: Q :: l =>
      rw [e] at F₃
      refine ⟨_, _, (hfs _).mpr ⟨P, e ▸ .head _, rfl⟩, (hfs _).mpr ⟨Q, e ▸ .tail _ (.head _), rfl⟩, fun hPQ => ?_⟩
      exact (List.pairwise_cons.mp F₃).1 Q (.head _) (congrArg Subtype.val hPQ)
  split
  · -- Without co-description
    next P e =>
    have hco := hno P e
    have hP : TermU Γ.toCtx (cellsU ms) (toFormula L) (toFormula P) :=
      (hfs _).mpr ⟨P, (show dedupBy sameDNF (forms Γ u L) = [P] from e) ▸ .head _, rfl⟩
    obtain rfl := PruningFrame.halted_eq_minimal hco hp hh hP
    refine ⟨.inr ⟨hv', _, hp, hh, .inl ⟨fun h' => hco (hp.coDescribed_iff.mpr h'), ?_, fun d => ?_⟩⟩, ?_⟩
    · refine DNF.ext fun d => ⟨?_, ?_⟩
      · rintro ⟨_, hx, rfl⟩
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        exact ⟨s, hs, (relabel_spec hm hP hs).1⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, (relabel_spec hm hP hs).1.symm⟩
    · constructor
      · rintro ⟨_, hx, hxu, rfl⟩
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        obtain ⟨e₁, e₂, _⟩ := relabel_spec hm hP hs
        exact ⟨⟨s, hs, e₁⟩, e₁ ▸ e₂.mp hxu⟩
      · rintro ⟨⟨s, hs, rfl⟩, hd⟩
        obtain ⟨e₁, e₂, _⟩ := relabel_spec hm hP hs
        exact ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, e₂.mpr hd, e₁.symm⟩
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e₁, _, hn⟩ := relabel_spec hm hP hs
      obtain ⟨v, hv, hsv, _⟩ := hP.irredundant.case _ ⟨s, hs, rfl⟩
      exact ⟨e₁ ▸ ⟨v, hv, hsv⟩, hn⟩
  · -- With co-description
    next hne =>
    have hco := hyes hne
    obtain ⟨hE, hN⟩ := overlayL_correct hm hfs hv'
    refine ⟨.inr ⟨hv', H, hp, hh, .inr ⟨hp.coDescribed_iff.mp hco,
      ⟨_, cellsD_finite _⟩, _, ?_, .refl _, overlay_halted (D := toFormula L) hv' hE, rfl⟩⟩, hN⟩
    rw [overlayU_path_independent hp, overlayMark_path_independent hp]
    exact hE

/-- **Correctness of per-phase computation**. -/
theorem twoStage_correct (Γ : CtxB A) (cs : List (Cell A)) :
    Phase Γ.toCtx (cellsD cs) (cellsU cs) (cellsD (cellsOf (twoStage Γ cs))) (cellsU (cellsOf (twoStage Γ cs))) ∧
    ∀ x, x ∈ cellsOf (twoStage Γ cs) → Possible Γ.toCtx (toCase x.lits) ∧ NamesOK Γ.toCtx x := by
  obtain ⟨h₁, h₂⟩ := caseStage_correct Γ cs
  let D : Formula A := ⟨cellsD (cs.filterMap (caseStage Γ)), cellsD_finite _⟩
  obtain ⟨h₃, h₄⟩ := wholeStage_correct h₂ D rfl
  refine ⟨⟨D, _, h₁, ?_⟩, h₄⟩
  rcases h₃ with ⟨hv, e⟩ | h₃
  · refine .inl ⟨hv, ?_, ?_⟩
    · rintro d ⟨x, hx, _⟩; rw [twoStage, e] at hx; cases hx
    · rintro d ⟨x, hx, _⟩; rw [twoStage, e] at hx; cases hx
  · exact .inr h₃

/-- Pruned tree `t` contains the cell pair `(a, c)`. -/
def HasPair (t : List (Branch A)) (a c : Case A) : Prop :=
  ∃ b, b ∈ t ∧ toCase b.ante.lits = a ∧ ∃ x, x ∈ b.cons ∧ toCase x.lits = c


/-- Characterisation of `analyzeCells` at the level of cell pairs. -/
theorem mem_analyzeCells {𝒜 : CtxB A} {Sig : List (RowB A)} {φ ψ : DNFL A} {b : Branch A} :
    b ∈ analyzeCells 𝒜 Sig φ ψ ↔ b.cons ≠ [] ∧ b.ante ∈ cellsOf (twoStage 𝒜 (φ.map .plain)) ∧
      b.cons = (cellsOf (twoStage (fun v => 𝒜 v && evalC v b.ante.lits) (cellsOf (twoStage 𝒜 (ψ.map .plain))))).filter
        fun c => !clashB 𝒜 Sig (b.ante.lits ++ c.lits) := by
  unfold analyzeCells
  split
  · next as bs ha hb =>
    simp only [ha, hb, cellsOf, Option.getD_some, List.mem_filter, List.mem_map, List.mem_filterMap,
      Option.map_eq_some_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    constructor
    · rintro ⟨⟨_, ⟨x, hx, cs, hcs, rfl⟩, rfl⟩, hne⟩
      exact ⟨hne, hx, by simp [hcs]⟩
    · rintro ⟨hne, hx, e⟩
      refine ⟨?_, hne⟩
      cases hcs : twoStage (fun v => 𝒜 v && evalC v b.ante.lits) bs with
      | none => rw [hcs] at e; exact absurd e hne
      | some cs => exact ⟨⟨b.ante, cs⟩, ⟨b.ante, hx, cs, hcs, rfl⟩, by rw [hcs] at e; cases b; simp_all⟩
  · next hno =>
    refine ⟨fun h => (nomatch h), fun ⟨hne, hx, e⟩ => ?_⟩
    cases ha : twoStage 𝒜 (φ.map .plain) with
    | none => rw [ha] at hx; cases hx
    | some as => cases hb : twoStage 𝒜 (ψ.map .plain) with
      | none => rw [hb] at e; exact absurd e hne
      | some bs => exact absurd hb (hno as bs ha)

omit [DecidableEq A] [Atoms A] in
theorem cellsD_plain (L : DNFL A) : cellsD (L.map .plain) = toDNF L := by
  rw [← toDNF_lits, List.map_map]; exact congrArg toDNF (List.map_id L)

omit [DecidableEq A] [Atoms A] in
theorem cellsU_plain (L : DNFL A) : cellsU (L.map .plain) = noUnits := by
  refine funext fun d => propext ⟨?_, False.elim⟩
  rintro ⟨_, hx, hu, _⟩
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
  cases hu

/-- **Correctness of `analyze`**: the computed output agrees with the abstract procedure F1–F5 (`Run`). -/
theorem analyze_correct (𝒜 : CtxB A) (Sig : List (RowB A)) (φ ψ : DNFL A) :
    Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) (HasPair (analyzeCells 𝒜 Sig φ ψ)) := by
  let as := cellsOf (twoStage 𝒜 (φ.map .plain))
  let bs := cellsOf (twoStage 𝒜 (ψ.map .plain))
  let ctx (l : CaseL A) : CtxB A := fun v => 𝒜 v && evalC v l
  let cs (l : CaseL A) : List (Cell A) := cellsOf (twoStage (ctx l) bs)
  have hctx : ∀ l l' : CaseL A, toCase l = toCase l' → ctx l = ctx l' := fun l l' e =>
    funext fun v => congrArg (𝒜 v && ·) (Bool.eq_iff_iff.mpr (by rw [evalC_iff, evalC_iff, e]))
  have ha := (twoStage_correct 𝒜 (φ.map .plain)).1
  have hb := (twoStage_correct 𝒜 (ψ.map .plain)).1
  rw [cellsD_plain, cellsU_plain] at ha hb
  refine ⟨cellsD as, cellsD bs, cellsU as, cellsU bs,
    fun a d => ∃ x, x ∈ as ∧ toCase x.lits = a ∧ d ∈ cellsD (cs x.lits),
    fun a d => ∃ x, x ∈ as ∧ toCase x.lits = a ∧ cellsU (cs x.lits) d, ha, hb, ?_, fun a c => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h := (twoStage_correct (ctx x.lits) bs).1
    have e : (ctx x.lits).toCtx = fun v => 𝒜.toCtx v ∧ (toCase x.lits).holds v := funext fun v => by
      simp only [ctx, CtxB.toCtx, Bool.and_eq_true, evalC_iff]
    rw [e] at h
    refine cast (congrArg (Phase _ _ _ · _) ?_) (cast (congrArg (Phase _ _ _ _ ·) ?_) h)
    · refine DNF.ext fun d => ⟨fun h => ⟨x, hx, rfl, h⟩, ?_⟩
      rintro ⟨y, _, e, h⟩; simp only [cs, hctx _ _ e] at h; exact h
    · refine funext fun d => propext ⟨fun h => ⟨x, hx, rfl, h⟩, ?_⟩
      rintro ⟨y, _, e, h⟩; simp only [cs, hctx _ _ e] at h; exact h
  · have happ : ∀ l l' : CaseL A, (fun x => x ∈ toCase l ∨ x ∈ toCase l' : Case A) = toCase (l ++ l') :=
      fun l l' => Case.ext fun x => (List.mem_append (a := x) (s := l) (t := l')).symm
    constructor
    · rintro ⟨b, hb, rfl, y, hy, rfl⟩
      obtain ⟨_, hx, e⟩ := mem_analyzeCells.mp hb
      rw [e] at hy
      obtain ⟨hy, hcl⟩ := List.mem_filter.mp hy
      rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, clashB_iff, ← happ] at hcl
      exact ⟨⟨_, hx, rfl⟩, ⟨_, hx, rfl, y, hy, rfl⟩, hcl⟩
    · rintro ⟨_, ⟨x, hx, rfl, y, hy, rfl⟩, hcl⟩
      have hy' : y ∈ (cs x.lits).filter fun c => !clashB 𝒜 Sig (x.lits ++ c.lits) :=
        List.mem_filter.mpr ⟨hy, by rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, clashB_iff, ← happ]; exact hcl⟩
      exact ⟨⟨x, _⟩, mem_analyzeCells.mpr ⟨List.ne_nil_of_mem hy', hx, rfl⟩, rfl, y, hy', rfl⟩

/-- From computation to theorem: any `Run` agrees with `analyzeCells`. -/
theorem Run.iff_analyze {𝒜 : CtxB A} {Sig : List (RowB A)} {φ ψ : DNFL A} {V : Case A → Case A → Prop}
    (h : Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V) (a c : Case A) :
    V a c ↔ HasPair (analyzeCells 𝒜 Sig φ ψ) a c := by
  rw [run_unique (toDNF_finite _) (toDNF_finite _) h (analyze_correct 𝒜 Sig φ ψ)]

omit [DecidableEq A] [Atoms A] in
theorem hasPair_single {x y : Cell A} {a c : Case A} :
    HasPair [⟨x, [y]⟩] a c ↔ a = toCase x.lits ∧ c = toCase y.lits := by
  constructor
  · rintro ⟨_, hb, rfl, _, hx, rfl⟩
    cases List.mem_singleton.mp hb; cases List.mem_singleton.mp hx; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨_, .head _, rfl, _, .head _, rfl⟩

/-- If the computed output consists of a single antecedent cell `l` paired with a single consequent cell `m`, then regardless of execution order the sole surviving cell pair is `(toCase l, toCase m)`. -/
theorem Run.one_pair {𝒜 : CtxB A} {Sig : List (RowB A)} {φ ψ : DNFL A} {V : Case A → Case A → Prop} {l m : CaseL A}
    (h : Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF φ) (toDNF ψ) V)
    (e : (analyzeCells 𝒜 Sig φ ψ).map (fun b => (b.ante.lits, b.cons.map (·.lits))) = [(l, [m])]) (a c : Case A) :
    V a c ↔ a = toCase l ∧ c = toCase m := by
  obtain ⟨⟨x, ys⟩, hb, e'⟩ := List.map_eq_singleton_iff.mp e
  obtain ⟨hx, hys⟩ := Prod.mk.inj e'
  obtain ⟨y, hy, hm⟩ := List.map_eq_singleton_iff.mp hys
  cases hy
  rw [h.iff_analyze, hb, ← hx, ← hm]
  exact hasPair_single

/-- The names attached to each cell by `analyzeCells` are accurate (multiple names are joined by `△`). -/
theorem analyze_names {𝒜 : CtxB A} {Sig : List (RowB A)} {φ ψ : DNFL A} {b : Branch A}
    (hb : b ∈ analyzeCells 𝒜 Sig φ ψ) :
    NamesOK 𝒜.toCtx b.ante ∧
      ∀ x, x ∈ b.cons → NamesOK (fun v => 𝒜.toCtx v ∧ (toCase b.ante.lits).holds v) x := by
  obtain ⟨_, ha, e⟩ := mem_analyzeCells.mp hb
  refine ⟨((twoStage_correct 𝒜 _).2 _ ha).2, fun x hx => ?_⟩
  rw [e] at hx
  have h := ((twoStage_correct _ _).2 _ (List.mem_filter.mp hx).1).2
  have e' : (CtxB.toCtx fun v => 𝒜 v && evalC v b.ante.lits) =
      fun v => 𝒜.toCtx v ∧ (toCase b.ante.lits).holds v := funext fun v => by
    simp only [CtxB.toCtx, Bool.and_eq_true, evalC_iff]
  exact e' ▸ h

omit [Atoms A] in
/-- **Order independence of computation**: reordering or duplicating disjuncts/literals (`hφ`, `hψ`)
or reordering the atomic predicate list (`i₁`, `i₂`) leaves the surviving cell pairs unchanged. -/
theorem analyze_order_free (i₁ i₂ : Atoms A) (𝒜 : CtxB A) (Sig : List (RowB A)) {φ φ' ψ ψ' : DNFL A}
    (hφ : toDNF φ = toDNF φ') (hψ : toDNF ψ = toDNF ψ') :
    HasPair (@analyzeCells A _ i₁ 𝒜 Sig φ ψ) = HasPair (@analyzeCells A _ i₂ 𝒜 Sig φ' ψ') := by
  have h₂ := @analyze_correct A _ i₂ 𝒜 Sig φ' ψ'
  rw [← hφ, ← hψ] at h₂
  exact run_unique (toDNF_finite _) (toDNF_finite _) (@analyze_correct A _ i₁ 𝒜 Sig φ ψ) h₂

end Calculation
end Grue
