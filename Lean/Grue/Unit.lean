import Grue.Overlay
/-!
# Part 2(e): Units (§3.3.4 end, §3.4)

An overlay conjunction strictly narrower than one of the original cases is called a **unit**.
In subsequent pruning phases, a unit is treated as an indivisible symbol: it may be deleted
wholesale, but no proper part of it may be deleted.

For example, given `d ∨ a ∨ (b ∧ c)` where `a` and `b ∧ c` agree whenever `¬d`, and `a → c`,
conjunctive overlay yields `d ∨ (a ∧ b)`. Since `a ∧ b` is strictly narrower than `a`, it is a
unit; subsequent pruning may not widen it back to `a`, because the distinction marked by `b`
was drawn by one of the descriptions in the formula under analysis (see `unit_appears` and
`unit_meets_ordinary_case` in Part 6).

Here we prove:

* termination, soundness, completeness, and uniqueness of pruning continue to hold with units
  (`unit_pruning`);
* conjunctive overlay remains Γ-equivalent to the formula under analysis and path-independent
  with units (`overlayU_equiv`, `overlayU_path_independent`);
* pruning a single case in isolation halts at the same formula regardless of pruning order,
  even under co-description (`single_halts`);
* nothing further can be deleted after conjunctive overlay, so overlay never repeats
  (`overlay_is_final`);
* failing to treat overlay conjunctions as symbols restores all original co-description terms
  (`terms_return_if_split`), and splitting an overlay conjunction necessarily abandons something
  asserted by one of the co-description terms (`splitting_gives_up`).
-/

namespace Grue
variable {A : Type}

/-! ## Unit-preserving pruning -/

/-- Unit marker: `U c` means that case `c` is a unit. -/
abbrev Mark (A : Type) := Case A → Prop

/-- Empty unit marker (no units). -/
abbrev noUnits : Mark A := fun _ => False

/-- Unit-preserving deletion: any case may be deleted wholesale, but no proper part of a unit may be deleted. -/
def DeletesEqU (U : Mark A) (P S : DNF A) : Prop :=
  ∃ f : Case A → Option (Case A),
    (∀ c d, f c = some d → d ⊆ c ∧ (U c → d = c)) ∧ (∀ d, d ∈ P ↔ ∃ c, c ∈ S ∧ f c = some d)

theorem DeletesEqU.plain {U : Mark A} {P S : DNF A} : DeletesEqU U P S → DeletesEq P S :=
  fun ⟨f, hf, hP⟩ => ⟨f, fun c d e => (hf c d e).1, hP⟩

/-- With no units, unit-preserving deletion coincides with ordinary deletion. -/
theorem deletesEqU_noUnits {P S : DNF A} : DeletesEqU noUnits P S ↔ DeletesEq P S :=
  ⟨DeletesEqU.plain, fun ⟨f, hf, hP⟩ => ⟨f, fun c d e => ⟨hf c d e, False.elim⟩, hP⟩⟩

theorem DeletesEqU.trans {U : Mark A} {P Q S : DNF A} :
    DeletesEqU U P Q → DeletesEqU U Q S → DeletesEqU U P S := by
  rintro ⟨f, hf, hP⟩ ⟨g, hg, hQ⟩
  refine ⟨fun c => (g c).bind f, ?_, ?_⟩
  · intro c d h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨e, he, hd⟩ := h
    refine ⟨fun l hl => (hg c e he).1 l ((hf e d hd).1 l hl), fun hU => ?_⟩
    obtain rfl := (hg c e he).2 hU
    exact (hf e d hd).2 hU
  · intro d
    constructor
    · intro hd
      obtain ⟨e, he, hed⟩ := (hP d).mp hd
      obtain ⟨c, hc, hce⟩ := (hQ e).mp he
      exact ⟨c, hc, by simp [hce, hed]⟩
    · rintro ⟨c, hc, h⟩
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨e, he, hed⟩ := h
      exact (hP d).mpr ⟨e, (hQ e).mpr ⟨c, hc, he⟩, hed⟩

/-- Pruning frame in the presence of units; differs from `dnfFrame` only in the deletion relation. -/
def unitFrame (Γ : Ctx A) (U : Mark A) : PruningFrame where
  F := Formula A
  del P S := DeletesEqU U P.1 S.1 ∧ P.1 ≠ S.1
  del_trans {_ _ S} h₁ h₂ :=
    ⟨h₁.1.trans h₂.1, fun e => h₂.2 (DeletesEq.antisymm S.2 h₂.1.plain (e ▸ h₁.1.plain))⟩
  del_wf := Subrelation.wf (fun h => ⟨h.1.plain, h.2⟩) deletes_wf
  eqv P S := GEquiv Γ P.1 S.1
  eqv_refl S := GEquiv.refl Γ S.1
  eqv_symm h := h.symm
  eqv_trans h₁ h₂ := h₁.trans h₂

/-- **All metatheorems of §3.4 hold with units** (in order: termination, soundness,
completeness, uniqueness). The general proofs in Part 2(a) require only transitivity and
well-foundedness of deletion, both of which unit-preserving deletion satisfies. -/
theorem unit_pruning (Γ : Ctx A) (U : Mark A) :
    (∀ S : Formula A, ∃ H, PruningFrame.Prunes (𝔽 := unitFrame Γ U) S H ∧
      PruningFrame.Halted (𝔽 := unitFrame Γ U) H) ∧
    (∀ S H M : Formula A, PruningFrame.Prunes (𝔽 := unitFrame Γ U) S H →
      PruningFrame.DeletionMinimal (𝔽 := unitFrame Γ U) S M →
      GEquiv Γ H.1 S.1 ∧ PruningFrame.Below (𝔽 := unitFrame Γ U) M H) ∧
    (∀ H P : Formula A, PruningFrame.Halted (𝔽 := unitFrame Γ U) H →
      (unitFrame Γ U).del P H → GEquiv Γ P.1 H.1 →
      ∃ M, PruningFrame.DeletionMinimal (𝔽 := unitFrame Γ U) H M ∧ ¬ (unitFrame Γ U).del M P) ∧
    (∀ S H₁ H₂ : Formula A, ¬ PruningFrame.CoDescribed (𝔽 := unitFrame Γ U) S →
      PruningFrame.Prunes (𝔽 := unitFrame Γ U) S H₁ → PruningFrame.Halted (𝔽 := unitFrame Γ U) H₁ →
      PruningFrame.Prunes (𝔽 := unitFrame Γ U) S H₂ → PruningFrame.Halted (𝔽 := unitFrame Γ U) H₂ →
      H₁ = H₂) :=
  ⟨PruningFrame.exists_halted (𝔽 := unitFrame Γ U),
   fun _ _ _ h hM => ⟨PruningFrame.sound h, PruningFrame.sound_only_hollow h hM⟩,
   fun _ _ => PruningFrame.complete (𝔽 := unitFrame Γ U),
   fun _ _ _ => PruningFrame.confluent (𝔽 := unitFrame Γ U)⟩

/-! ## Conjunctive overlay with units -/

/-- Co-description terms in the presence of units (co-description is judged accordingly, §3.3.4). -/
abbrev TermU (Γ : Ctx A) (U : Mark A) (D M : Formula A) : Prop :=
  PruningFrame.DeletionMinimal (𝔽 := unitFrame Γ U) D M

theorem termU_noUnits {Γ : Ctx A} {D M : Formula A} : TermU Γ noUnits D M ↔ Term Γ D M := by
  have h : ∀ P S : Formula A, (unitFrame Γ noUnits).del P S ↔ (dnfFrame Γ).del P S := fun _ _ =>
    and_congr_left' deletesEqU_noUnits
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁.imp id (h _ _).mp, h₂, fun N hN => h₃ N ((h _ _).mpr hN)⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨h₁.imp id (h _ _).mpr, h₂, fun N hN => h₃ N ((h _ _).mp hN)⟩⟩

theorem termU_areTerms (Γ : Ctx A) (U : Mark A) (D : Formula A) : AreTerms Γ D.1 (TermU Γ U D) where
  nonempty := PruningFrame.exists_minimal (𝔽 := unitFrame Γ U) D
  eqv _ h := h.eqv
  finite := covers_of_sub D.2 fun c ⟨M, hM, hc⟩ => by
    rcases hM.below with e | h
    · exact ⟨c, e ▸ hc, fun _ h => h⟩
    · exact h.1.plain.sub hc

/-- Conjunctive overlay in the presence of units. -/
def OverlayU (Γ : Ctx A) (U : Mark A) (D : Formula A) : DNF A := OverlayOf Γ D.1 (TermU Γ U D)

/-- With no units, coincides with the ordinary conjunctive overlay. -/
theorem overlayU_noUnits (Γ : Ctx A) (D : Formula A) : OverlayU Γ noUnits D = Overlay Γ D :=
  overlayOf_congr (GEquiv.refl _ _) fun _ => termU_noUnits

/-- Conjunctive overlay remains lossless (Γ-equivalent) in the presence of units. -/
theorem overlayU_equiv (Γ : Ctx A) (U : Mark A) (D : Formula A) : GEquiv Γ (OverlayU Γ U D) D.1 :=
  (termU_areTerms Γ U D).overlay_equiv

/-- Conjunctive overlay remains path-independent in the presence of units. -/
theorem overlayU_path_independent {Γ : Ctx A} {U : Mark A} {D H : Formula A}
    (h : PruningFrame.Prunes (𝔽 := unitFrame Γ U) D H) : OverlayU Γ U H = OverlayU Γ U D :=
  overlayOf_congr (PruningFrame.sound h) fun _ => h.minimal_iff.symm

/-! ## Criterion for deletion-minimality with units -/

/-- Witness of irredundancy with units; literals inside a unit cannot be dropped and are not tested. -/
structure IrredundantU (Γ : Ctx A) (U : Mark A) (D : DNF A) : Prop where
  case : ∀ c, c ∈ D → ∃ v, Γ v ∧ c.holds v ∧ ∀ c', c' ∈ D → c'.holds v → c' = c
  lit : ∀ c, c ∈ D → ¬ U c → ∀ l, l ∈ c → ∃ v, Γ v ∧ (c.drop l).holds v ∧ ¬ D.holds v

/-- If a formula is irredundant with units, any unit-preserving strict deletion breaks Γ-equivalence. -/
theorem IrredundantU.eq_of_equiv {Γ : Ctx A} {U : Mark A} {D P : DNF A} (h : IrredundantU Γ U D)
    (hd : DeletesEqU U P D) (he : GEquiv Γ P D) : P = D := by
  obtain ⟨f, hf, hP⟩ := hd
  have sub : ∀ d, d ∈ P → d ∈ D := fun d hdP => by
    obtain ⟨c, hc, e⟩ := (hP d).mp hdP
    obtain ⟨hdc, hU⟩ := hf c d e
    by_cases hUc : U c
    · exact hU hUc ▸ hc
    · have : d = c := Case.Subset.antisymm hdc fun l hl => Classical.byContradiction fun hn => by
        obtain ⟨v, hv, hcv, hDv⟩ := h.lit c hc hUc l hl
        exact hDv ((he v hv).mp ⟨d, hdP, fun x hx => hcv x ⟨hdc x hx, fun e => hn (e ▸ hx)⟩⟩)
      exact this ▸ hc
  refine DNF.ext fun c => ⟨sub c, fun hc => ?_⟩
  obtain ⟨v, hv, hcv, hu⟩ := h.case c hc
  obtain ⟨d, hdP, hdv⟩ := (he v hv).mpr ⟨c, hc, hcv⟩
  exact hu d (sub d hdP) hdv ▸ hdP

/-- Every co-description term is irredundant. -/
theorem TermU.irredundant {Γ : Ctx A} {U : Mark A} {D M : Formula A} (h : TermU Γ U D M) :
    IrredundantU Γ U M.1 := by
  classical
  have no : ∀ P : DNF A, DeletesEqU U P M.1 → P ≠ M.1 → ¬ GEquiv Γ P M.1 := fun P hP hne he =>
    h.least ⟨P, hP.plain.finite M.2⟩ ⟨hP, hne⟩ (he.trans h.eqv)
  constructor
  · intro c hc
    refine private_of_dropCase hc (no _ ⟨fun d => if d = c then none else some d, ?_, fun d => ⟨?_, ?_⟩⟩
      (DeletesOne.case hc).deletes.2)
    · intro a b hab
      dsimp only at hab
      split at hab
      · cases hab
      · cases hab; exact ⟨fun _ h => h, fun _ => rfl⟩
    · rintro ⟨hd, hne⟩; exact ⟨d, hd, by simp [hne]⟩
    · rintro ⟨a, ha, h⟩
      dsimp only at h
      split at h
      · cases h
      · next hne => cases h; exact ⟨ha, hne⟩
  · intro c hc hU l hl
    refine wider_of_dropLit hc (no _ ⟨fun d => if d = c then some (c.drop l) else some d, ?_, fun d => ⟨?_, ?_⟩⟩
      (DeletesOne.lit hc hl).deletes.2)
    · intro a b hab
      dsimp only at hab
      split at hab
      · next he => cases hab; cases he; exact ⟨c.drop_subset l, fun h => absurd h hU⟩
      · cases hab; exact ⟨fun _ h => h, fun _ => rfl⟩
    · rintro (⟨hd, hne⟩ | rfl)
      · exact ⟨d, hd, by simp [hne]⟩
      · exact ⟨c, hc, by simp⟩
    · rintro ⟨a, ha, h⟩
      dsimp only at h
      split at h
      · cases h; exact .inr rfl
      · next hne => cases h; exact .inl ⟨ha, hne⟩

/-! ## Pruning a single case in isolation -/

/-- The singleton DNF consisting solely of case `c`. -/
def only (c : Case A) : DNF A := fun d => d = c

theorem only_holds {c : Case A} {v : Val A} : (only c).holds v ↔ c.holds v :=
  ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨c, rfl, h⟩⟩

/-- A case with finitely many literals. -/
def Case.Finite (c : Case A) : Prop := ∃ l : List (Lit A), ∀ x, x ∈ c ↔ x ∈ l

theorem DNF.Finite.case {D : DNF A} (h : D.Finite) {c : Case A} (hc : c ∈ D) : c.Finite :=
  let ⟨_, hL⟩ := h; let ⟨l, _, hl⟩ := hL c hc; ⟨l, hl⟩

theorem only_finite {c : Case A} (h : c.Finite) : (only c).Finite :=
  let ⟨l, hl⟩ := h; ⟨[l], fun _ e => ⟨l, .head _, by rw [show _ = c from e]; exact hl⟩⟩

theorem Case.Finite.sub {c d : Case A} (h : c.Finite) (hd : d ⊆ c) : d.Finite := by
  classical
  obtain ⟨l, hl⟩ := h
  exact ⟨l.filter fun x => decide (x ∈ d), fun x => by
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨(hl x).mp (hd x hx), hx⟩, fun h => h.2⟩⟩

theorem only_deletesEq {c d : Case A} (h : d ⊆ c) : DeletesEq (only d) (only c) := by
  classical
  refine ⟨fun x => if x = c then some d else none, ?_, fun x => ?_⟩
  · intro x y e
    dsimp only at e
    split at e
    · next hx => cases e; cases hx; exact h
    · cases e
  · constructor
    · rintro (rfl : x = d); exact ⟨c, rfl, by simp⟩
    · rintro ⟨y, rfl, e⟩; exact (by simpa using e.symm : x = d)

theorem deletesEq_only {c : Case A} {P : DNF A} (h : DeletesEq P (only c)) :
    (∀ d, d ∉ P) ∨ ∃ d, d ⊆ c ∧ P = only d := by
  obtain ⟨f, hf, hP⟩ := h
  cases e : f c with
  | none =>
    refine .inl fun d hd => ?_
    obtain ⟨_, rfl, e'⟩ := (hP d).mp hd
    rw [e] at e'; cases e'
  | some d =>
    refine .inr ⟨d, hf c d e, DNF.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨_, rfl, e'⟩ := (hP x).mp hx
      rw [e] at e'; cases e'; rfl
    · obtain rfl : x = d := hx
      exact (hP x).mpr ⟨c, rfl, e⟩

/-- `n` is a *name* of case `c`: obtained from `c` by deleting zero or more literals,
Γ-equivalent to `c`, and deletion-minimal. When multiple names exist, the paper joins them with
`△` ("that is"). -/
structure IsName (Γ : Ctx A) (c n : Case A) : Prop where
  sub : n ⊆ c
  eqv : ∀ v, Γ v → (n.holds v ↔ c.holds v)
  least : ∀ m, m ⊆ n → (∀ v, Γ v → (m.holds v ↔ c.holds v)) → m = n

/-- Result of pruning case `c` in isolation: the union of all its names (or the unique name itself). -/
def trim (Γ : Ctx A) (c : Case A) : Case A := fun l => ∃ n, IsName Γ c n ∧ l ∈ n

/-- Names of `c` are precisely the deletion-minimal formulas of the singleton formula `{c}`. -/
theorem term_only {Γ : Ctx A} {c : Case A} {S M : Formula A} (hS : S.1 = only c)
    (hc : ∃ v, Γ v ∧ c.holds v) : Term Γ S M ↔ ∃ n, M.1 = only n ∧ IsName Γ c n := by
  obtain ⟨w, hw, hcw⟩ := hc
  constructor
  · intro hM
    have hd : DeletesEq M.1 (only c) := by
      rcases hM.below with e | h
      · rw [e, hS]; exact DeletesEq.refl _
      · rw [← hS]; exact h.1
    have he : GEquiv Γ M.1 (only c) := hS ▸ hM.eqv
    rcases deletesEq_only hd with h | ⟨n, hn, e⟩
    · obtain ⟨d, hdM, _⟩ := (he w hw).mpr (only_holds.mpr hcw)
      exact absurd hdM (h d)
    · refine ⟨n, e, hn, fun v hv => ?_, fun m hm hmc => ?_⟩
      · rw [← only_holds, ← e, he v hv, only_holds]
      · refine Classical.byContradiction fun hne => ?_
        have hmf : (only m).Finite := (only_deletesEq hm).finite (e ▸ M.2)
        refine hM.least ⟨only m, hmf⟩ ⟨e ▸ only_deletesEq hm, fun e' => hne ?_⟩ fun v hv => ?_
        · have : m ∈ only n := by rw [← e, ← e']; rfl
          exact this
        · rw [hS, only_holds, only_holds]; exact hmc v hv
  · rintro ⟨n, e, hn⟩
    refine ⟨?_, fun v hv => ?_, fun N hN he => ?_⟩
    · by_cases h : M.1 = S.1
      · exact .inl (Subtype.ext h)
      · exact .inr ⟨by rw [e, hS]; exact only_deletesEq hn.sub, h⟩
    · rw [e, hS, only_holds, only_holds]; exact hn.eqv v hv
    · have hN' : DeletesEq N.1 (only n) := e ▸ hN.1
      have he' : GEquiv Γ N.1 (only c) := hS ▸ he
      rcases deletesEq_only hN' with h | ⟨m, hm, e'⟩
      · obtain ⟨d, hdN, _⟩ := (he' w hw).mpr (only_holds.mpr hcw)
        exact h d hdN
      · refine hN.2 ?_
        rw [e, e', hn.least m hm fun v hv => ?_]
        rw [← only_holds, ← e', he' v hv, only_holds]

theorem exists_name {Γ : Ctx A} {c : Case A} (hf : c.Finite) (hc : ∃ v, Γ v ∧ c.holds v) :
    ∃ n, IsName Γ c n := by
  obtain ⟨M, hM⟩ := PruningFrame.exists_minimal (𝔽 := dnfFrame Γ) ⟨only c, only_finite hf⟩
  obtain ⟨n, _, hn⟩ := (term_only rfl hc).mp hM
  exact ⟨n, hn⟩

theorem trim_sub (Γ : Ctx A) (c : Case A) : trim Γ c ⊆ c := fun l ⟨_, hn, hl⟩ => hn.sub l hl

/-- Pruning a single case in isolation preserves its meaning under Γ. -/
theorem trim_equiv {Γ : Ctx A} {c : Case A} (hf : c.Finite) (hc : ∃ v, Γ v ∧ c.holds v) :
    ∀ v, Γ v → ((trim Γ c).holds v ↔ c.holds v) := by
  obtain ⟨n, hn⟩ := exists_name hf hc
  exact fun v hv => ⟨fun h => (hn.eqv v hv).mp fun l hl => h l ⟨n, hn, hl⟩,
    Case.holds_of_subset (trim_sub Γ c)⟩

/-- Pruning a single case preserves its set of names. -/
theorem isName_trim {Γ : Ctx A} {c n : Case A} (hf : c.Finite) (hc : ∃ v, Γ v ∧ c.holds v) :
    IsName Γ (trim Γ c) n ↔ IsName Γ c n := by
  have he := trim_equiv hf hc
  constructor
  · exact fun h => ⟨fun l hl => trim_sub Γ c l (h.sub l hl), fun v hv => (h.eqv v hv).trans (he v hv),
      fun m hm hmc => h.least m hm fun v hv => (hmc v hv).trans (he v hv).symm⟩
  · exact fun h => ⟨fun l hl => ⟨n, h, hl⟩, fun v hv => (h.eqv v hv).trans (he v hv).symm,
      fun m hm hmc => h.least m hm fun v hv => (hmc v hv).trans (he v hv)⟩

/-- **Single-case pruning halts uniquely even under co-description**: regardless of pruning
order, the halted formula is the union of all names joined by `△`. This substantiates the claim
in §3.4 that per-conjunction pruning is uniquely determined. -/
theorem single_halts {Γ : Ctx A} {c : Case A} {S H : Formula A} (hS : S.1 = only c)
    (hc : ∃ v, Γ v ∧ c.holds v) (hp : PruningFrame.Prunes (𝔽 := dnfFrame Γ) S H)
    (hh : PruningFrame.Halted (𝔽 := dnfFrame Γ) H) : H.1 = only (trim Γ c) := by
  have hf : c.Finite := S.2.case (hS ▸ rfl)
  obtain ⟨w, hw, hcw⟩ := id hc
  have heq : GEquiv Γ H.1 (only c) := hS ▸ PruningFrame.sound hp
  have hd : DeletesEq H.1 (only c) := by
    rcases hp.result_below with e | h
    · rw [e, hS]; exact DeletesEq.refl _
    · rw [← hS]; exact h.1
  rcases deletesEq_only hd with h | ⟨c', _, e⟩
  · obtain ⟨d, hdH, _⟩ := (heq w hw).mpr (only_holds.mpr hcw)
    exact absurd hdH (h d)
  -- Every name is obtained from the halted formula by deletion
  have names : ∀ n, IsName Γ c n → n ⊆ c' := fun n hn => by
    have hM : Term Γ S ⟨only n, only_finite (hf.sub hn.sub)⟩ := (term_only hS hc).mpr ⟨n, rfl, hn⟩
    have hb : DeletesEq (only n) (only c') := by
      rcases PruningFrame.sound_only_hollow hp hM with e' | h
      · rw [← e, ← e']; exact DeletesEq.refl _
      · rw [← e]; exact h.1
    rcases deletesEq_only hb with h | ⟨d, hdc, e'⟩
    · exact absurd rfl (h n)
    · have : n ∈ only d := e' ▸ rfl
      exact (show n = d from this) ▸ hdc
  have hsub : trim Γ c ⊆ c' := fun l ⟨n, hn, hl⟩ => names n hn l hl
  by_cases hne : trim Γ c = c'
  · rw [e, hne]
  -- Otherwise, the formula could still be pruned to the union of all names
  exfalso
  let P : Formula A := ⟨only (trim Γ c), only_finite (hf.sub (trim_sub Γ c))⟩
  refine hh P ⟨fun v hv => ?_, ⟨e ▸ only_deletesEq hsub, fun e' => hne ?_⟩, fun hco M hM => ?_⟩
  · rw [heq v hv, only_holds, only_holds]; exact trim_equiv hf hc v hv
  · have : trim Γ c ∈ only c' := by rw [← e, ← e']; rfl
    exact this
  · obtain ⟨n, en, hn⟩ := (term_only hS hc).mp (hp.minimal_iff.mpr hM)
    refine ⟨by rw [en]; exact only_deletesEq fun l hl => ⟨n, hn, hl⟩, fun e' => ?_⟩
    have hnt : n = trim Γ c := by
      have : n ∈ P.1 := by rw [← e', en]; rfl
      exact this
    -- If `n` were the entire union of names, there would be no other name, contradicting co-description
    obtain ⟨M₁, M₂, h₁, h₂, h₁₂⟩ := hp.coDescribed_iff.mpr hco
    have all : ∀ M, Term Γ S M → M.1 = only n := fun M hM => by
      obtain ⟨m, em, hm⟩ := (term_only hS hc).mp hM
      rw [em, hn.least m (hnt ▸ fun l hl => ⟨m, hm, hl⟩) hm.eqv]
    exact h₁₂ (Subtype.ext ((all M₁ h₁).trans (all M₂ h₂).symm))

/-- Any non-unit case occurring in a co-description term is its own unique name. -/
theorem IrredundantU.name_iff {Γ : Ctx A} {U : Mark A} {D : DNF A} (h : IrredundantU Γ U D) {c n : Case A}
    (hc : c ∈ D) (hU : ¬ U c) : IsName Γ c n ↔ n = c := by
  have self : ∀ m, m ⊆ c → (∀ v, Γ v → (m.holds v ↔ c.holds v)) → m = c := fun m hm he =>
    Case.Subset.antisymm hm fun l hl => Classical.byContradiction fun hn => by
      obtain ⟨v, hv, hcv, hDv⟩ := h.lit c hc hU l hl
      have hmv : m.holds v := fun x hx => hcv x ⟨hm x hx, fun e => hn (e ▸ hx)⟩
      exact hDv ⟨c, hc, (he v hv).mp hmv⟩
  refine ⟨fun hn => self n hn.sub hn.eqv, ?_⟩
  rintro rfl
  exact ⟨fun _ h => h, fun _ _ => Iff.rfl, self⟩

/-! ## Why overlay conjunctions are treated as symbols -/

theorem overlayOf_finite {Γ : Ctx A} {D : DNF A} {T : Formula A → Prop} (h : (CasesOf T).Finite) :
    (OverlayOf Γ D T).Finite := by
  classical
  obtain ⟨L, hL⟩ := h
  refine ⟨(subs L).map List.flatten, ?_⟩
  rintro _ ⟨v₀, _, rfl⟩
  let p : List (Lit A) → Bool := fun l => decide ((fun x => x ∈ l : Case A) ∈ CasesAt (CasesOf T) v₀)
  refine ⟨_, List.mem_map.mpr ⟨_, filter_mem_subs p L, rfl⟩, fun x => ?_⟩
  simp only [List.mem_flatten, List.mem_filter, p, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, hx⟩
    obtain ⟨l, hl, hlc⟩ := hL c hc.1
    have e : c = (fun x => x ∈ l : Case A) := Case.ext hlc
    exact ⟨l, ⟨hl, e ▸ hc⟩, (hlc x).mp hx⟩
  · rintro ⟨l, ⟨_, hl⟩, hx⟩
    exact ⟨_, hl, hx⟩

theorem overlayU_finite (Γ : Ctx A) (U : Mark A) (D : Formula A) : (OverlayU Γ U D).Finite :=
  overlayOf_finite (termU_areTerms Γ U D).finite

/-- **Nothing further can be deleted after conjunctive overlay** (§3.4). Let `R` be the result
of pruning each overlay conjunction in isolation. Treating every overlay conjunction as an
indivisible symbol (marking all cases), `R` is itself the unique deletion-minimal formula, has
no co-description, and halts immediately under whole-formula pruning; hence overlay never repeats. -/
theorem overlay_is_final {Γ : Ctx A} {U : Mark A} {D R : Formula A}
    (hR : ∀ d, d ∈ R.1 ↔ ∃ g, g ∈ OverlayU Γ U D ∧ d = trim Γ g) :
    (∀ M, TermU Γ (fun _ => True) R M ↔ M = R) ∧
    PruningFrame.Halted (𝔽 := unitFrame Γ fun _ => True) R ∧
    ¬ PruningFrame.CoDescribed (𝔽 := unitFrame Γ fun _ => True) R := by
  have hr : ∀ g, g ∈ OverlayU Γ U D → ∀ v, Γ v → ((trim Γ g).holds v ↔ g.holds v) := by
    rintro g hg
    refine trim_equiv ((overlayU_finite Γ U D).case hg) ?_
    obtain ⟨v₀, h₀, rfl⟩ := hg
    exact ⟨v₀, h₀.ctx, conjAll_holds.mpr fun c hc => hc.2⟩
  have hRD : GEquiv Γ R.1 D.1 := fun v hv => by
    rw [← overlayU_equiv Γ U D v hv]
    constructor
    · rintro ⟨d, hd, h⟩; obtain ⟨g, hg, rfl⟩ := (hR d).mp hd; exact ⟨g, hg, (hr g hg v hv).mp h⟩
    · rintro ⟨g, hg, h⟩; exact ⟨_, (hR _).mpr ⟨g, hg, rfl⟩, (hr g hg v hv).mpr h⟩
  have self : TermU Γ (fun _ => True) R R := by
    refine ⟨.inl rfl, GEquiv.refl _ _, fun N ⟨⟨f, hf, hN⟩, hne⟩ he => hne ?_⟩
    have hsub : ∀ d, d ∈ N.1 → d ∈ R.1 := fun d hd => by
      obtain ⟨c, hc, e⟩ := (hN d).mp hd
      exact (hf c d e).2 trivial ▸ hc
    have key := overlayOf_no_deletion_after (T := TermU Γ U D) (D := D.1) (trim Γ) hr
      (P := fun g => g ∈ OverlayU Γ U D ∧ trim Γ g ∈ N.1) (fun _ h => h.1) fun v hv => by
        rw [← hRD v hv, ← he v hv]
        constructor
        · rintro ⟨g, ⟨_, hgN⟩, h⟩; exact ⟨_, hgN, h⟩
        · rintro ⟨d, hd, h⟩
          obtain ⟨g, hg, rfl⟩ := (hR d).mp (hsub d hd)
          exact ⟨g, ⟨hg, hd⟩, h⟩
    refine DNF.ext fun d => ⟨hsub d, fun hd => ?_⟩
    obtain ⟨g, hg, rfl⟩ := (hR d).mp hd
    have hg' : g ∈ OverlayOf Γ D.1 (TermU Γ U D) := hg
    rw [← key] at hg'
    exact hg'.2
  have hco := PruningFrame.not_coDescribed_of_minimal_self self
  refine ⟨fun M => ⟨fun hM => ?_, fun e => e ▸ self⟩, PruningFrame.halted_of_minimal_self self, hco⟩
  exact Classical.byContradiction fun hne => hco ⟨M, R, hM, self, hne⟩

/-- **Without treating overlay conjunctions as symbols, the original co-description returns**:
allowing proper deletion inside overlay conjunctions makes every original co-description term a
deletion-minimal formula of the overlay, restoring the arbitrary choice rejected by (III) (§3.3.4). -/
theorem terms_return_if_split {Γ : Ctx A} {D M : Formula A} (hM : Term Γ D M) :
    Term Γ ⟨Overlay Γ D, overlayOf_finite (term_areTerms Γ D).finite⟩ M := by
  classical
  have hT := term_areTerms Γ D
  have irr : Irredundant Γ M.1 := (minimal_self_iff M).mp
    ⟨.inl rfl, GEquiv.refl _ _, fun K hK he => hM.least K hK (he.trans hM.eqv)⟩
  let Good (g c : Case A) : Prop := c ∈ M.1 ∧
    ∃ v₀, MinimalAt Γ D.1 (CasesOf (Term Γ D)) v₀ ∧ g = conjAll (CasesAt (CasesOf (Term Γ D)) v₀) ∧
      c ∈ CasesAt (CasesOf (Term Γ D)) v₀
  have hdel : DeletesEq M.1 (Overlay Γ D) := by
    refine ⟨fun g => if h : ∃ c, Good g c then some h.choose else none, ?_, fun d => ⟨fun hd => ?_, ?_⟩⟩
    · intro g d e
      dsimp only at e
      split at e
      · next h =>
        cases e
        obtain ⟨_, v₀, _, eg, hc⟩ := h.choose_spec
        exact fun l hl => (congrFun eg l).mpr ⟨_, hc, hl⟩
      · cases e
    · obtain ⟨v, hv, hdv, hu⟩ := irr.case d hd
      obtain ⟨v₀, h₀, hsub⟩ := exists_minimalAt hT.finite hv ((hM.eqv v hv).mp ⟨d, hd, hdv⟩)
      obtain ⟨c, hcM, hc, _⟩ := hT.case_of_each hM h₀
      refine ⟨_, ⟨v₀, h₀, rfl⟩, ?_⟩
      have h : ∃ c, Good (conjAll (CasesAt (CasesOf (Term Γ D)) v₀)) c := ⟨c, hcM, v₀, h₀, rfl, hc⟩
      simp only [h, dite_true, Option.some.injEq]
      obtain ⟨hcM', v₁, h₁, eg, hc'⟩ := h.choose_spec
      have hx : (conjAll (CasesAt (CasesOf (Term Γ D)) v₀)).holds v₀ := conjAll_holds.mpr fun _ h => h.2
      have hsame := overlay_private h₀ h₁ (by rw [← eg]; exact hx)
      exact hu _ hcM' (hsub _ ((congrFun hsame _).mp hc')).2
    · rintro ⟨g, _, e⟩
      dsimp only at e
      split at e
      · next h => cases e; exact h.choose_spec.1
      · cases e
  refine ⟨?_, hM.eqv.trans (overlay_equiv Γ D).symm, fun N hN he =>
    hM.least N hN (he.trans (overlay_equiv Γ D))⟩
  by_cases e : M.1 = Overlay Γ D
  · exact .inl (Subtype.ext e)
  · exact .inr ⟨hdel, e⟩

/-- **Splitting an overlay conjunction necessarily gives up something asserted by a
co-description term** (§3.3.4). If `p` is obtained by deleting a proper part from the individually
pruned overlay conjunction `g`, then either:
* `p` is Γ-equivalent to `g` but loses one of the names joined by `△` (an arbitrary choice of name), or
* `p` is strictly wider than `g` and crosses the boundary of some case `c` (from a co-description
  term `M`) that formed `g` (either widening a unit, or cutting pieces from two names; for the
  latter, see `mixed_split` in Part 6).

Treating overlay conjunctions as symbols rules out only deletions of these kinds. -/
theorem splitting_gives_up {Γ : Ctx A} {U : Mark A} {D : Formula A} {v₀ : Val A} {p : Case A}
    (h₀ : MinimalAt Γ D.1 (CasesOf (TermU Γ U D)) v₀) :
    let g := conjAll (CasesAt (CasesOf (TermU Γ U D)) v₀)
    p ⊆ trim Γ g → p ≠ trim Γ g →
      ((∀ v, Γ v → (p.holds v ↔ g.holds v)) ∧ ∃ n, IsName Γ g n ∧ ¬ n ⊆ p) ∨
      ∃ M c, TermU Γ U D M ∧ c ∈ M.1 ∧ c.holds v₀ ∧ ∃ v, Γ v ∧ p.holds v ∧ ¬ c.holds v := by
  intro g hp hne
  have hg : g ∈ OverlayU Γ U D := ⟨v₀, h₀, rfl⟩
  have he := trim_equiv ((overlayU_finite Γ U D).case hg) ⟨v₀, h₀.ctx, conjAll_holds.mpr fun _ h => h.2⟩
  by_cases h : ∀ v, Γ v → p.holds v → g.holds v
  · refine .inl ⟨fun v hv => ⟨h v hv, fun hgv => Case.holds_of_subset hp ((he v hv).mpr hgv)⟩, ?_⟩
    refine Classical.byContradiction fun hn => hne (Case.Subset.antisymm hp ?_)
    rintro l ⟨n, hnm, hl⟩
    exact Classical.byContradiction fun hlp => hn ⟨n, hnm, fun hnp => hlp (hnp l hl)⟩
  · refine .inr (Classical.byContradiction fun hn => h fun v hv hpv => conjAll_holds.mpr fun c hc => ?_)
    obtain ⟨⟨M, hM, hcM⟩, hc₀⟩ := hc
    exact Classical.byContradiction fun hcv => hn ⟨M, c, hM, hcM, hc₀, v, hv, hpv, hcv⟩

end Grue
