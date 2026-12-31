import Grue.Calculator
/-!
# Part 2(h): Direct Decision Procedure for Hollow-Schema Conditions (I)–(III) (§3.1.1, §3.1.2)

`forms` takes the shortcut of enumerating deletion-minimal formulas directly. Here we avoid
that shortcut and decide the paper's definitions verbatim—whether `ℙ` is a hollow schema of
`𝕊[ℙ/X]` and whether pruning has halted—proving that the computable decision procedure agrees
with the definitions. Used in Part 6 to verify co-description examples directly from the definition.
-/

namespace Grue
variable {A : Type} [DecidableEq A] [Atoms A]

/-! ## Deduplication -/

/-- Removes duplicate occurrences of the same case. -/
def dedupC (L : DNFL A) : DNFL A := dedupBy sameCase L

omit [Atoms A] in
theorem toDNF_dedupC (L : DNFL A) : toDNF (dedupC L) = toDNF L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ih' : ∀ c, c ∈ toDNF (dedupC L) ↔ c ∈ toDNF L := fun c => by rw [ih]
    refine DNF.ext fun c => ⟨?_, ?_⟩
    · rintro ⟨m, hm, rfl⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨_, .head _, rfl⟩
      · obtain ⟨m', h', e⟩ := (ih' _).mp ⟨m, (List.mem_filter.mp hm).1, rfl⟩
        exact ⟨m', .tail _ h', e⟩
    · rintro ⟨m, hm, rfl⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨_, .head _, rfl⟩
      · obtain ⟨m', h', e⟩ := (ih' _).mpr ⟨m, hm, rfl⟩
        by_cases hs : sameCase a m' = true
        · exact ⟨a, .head _, e.trans (sameCase_iff.mp hs).symm⟩
        · exact ⟨m', .tail _ (List.mem_filter.mpr ⟨h', by simpa using hs⟩), e⟩

omit [Atoms A] in
theorem nodup_dedupC (L : DNFL A) : NodupCases (dedupC L) := by
  induction L with
  | nil => exact .nil
  | cons a L ih =>
    refine List.pairwise_cons.mpr ⟨fun b hb e => ?_, ih.filter _⟩
    have := (List.mem_filter.mp hb).2
    rw [sameCase_iff.mpr e] at this
    cases this

omit [Atoms A] in
theorem toFormula_dedupC (L : DNFL A) : toFormula (dedupC L) = toFormula L :=
  Subtype.ext (toDNF_dedupC L)

/-! ## Deciding the deletion relation -/

/-- Enumerates all formulas obtainable from `S` by deletion (including `S` itself). -/
def deletions (S : DNFL A) : List (DNFL A) := pick ((dedupC S).map subs)

omit [Atoms A] in
theorem deletions_correct {S : DNFL A} {P : DNF A} :
    DeletesEq P (toDNF S) ↔ ∃ P', P' ∈ deletions S ∧ toDNF P' = P := by
  rw [← toDNF_dedupC S]
  constructor
  · rintro ⟨f, hf, hP⟩
    obtain ⟨P', h', hd⟩ := pick_complete (os := subs) (f := f) (dedupC S) fun l _ d hd =>
      exists_sub_of_subset (hf _ _ hd)
    refine ⟨P', h', DNF.ext fun d => ?_⟩
    rw [hd d, hP d]
    exact ⟨fun ⟨l, hl, e⟩ => ⟨_, ⟨l, hl, rfl⟩, e⟩, fun ⟨_, ⟨l, hl, h⟩, e⟩ => ⟨l, hl, h ▸ e⟩⟩
  · rintro ⟨P', h', rfl⟩
    exact pick_sound (fun _ _ hs => mem_of_mem_subs hs) _ (nodup_dedupC S) P' h'

/-- Decides whether `P` is obtained from `S` by deleting one or more disjuncts or literals. -/
def deletesB (P S : DNFL A) : Bool := (deletions S).any (sameDNF P) && !sameDNF P S

omit [Atoms A] in
theorem deletesB_iff {P S : DNFL A} : deletesB P S = true ↔ Deletes (toDNF P) (toDNF S) := by
  simp only [deletesB, Bool.and_eq_true, List.any_eq_true, sameDNF_iff, Bool.not_eq_true',
    ← Bool.not_eq_true, Deletes, deletions_correct]
  exact and_congr_left fun _ =>
    ⟨fun ⟨P', h, e⟩ => ⟨P', h, e.symm⟩, fun ⟨P', h, e⟩ => ⟨P', h, e.symm⟩⟩

/-! ## Deciding co-description, hollow schemas, and halting -/

/-- Lists all deletion-minimal formulas. -/
def termsB (Γ : CtxB A) (S : DNFL A) : List (DNFL A) := forms Γ noUnit (dedupC S)

theorem termsB_correct {Γ : CtxB A} {S : DNFL A} (N : Formula A) :
    Term Γ.toCtx (toFormula S) N ↔ ∃ P, P ∈ termsB Γ S ∧ toFormula P = N := by
  rw [← toFormula_dedupC S]; exact forms_correct (nodup_dedupC S) N

/-- Decides whether `S` exhibits co-description. -/
def coDescribedB (Γ : CtxB A) (S : DNFL A) : Bool :=
  (termsB Γ S).any fun P => (termsB Γ S).any fun Q => !sameDNF P Q

theorem coDescribedB_iff {Γ : CtxB A} {S : DNFL A} : coDescribedB Γ S = true ↔
    PruningFrame.CoDescribed (𝔽 := dnfFrame Γ.toCtx) (toFormula S) := by
  simp only [coDescribedB, List.any_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, sameDNF_iff]
  constructor
  · rintro ⟨P, hP, Q, hQ, hne⟩
    exact ⟨toFormula P, toFormula Q, (termsB_correct _).mpr ⟨P, hP, rfl⟩,
      (termsB_correct _).mpr ⟨Q, hQ, rfl⟩, fun e => hne (congrArg Subtype.val e)⟩
  · rintro ⟨M₁, M₂, h₁, h₂, hne⟩
    obtain ⟨P, hP, rfl⟩ := (termsB_correct _).mp h₁
    obtain ⟨Q, hQ, rfl⟩ := (termsB_correct _).mp h₂
    exact ⟨P, hP, Q, hQ, fun e => hne (Subtype.ext e)⟩

/-- Checks conditions (I), (II), and (III) of §3.1.1 verbatim. -/
def hollowB (Γ : CtxB A) (S P : DNFL A) : Bool :=
  equivB Γ P S && deletesB P S &&
    (!coDescribedB Γ S || (termsB Γ S).all fun M => deletesB M P)

/-- **Correctness**: the computable test agrees with the definition of a hollow schema. -/
theorem hollowB_iff {Γ : CtxB A} {S P : DNFL A} : hollowB Γ S P = true ↔
    PruningFrame.HollowSchema (𝔽 := dnfFrame Γ.toCtx) (toFormula S) (toFormula P) := by
  simp only [hollowB, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, equivB_iff, deletesB_iff, coDescribedB_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    refine ⟨h₁, h₂, fun hc M hM => ?_⟩
    obtain ⟨Q, hQ, rfl⟩ := (termsB_correct _).mp hM
    exact (h₃.resolve_left fun h => h hc) Q hQ
  · intro h
    refine ⟨⟨h.I, h.II⟩, ?_⟩
    by_cases hc : PruningFrame.CoDescribed (𝔽 := dnfFrame Γ.toCtx) (toFormula S)
    · exact .inr fun Q hQ => h.III hc _ ((termsB_correct _).mpr ⟨Q, hQ, rfl⟩)
    · exact .inl hc

/-- Decides whether no hollow schema remains (i.e. pruning has halted). -/
def haltedB (Γ : CtxB A) (S : DNFL A) : Bool := (deletions S).all fun P => !hollowB Γ S P

theorem haltedB_iff {Γ : CtxB A} {S : DNFL A} : haltedB Γ S = true ↔
    PruningFrame.Halted (𝔽 := dnfFrame Γ.toCtx) (toFormula S) := by
  simp only [haltedB, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, hollowB_iff]
  constructor
  · intro h P hP
    obtain ⟨P', h', e⟩ := deletions_correct.mp hP.II.1
    have : toFormula P' = P := Subtype.ext e
    exact h P' h' (this ▸ hP)
  · exact fun h P _ => h (toFormula P)

end Grue
