import Grue.Deletion
/-!
# Part 2(d): Co-description and Conjunctive Overlay (§3.3.4, §3.4)

When co-description occurs (there are multiple deletion-minimal formulas), the paper does not
arbitrarily pick one co-description term; instead, it forms their conjunctive overlay. Here we
prove the properties of conjunctive overlay stated in §3.4:

* the conjunctive overlay is Γ-equivalent both to the formula under analysis and to the
  conjunction of all co-description terms (`overlay_equiv`, `overlay_iff_all_terms`);
* every overlay conjunction contains at least one case from each co-description term
  (`overlay_contains_case_of_each_term`);
* treating each overlay conjunction as an indivisible symbol, none of them can be deleted
  (`overlay_no_deletion`);
* the conjunctive overlay is independent of which halted formula pruning reached
  (`overlay_path_independent`).

Because the conjunctive overlay is constructed solely from the co-description terms and Γ (§3.4),
we define it parametrically over a family `T` of co-description terms (`OverlayOf`) and prove the
results for `T`, so the same proofs apply verbatim in the presence of units (`Unit.lean`).
-/

namespace Grue
variable {A : Type}

/-! ## Preliminaries: finiteness of occurring cases -/

/-- Enumerates all sublists of a list. -/
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (a :: ·)

theorem filter_mem_subs {α : Type} (p : α → Bool) (l : List α) : l.filter p ∈ subs l := by
  induction l with
  | nil => simp [subs]
  | cons a l ih =>
    simp only [subs, List.mem_append, List.mem_map]
    by_cases h : p a = true
    · exact .inr ⟨_, ih, by simp [h]⟩
    · exact .inl (by simpa [List.filter, h] using ih)

open Classical in
/-- Any collection of cases each contained in some case of a finite `D` is covered by a finite list. -/
theorem covers_of_sub {S D : DNF A} (hD : D.Finite)
    (h : ∀ c, c ∈ S → ∃ d, d ∈ D ∧ c ⊆ d) : S.Finite := by
  obtain ⟨L, hL⟩ := hD
  refine ⟨L.flatMap subs, fun c hc => ?_⟩
  obtain ⟨d, hd, hcd⟩ := h c hc
  obtain ⟨l, hl, hld⟩ := hL d hd
  refine ⟨l.filter fun x => decide (x ∈ c), ?_, fun x => ?_⟩
  · exact List.mem_flatMap.mpr ⟨l, hl, filter_mem_subs _ _⟩
  · simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨(hld x).mp (hcd x hx), hx⟩, fun h => h.2⟩

/-! ## Definitions -/

/-- Co-description term (deletion-minimal formula). -/
abbrev Term (Γ : Ctx A) (D M : Formula A) : Prop :=
  PruningFrame.DeletionMinimal (𝔽 := dnfFrame Γ) D M

/-- Union of all cases occurring in any co-description term in `T`. -/
def CasesOf (T : Formula A → Prop) : DNF A := fun c => ∃ M, T M ∧ c ∈ M.1

/-- `D(v)`: the cases in `S` that hold under valuation `v`. -/
def CasesAt (S : DNF A) (v : Val A) : DNF A := fun c => c ∈ S ∧ c.holds v

/-- `v₀` determines an inclusion-minimal `D(v₀)`. -/
structure MinimalAt (Γ : Ctx A) (D S : DNF A) (v₀ : Val A) : Prop where
  ctx : Γ v₀
  sat : D.holds v₀
  least : ∀ v, Γ v → D.holds v →
    (∀ c, c ∈ CasesAt S v → c ∈ CasesAt S v₀) → ∀ c, c ∈ CasesAt S v₀ → c ∈ CasesAt S v

/-- Conjunction of all cases in `E` (union of their literals). -/
def conjAll (E : DNF A) : Case A := fun l => ∃ c, c ∈ E ∧ l ∈ c

/-- Conjunctive overlay: disjunction of the overlay conjunctions for each inclusion-minimal `D(v₀)`, where `D` is the formula under analysis and `T` is its family of co-description terms. -/
def OverlayOf (Γ : Ctx A) (D : DNF A) (T : Formula A → Prop) : DNF A := fun g =>
  ∃ v₀, MinimalAt Γ D (CasesOf T) v₀ ∧ g = conjAll (CasesAt (CasesOf T) v₀)

/-- Conjunctive overlay of a formula `D`. -/
def Overlay (Γ : Ctx A) (D : Formula A) : DNF A := OverlayOf Γ D.1 (Term Γ D)

/-- Hypotheses required of a family `T` of co-description terms for the overlay proofs. -/
structure AreTerms (Γ : Ctx A) (D : DNF A) (T : Formula A → Prop) : Prop where
  nonempty : ∃ M, T M
  eqv : ∀ M, T M → GEquiv Γ M.1 D
  finite : (CasesOf T).Finite

/-! ## Proofs -/

theorem conjAll_holds {E : DNF A} {v : Val A} :
    (conjAll E).holds v ↔ ∀ c, c ∈ E → c.holds v :=
  ⟨fun h _ hc l hl => h l ⟨_, hc, hl⟩, fun h l ⟨c, hc, hl⟩ => h c hc l hl⟩

theorem term_areTerms (Γ : Ctx A) (D : Formula A) : AreTerms Γ D.1 (Term Γ D) where
  nonempty := PruningFrame.exists_minimal (𝔽 := dnfFrame Γ) D
  eqv _ h := h.eqv
  finite := covers_of_sub D.2 fun c ⟨M, hM, hc⟩ => by
    rcases hM.below with e | h
    · exact ⟨c, e ▸ hc, fun _ h => h⟩
    · exact h.1.sub hc

theorem filter_length_mono {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl _
  | x :: l => by
    have ih := filter_length_mono p q h l
    by_cases hp : p x = true
    · simp [List.filter, hp, h x hp, ih]
    · by_cases hq : q x = true
      · simp [List.filter, hp, hq]; omega
      · simp [List.filter, hp, hq, ih]

theorem filter_length_strict {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ (l : List α) (x : α), x ∈ l → q x = true → p x = false →
      (l.filter p).length < (l.filter q).length
  | y :: l, x, hx, hq, hp => by
    have ih := filter_length_mono p q h l
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp [List.filter, hp, hq]; omega
    · have := filter_length_strict p q h l x hx' hq hp
      by_cases hpy : p y = true
      · simp [List.filter, hpy, h y hpy, this]
      · by_cases hqy : q y = true
        · simp [List.filter, hpy, hqy]; omega
        · simp [List.filter, hpy, hqy, this]

open Classical in
/-- Every admissible valuation satisfying `D` admits an inclusion-minimal `D(v₀)` beneath it (using finiteness). -/
theorem exists_minimalAt {Γ : Ctx A} {D S : DNF A} (hS : S.Finite) {v : Val A}
    (hv : Γ v) (hD : D.holds v) :
    ∃ v₀, MinimalAt Γ D S v₀ ∧ ∀ c, c ∈ CasesAt S v₀ → c ∈ CasesAt S v := by
  obtain ⟨L, hL⟩ := hS
  let p : Val A → List (Lit A) → Bool := fun w l => decide ((fun x => x ∈ l : Case A) ∈ CasesAt S w)
  have main : ∀ n v, Γ v → D.holds v → (L.filter (p v)).length ≤ n →
      ∃ v₀, MinimalAt Γ D S v₀ ∧ ∀ c, c ∈ CasesAt S v₀ → c ∈ CasesAt S v := by
    intro n
    induction n with
    | zero =>
      intro v hv hD hn
      refine ⟨v, ⟨hv, hD, fun w _ _ _ c hc => ?_⟩, fun _ h => h⟩
      obtain ⟨l, hl, hlc⟩ := hL c hc.1
      have hcl : c = (fun x => x ∈ l : Case A) := Case.ext hlc
      have : l ∈ L.filter (p v) := List.mem_filter.mpr ⟨hl, by simpa [p] using hcl ▸ hc⟩
      rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hn)] at this
      cases this
    | succ n ih =>
      intro v hv hD hn
      by_cases hm : MinimalAt Γ D S v
      · exact ⟨v, hm, fun _ h => h⟩
      · have : ∃ w, Γ w ∧ D.holds w ∧ (∀ c, c ∈ CasesAt S w → c ∈ CasesAt S v) ∧
            ∃ c, c ∈ CasesAt S v ∧ ¬ c ∈ CasesAt S w := by
          refine Classical.byContradiction fun hn => hm ⟨hv, hD, fun w hw hwD hsub c hc => ?_⟩
          exact Classical.byContradiction fun hcw => hn ⟨w, hw, hwD, hsub, c, hc, hcw⟩
        obtain ⟨w, hw, hwD, hsub, c, hc, hcw⟩ := this
        obtain ⟨l, hl, hlc⟩ := hL c hc.1
        have hcl : c = (fun x => x ∈ l : Case A) := Case.ext hlc
        have hlt : (L.filter (p w)).length < (L.filter (p v)).length :=
          filter_length_strict (p w) (p v)
            (fun x hx => by simp only [p, decide_eq_true_eq] at hx ⊢; exact hsub _ hx) L l hl
            (by simp only [p, decide_eq_true_eq]; exact hcl ▸ hc)
            (by simp only [p, decide_eq_false_iff_not]; exact hcl ▸ hcw)
        obtain ⟨v₀, h₀, h₁⟩ := ih w hw hwD (by omega)
        exact ⟨v₀, h₀, fun c hc => hsub c (h₁ c hc)⟩
  exact main _ v hv hD (Nat.le_refl _)

theorem AreTerms.overlay_equiv {Γ : Ctx A} {D : DNF A} {T : Formula A → Prop} (h : AreTerms Γ D T) :
    GEquiv Γ (OverlayOf Γ D T) D := by
  intro v hv
  constructor
  · rintro ⟨_, ⟨v₀, h₀, rfl⟩, hg⟩
    obtain ⟨M, hM⟩ := h.nonempty
    obtain ⟨c, hc, hcv⟩ := (h.eqv M hM v₀ h₀.ctx).mpr h₀.sat
    exact (h.eqv M hM v hv).mp ⟨c, hc, conjAll_holds.mp hg c ⟨⟨M, hM, hc⟩, hcv⟩⟩
  · intro hD
    obtain ⟨v₀, h₀, hsub⟩ := exists_minimalAt h.finite hv hD
    exact ⟨_, ⟨v₀, h₀, rfl⟩, conjAll_holds.mpr fun c hc => (hsub c hc).2⟩

/-- **Soundness (conjunctive overlay)**: the conjunctive overlay is Γ-equivalent to `D`; it is a lossless rewrite. -/
theorem overlay_equiv (Γ : Ctx A) (D : Formula A) : GEquiv Γ (Overlay Γ D) D.1 :=
  (term_areTerms Γ D).overlay_equiv

theorem AreTerms.overlay_iff {Γ : Ctx A} {D : DNF A} {T : Formula A → Prop} (h : AreTerms Γ D T)
    (v : Val A) (hv : Γ v) : (OverlayOf Γ D T).holds v ↔ ∀ M, T M → M.1.holds v := by
  rw [h.overlay_equiv v hv]
  constructor
  · exact fun hD M hM => (h.eqv M hM v hv).mpr hD
  · intro hall
    obtain ⟨M, hM⟩ := h.nonempty
    exact (h.eqv M hM v hv).mp (hall M hM)

/-- §3.3.4: Γ-equivalent to the conjunction of all co-description terms. -/
theorem overlay_iff_all_terms (Γ : Ctx A) (D : Formula A) (v : Val A) (hv : Γ v) :
    (Overlay Γ D).holds v ↔ ∀ M, Term Γ D M → M.1.holds v :=
  (term_areTerms Γ D).overlay_iff v hv

theorem AreTerms.case_of_each {Γ : Ctx A} {D : DNF A} {T : Formula A → Prop} (h : AreTerms Γ D T)
    {M : Formula A} (hM : T M) {v₀ : Val A} (h₀ : MinimalAt Γ D (CasesOf T) v₀) :
    ∃ c, c ∈ M.1 ∧ c ∈ CasesAt (CasesOf T) v₀ ∧ c ⊆ conjAll (CasesAt (CasesOf T) v₀) := by
  obtain ⟨c, hc, hcv⟩ := (h.eqv M hM v₀ h₀.ctx).mpr h₀.sat
  have : c ∈ CasesAt (CasesOf T) v₀ := ⟨⟨M, hM, hc⟩, hcv⟩
  exact ⟨c, hc, this, fun l hl => ⟨c, this, hl⟩⟩

/-- §3.4: Every overlay conjunction contains at least one case from each co-description term. -/
theorem overlay_contains_case_of_each_term {Γ : Ctx A} {D M : Formula A} (hM : Term Γ D M)
    {v₀ : Val A} (h₀ : MinimalAt Γ D.1 (CasesOf (Term Γ D)) v₀) :
    ∃ c, c ∈ M.1 ∧ c ∈ CasesAt (CasesOf (Term Γ D)) v₀ ∧ c ⊆ conjAll (CasesAt (CasesOf (Term Γ D)) v₀) :=
  (term_areTerms Γ D).case_of_each hM h₀

/-- §3.4: At the valuation defining an overlay conjunction, no other overlay conjunction holds (by minimality of `D(v)`). -/
theorem overlay_private {Γ : Ctx A} {D S : DNF A} {v₀ v₁ : Val A}
    (h₀ : MinimalAt Γ D S v₀) (h₁ : MinimalAt Γ D S v₁)
    (h : (conjAll (CasesAt S v₁)).holds v₀) : CasesAt S v₁ = CasesAt S v₀ := by
  have hsub : ∀ c, c ∈ CasesAt S v₁ → c ∈ CasesAt S v₀ := fun c hc =>
    ⟨hc.1, conjAll_holds.mp h c hc⟩
  exact DNF.ext fun c => ⟨hsub c, h₀.least v₁ h₁.ctx h₁.sat hsub c⟩

theorem overlayOf_no_deletion {Γ : Ctx A} {D : DNF A} {T : Formula A → Prop} {P : DNF A}
    (hP : ∀ g, g ∈ P → g ∈ OverlayOf Γ D T) (he : GEquiv Γ P D) : P = OverlayOf Γ D T := by
  refine DNF.ext fun g => ⟨hP g, ?_⟩
  rintro ⟨v₀, h₀, rfl⟩
  obtain ⟨g', hg', hv⟩ := (he v₀ h₀.ctx).mpr h₀.sat
  obtain ⟨v₁, h₁, rfl⟩ := hP g' hg'
  rw [← overlay_private h₀ h₁ hv]; exact hg'

/-- §3.4: Each overlay conjunction is treated as a symbol, so no part of it may be deleted,
and none may be deleted wholesale either: deleting any non-empty subset of overlay conjunctions
breaks Γ-equivalence. -/
theorem overlay_no_deletion {Γ : Ctx A} {D : Formula A} {P : DNF A}
    (hP : ∀ g, g ∈ P → g ∈ Overlay Γ D) (he : GEquiv Γ P D.1) : P = Overlay Γ D :=
  overlayOf_no_deletion hP he

theorem overlayOf_no_deletion_after {Γ : Ctx A} {D : DNF A} {T : Formula A → Prop} (r : Case A → Case A)
    (hr : ∀ g, g ∈ OverlayOf Γ D T → ∀ v, Γ v → ((r g).holds v ↔ g.holds v))
    {P : DNF A} (hP : ∀ g, g ∈ P → g ∈ OverlayOf Γ D T)
    (he : ∀ v, Γ v → ((∃ g, g ∈ P ∧ (r g).holds v) ↔ D.holds v)) : P = OverlayOf Γ D T :=
  overlayOf_no_deletion hP fun v hv => by
    rw [← he v hv]
    exact ⟨fun ⟨g, hg, h⟩ => ⟨g, hg, (hr g (hP g hg) v hv).mpr h⟩,
      fun ⟨g, hg, h⟩ => ⟨g, hg, (hr g (hP g hg) v hv).mp h⟩⟩

/-- Formulas that are Γ-equivalent and share the same co-description terms have the same conjunctive overlay. -/
theorem overlayOf_congr {Γ : Ctx A} {D D' : DNF A} {T T' : Formula A → Prop}
    (hD : GEquiv Γ D D') (hT : ∀ M, T M ↔ T' M) : OverlayOf Γ D T = OverlayOf Γ D' T' := by
  obtain rfl : T = T' := funext fun M => propext (hT M)
  have hM : ∀ v₀, MinimalAt Γ D (CasesOf T) v₀ ↔ MinimalAt Γ D' (CasesOf T) v₀ := fun v₀ =>
    ⟨fun m => ⟨m.ctx, (hD v₀ m.ctx).mp m.sat, fun v hv h => m.least v hv ((hD v hv).mpr h)⟩,
     fun m => ⟨m.ctx, (hD v₀ m.ctx).mpr m.sat, fun v hv h => m.least v hv ((hD v hv).mp h)⟩⟩
  refine DNF.ext fun g => ?_
  show (∃ v₀, _ ∧ _) ↔ (∃ v₀, _ ∧ _)
  simp only [hM]

/-- **Uniqueness (conjunctive overlay)**: since the overlay depends only on the co-description terms and Γ, it is independent of which halted formula pruning reached. -/
theorem overlay_path_independent {Γ : Ctx A} {D H : Formula A}
    (h : PruningFrame.Prunes (𝔽 := dnfFrame Γ) D H) : Overlay Γ H = Overlay Γ D :=
  overlayOf_congr (PruningFrame.sound h) fun _ => h.minimal_iff.symm

end Grue
