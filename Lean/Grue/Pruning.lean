/-!
# Part 2(a): General Theory of Hollow Schemas and Pruning (§3.1.1, §3.1.2, §3.4)

Proves the metatheorems of §3.4 (termination, soundness, completeness, and uniqueness).
The proofs do not depend on the concrete syntax of DNF, but only on three properties:

* the deletion relation is transitive;
* deletion cannot be iterated infinitely (well-foundedness);
* Γ-equivalence is an equivalence relation.

These are packaged into `PruningFrame`, over which the metatheorems are proved in general.
The instantiation to DNF is carried out in `Grue.DNF`.
-/

namespace Grue

/-- Everything the general theory of pruning requires of formulas. -/
structure PruningFrame where
  /-- Formulas. -/
  F : Type
  /-- `del P S`: `P` is obtained from `S` by deleting one or more disjuncts or literals. -/
  del : F → F → Prop
  del_trans : ∀ {P Q S}, del P Q → del Q S → del P S
  /-- Deletion cannot continue indefinitely. -/
  del_wf : WellFounded del
  /-- `eqv P S`: `P` and `S` are Γ-equivalent. -/
  eqv : F → F → Prop
  eqv_refl : ∀ S, eqv S S
  eqv_symm : ∀ {P S}, eqv P S → eqv S P
  eqv_trans : ∀ {P Q S}, eqv P Q → eqv Q S → eqv P S

namespace PruningFrame
variable {𝔽 : PruningFrame}

/-! ## Definitions (§3.1.1, §3.1.2) -/

/-- Either the formula under analysis itself, or obtained from it by deletion. -/
def Below (P S : 𝔽.F) : Prop := P = S ∨ 𝔽.del P S

/-- §3.4: A deletion-minimal formula: a formula equal to or obtained by deletion from `S`
that is Γ-equivalent to `S` and from which nothing further can be deleted while preserving Γ-equivalence. -/
structure DeletionMinimal (S M : 𝔽.F) : Prop where
  below : Below M S
  eqv : 𝔽.eqv M S
  least : ∀ N, 𝔽.del N M → ¬ 𝔽.eqv N S

/-- §3.1.1: Co-description — there are multiple deletion-minimal formulas, each called a co-description term. -/
def CoDescribed (S : 𝔽.F) : Prop :=
  ∃ M₁ M₂, DeletionMinimal S M₁ ∧ DeletionMinimal S M₂ ∧ M₁ ≠ M₂

/-- §3.1.1: The three conditions of a hollow schema, with `S` as `𝕊[ℙ/X]` and `P` as `ℙ`. -/
structure HollowSchema (S P : 𝔽.F) : Prop where
  /-- (I) Γ⊢ℙ↔𝕊[ℙ/X] -/
  I : 𝔽.eqv P S
  /-- (II) `ℙ` is obtained from `𝕊[ℙ/X]` by deleting disjuncts or literals. -/
  II : 𝔽.del P S
  /-- (III) If `𝕊[ℙ/X]` exhibits co-description, every co-description term is obtained from `ℙ` by deletion. -/
  III : CoDescribed S → ∀ M, DeletionMinimal S M → 𝔽.del M P

/-- §3.1.2: Iterated pruning `𝕊[ℙ/X] ⟹ ℙ`. -/
inductive Prunes : 𝔽.F → 𝔽.F → Prop
  | refl (S) : Prunes S S
  | step {S P H} : HollowSchema S P → Prunes P H → Prunes S H

/-- A halted formula: no hollow schema occurs in it. -/
def Halted (S : 𝔽.F) : Prop := ∀ P, ¬ HollowSchema S P

/-! ## Lemmas -/

theorem Below.trans {P Q S : 𝔽.F} (h₁ : Below P Q) (h₂ : Below Q S) : Below P S := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · rcases h₂ with rfl | h₂
    · exact .inr h₁
    · exact .inr (𝔽.del_trans h₁ h₂)

/-- Every formula has at least one deletion-minimal formula. -/
theorem exists_minimal (S : 𝔽.F) : ∃ M, DeletionMinimal S M := by
  induction S using 𝔽.del_wf.induction with
  | _ S ih =>
    by_cases h : ∃ N, 𝔽.del N S ∧ 𝔽.eqv N S
    · obtain ⟨N, hd, he⟩ := h
      obtain ⟨M, hM⟩ := ih N hd
      exact ⟨M, hM.below.trans (.inr hd), 𝔽.eqv_trans hM.eqv he,
        fun K hK hKS => hM.least K hK (𝔽.eqv_trans hKS (𝔽.eqv_symm he))⟩
    · exact ⟨S, .inl rfl, 𝔽.eqv_refl S, fun N hN he => h ⟨N, hN, he⟩⟩

/-- §3.4: Every deletion-minimal formula of `ℙ` is also deletion-minimal for `𝕊[ℙ/X]`; uses only (I) and (II). -/
theorem HollowSchema.minimal_up {S P M : 𝔽.F} (h : HollowSchema S P)
    (hM : DeletionMinimal P M) : DeletionMinimal S M :=
  ⟨hM.below.trans (.inr h.II), 𝔽.eqv_trans hM.eqv h.I,
    fun N hN he => hM.least N hN (𝔽.eqv_trans he (𝔽.eqv_symm h.I))⟩

/-- §3.4: The converse follows from uniqueness when there is no co-description, and from (III) when there is. -/
theorem HollowSchema.minimal_down {S P M : 𝔽.F} (h : HollowSchema S P)
    (hM : DeletionMinimal S M) : DeletionMinimal P M := by
  by_cases hc : CoDescribed S
  · exact ⟨.inr (h.III hc M hM), 𝔽.eqv_trans hM.eqv (𝔽.eqv_symm h.I),
      fun N hN he => hM.least N hN (𝔽.eqv_trans he h.I)⟩
  · obtain ⟨M', hM'⟩ := exists_minimal P
    have : M' = M := Classical.byContradiction fun hne =>
      hc ⟨M', M, h.minimal_up hM', hM, hne⟩
    exact this ▸ hM'

/-- **Pruning preserves the set of deletion-minimal formulas** (the crux of §3.4). -/
theorem HollowSchema.minimal_iff {S P M : 𝔽.F} (h : HollowSchema S P) :
    DeletionMinimal S M ↔ DeletionMinimal P M :=
  ⟨h.minimal_down, h.minimal_up⟩

theorem Prunes.minimal_iff {S H M : 𝔽.F} (h : Prunes S H) :
    DeletionMinimal S M ↔ DeletionMinimal H M := by
  induction h with
  | refl => exact Iff.rfl
  | step h _ ih => exact h.minimal_iff.trans ih

/-- Whether co-description is present is also invariant under pruning. -/
theorem Prunes.coDescribed_iff {S H : 𝔽.F} (h : Prunes S H) :
    CoDescribed S ↔ CoDescribed H :=
  ⟨fun ⟨M₁, M₂, h₁, h₂, hne⟩ => ⟨M₁, M₂, h.minimal_iff.mp h₁, h.minimal_iff.mp h₂, hne⟩,
   fun ⟨M₁, M₂, h₁, h₂, hne⟩ => ⟨M₁, M₂, h.minimal_iff.mpr h₁, h.minimal_iff.mpr h₂, hne⟩⟩

theorem Prunes.result_below {S H : 𝔽.F} (h : Prunes S H) : Below H S := by
  induction h with
  | refl => exact .inl rfl
  | step h _ ih => exact ih.trans (.inr h.II)

/-! ## Metatheorems of §3.4 -/

/-- **Termination** (part 1): pruning cannot continue indefinitely. -/
theorem terminates : WellFounded (fun P S : 𝔽.F => HollowSchema S P) :=
  Subrelation.wf (fun h => h.II) 𝔽.del_wf

/-- **Termination** (part 2): from every formula, pruning eventually halts. -/
theorem exists_halted (S : 𝔽.F) : ∃ H, Prunes S H ∧ Halted H := by
  induction S using (terminates (𝔽 := 𝔽)).induction with
  | _ S ih =>
    by_cases h : ∃ P, HollowSchema S P
    · obtain ⟨P, hP⟩ := h
      obtain ⟨H, hH, hh⟩ := ih P hP
      exact ⟨H, .step hP hH, hh⟩
    · exact ⟨S, .refl S, fun P hP => h ⟨P, hP⟩⟩

/-- **Soundness**: pruning preserves Γ-equivalence. -/
theorem sound {S H : 𝔽.F} (h : Prunes S H) : 𝔽.eqv H S := by
  induction h with
  | refl S => exact 𝔽.eqv_refl S
  | step h _ ih => exact 𝔽.eqv_trans ih h.I

/-- **Soundness** (deleting only what is hollow): nothing deleted by pruning is needed by any
deletion-minimal formula; all original deletion-minimal formulas remain obtainable after pruning. -/
theorem sound_only_hollow {S H M : 𝔽.F} (h : Prunes S H) (hM : DeletionMinimal S M) :
    Below M H :=
  (h.minimal_iff.mp hM).below

/-- **Completeness** (deleting everything hollow): even if something further can be deleted
from a halted formula while preserving Γ-equivalence, doing so loses some deletion-minimal formula.
Completeness including conjunctive overlay is proved in `whole_complete` (`Procedure.lean`). -/
theorem complete {H P : 𝔽.F} (hH : Halted H) (hd : 𝔽.del P H) (he : 𝔽.eqv P H) :
    ∃ M, DeletionMinimal H M ∧ ¬ 𝔽.del M P :=
  Classical.byContradiction fun h =>
    hH P ⟨he, hd, fun _ M hM => Classical.byContradiction fun hn => h ⟨M, hM, hn⟩⟩

/-- **Uniqueness** (without co-description): regardless of pruning order, the halted formula is the unique deletion-minimal formula. -/
theorem halted_eq_minimal {S H M : 𝔽.F} (hc : ¬ CoDescribed S)
    (h : Prunes S H) (hH : Halted H) (hM : DeletionMinimal S M) : H = M := by
  rcases sound_only_hollow h hM with rfl | hlt
  · rfl
  · exact absurd ⟨(h.minimal_iff.mp hM).eqv, hlt, fun hc' => absurd (h.coDescribed_iff.mpr hc') hc⟩
      (hH M)

/-- **Uniqueness** (order independence). -/
theorem confluent {S H₁ H₂ : 𝔽.F} (hc : ¬ CoDescribed S)
    (h₁ : Prunes S H₁) (hH₁ : Halted H₁) (h₂ : Prunes S H₂) (hH₂ : Halted H₂) : H₁ = H₂ :=
  let ⟨_, hM⟩ := exists_minimal S
  (halted_eq_minimal hc h₁ hH₁ hM).trans (halted_eq_minimal hc h₂ hH₂ hM).symm

/-- §3.1.2: When co-description is present, pruning halts without reaching any co-description term. -/
theorem coDescribed_never_reaches_term {S H : 𝔽.F} (hc : CoDescribed S)
    (h : Prunes S H) : ¬ DeletionMinimal S H := by
  intro hH
  obtain ⟨M₁, M₂, h₁, h₂, hne⟩ := hc
  have key : ∀ M, DeletionMinimal S M → M = H := fun M hM => by
    rcases sound_only_hollow h hM with rfl | hlt
    · rfl
    · exact absurd hM.eqv (hH.least M hlt)
  exact hne ((key M₁ h₁).trans (key M₂ h₂).symm)

/-- §3.4: With co-description, the halted formula may depend on pruning order, but its co-description terms coincide with those of the formula under analysis. -/
theorem coDescribed_terms_invariant {S H₁ H₂ M : 𝔽.F}
    (h₁ : Prunes S H₁) (h₂ : Prunes S H₂) :
    DeletionMinimal H₁ M ↔ DeletionMinimal H₂ M :=
  h₁.minimal_iff.symm.trans h₂.minimal_iff

/-- If there is no co-description and the formula under analysis is already deletion-minimal, pruning does nothing. -/
theorem halted_of_minimal_self {S : 𝔽.F} (hS : DeletionMinimal S S) : Halted S :=
  fun P h => hS.least P h.II h.I

/-- Pruning an already halted formula leaves it unchanged. -/
theorem Halted.eq_of_prunes {S H : 𝔽.F} (hS : Halted S) (h : Prunes S H) : H = S := by
  cases h with
  | refl => rfl
  | step h _ => exact absurd h (hS _)

/-- If the formula under analysis is itself deletion-minimal, it is the unique deletion-minimal formula. -/
theorem not_coDescribed_of_minimal_self {S : 𝔽.F} (hS : DeletionMinimal S S) :
    ¬ CoDescribed S := by
  rintro ⟨M₁, M₂, h₁, h₂, hne⟩
  have key : ∀ M, DeletionMinimal S M → M = S := fun M hM =>
    hM.below.elim id fun hlt => absurd hM.eqv (hS.least M hlt)
  exact hne ((key M₁ h₁).trans (key M₂ h₂).symm)

end PruningFrame
end Grue
