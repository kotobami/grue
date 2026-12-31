import Lean
import Grue
/-!
# Audit File

How to run: execute `lake env lean Audit.lean` in this directory.

This file checks two things:

**1. Completeness of proofs.** Lean reports the axioms on which each theorem ultimately depends.
`propext`, `Classical.choice`, and `Quot.sound` are Lean's three standard mathematical axioms.
If no other axiom—in particular `sorryAx`—appears, every proof is complete.
-/

open Grue

-- Main theorem, non-vacuity, and the necessity of pruning (Part 7(a))
#print axioms argument
#print axioms pruned_has_positive
#print axioms without_pruning
#print axioms answer_never_forces_rival
-- Temporal settings as a special case of the main theorem, and witness models satisfying all premises (Part 7(b))
#print axioms Occasion.question
#print axioms Occasion.extendable
#print axioms Setting.question
#print axioms Setting.extendable
#print axioms argument_in_time
#print axioms setting_is_possible
#print axioms premises_are_possible
-- General pruning theorems for gruesome predicates (Part 4) and end-to-end reduction (Part 7(c))
#print axioms gruesome_survivors
#print axioms survivor_limited_or_gruesome
#print axioms gruesome_in_general
#print axioms gruesome_returns
-- Any extension containing the sample yields the riddle and reduces to Hume's question (Part 7(c))
#print axioms Question.atBoundary
#print axioms Question.atBoundary_extendable
#print axioms grue₂_only_C2
-- General theorem for weakening in bad faith, derived from the trigger condition (Part 4.7, Part 7(c))
#print axioms added_pruned
#print axioms absorbing_is_confirmed
#print axioms weakening_in_general
#print axioms weakening_coincides
#print axioms maliciousB_iff
-- General theorem for variants, including gruesome antecedents and non-establishment pruning (Part 4.8, Part 7(c))
#print axioms consequent_pruned
#print axioms antecedent_pruned
#print axioms subsumed_or_same
#print axioms variant_returns
-- Derivation of Σ⁺ from positive instances satisfying C2 (Part 5, Part 7(c))
#print axioms sigma_from_experience
#print axioms same_evidence_iff
#print axioms Scene.fromPositives
#print axioms Question.fromPositives
-- Variants (Part 7(c))
#print axioms grue₂_returns
#print axioms emerose_returns
#print axioms emerose₁_returns
#print axioms emerose₂_coincides
#print axioms operald_coincides
#print axioms abduction_antecedent_returns
#print axioms abduction_consequent_returns
#print axioms grueMon_returns
#print axioms weakening_is_instance
#print axioms consequent_returns
#print axioms antecedent_returns
#print axioms abduction_riddle
#print axioms case1_verdict
#print axioms case2_green_verdict
#print axioms case2_blue_verdict
-- Witness models satisfying all premises of the variants (Part 7(c))
#print axioms sample_either_reading
#print axioms monday_meets_premises
#print axioms grueMon_is_possible
#print axioms unexamined_sample_is_possible
-- Polyadic predicates (Part 8.8)
#print axioms argument_for_relations
#print axioms argument_for_pairs
#print axioms argument_for_couples
#print axioms couples_are_possible
#print axioms linked_pairs_are_possible
-- Metatheorems of Projection Analysis (Part 2)
#print axioms PruningFrame.terminates
#print axioms PruningFrame.sound_only_hollow
#print axioms PruningFrame.complete
#print axioms PruningFrame.confluent
#print axioms unit_pruning
#print axioms overlay_is_final
#print axioms run_exists
#print axioms run_unique
#print axioms whole_complete
#print axioms analyze_correct

open Lean

-- Audit every theorem and definition across the entire project, not only the headline theorems.
-- Counts are split between hand-written theorems and Lean-generated theorems (e.g. equation lemmas).
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let mut written := 0
  let mut generated := 0
  let mut bad : Array Name := #[]
  for (file, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`Grue).isPrefixOf file then
      for n in data.constNames do
        if (env.find? n).any (· matches .thmInfo _) && !n.isInternalDetail then
          if (← findDeclarationRanges? n).isSome && !env.isProjectionFn n && !(← Meta.isInstance n) then
            written := written + 1
          else generated := generated + 1
        let used ← collectAxioms n
        if used.any fun a => ![`propext, `Classical.choice, `Quot.sound].contains a then bad := bad.push n
  logInfo s!"Theorems in project: {written} hand-written, {generated} Lean-generated. \
    Relying on axioms beyond the standard three: {bad.size} {bad.toList}"

/-!
**2. Component dependencies of theorems (§7.4, modularity).**
Traces each proof down to its foundations to check whether it reaches any of the four definitions below.
"none" means the theorem is proved without invoking the rules of Projection Analysis.

* **`argument`** (the main theorem) directly consumes the output of Projection Analysis (`analyze`), so it depends on hollow schemas and the third pruning phase.
* **`gruesome_returns`** (end-to-end reduction for gruesome predicates), **`variant_returns`** (general theorem for variants), and **`weakening_in_general`** (weakening in bad faith) consume the result of the procedure `Run`, and thus also depend on hollow schemas and the third pruning phase.
* Because `analyze` (and `Run`) handles conjunctive overlay whenever co-description is present, theorems passing through it also list "conjunctive overlay". However, no co-description occurs in the formulae of §§4–5.1 (§7.4).
  To inspect only what is strictly required for the verdict in §4, see `F4` (proved directly from the definition of the third pruning phase) and `thirdPhase_by_hollow_schemas` (showing that the third pruning phase is a form of hollow-schema pruning).
* Theorems on the riddle side (`unpruned_projected`, `grueMon_conflict`, `without_pruning`, etc.) concern unpruned reports and therefore list "none".
-/

/-- Project-local definitions and theorems used directly or indirectly by `n`. -/
partial def usedBy (env : Environment) (n : Name) (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n then return seen
  let some c := env.find? n | return seen
  let some i := env.getModuleIdxFor? n | return seen
  unless (`Grue).isPrefixOf env.header.moduleNames[i.toNat]! do return seen
  let mut seen := seen.insert n
  let body := ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  let ctors := match c with | .inductInfo v => v.ctors.toArray | _ => #[]
  for m in c.type.getUsedConstants ++ body ++ ctors do seen := usedBy env m seen
  return seen

run_cmd Elab.Command.liftCoreM do
  -- Concepts and their corresponding definitions (both theoretical and computational)
  let parts := [("hollow schema", [`Grue.PruningFrame.HollowSchema, `Grue.PruningFrame.DeletionMinimal, `Grue.forms]),
    ("co-description", [`Grue.PruningFrame.CoDescribed]), ("conjunctive overlay", [`Grue.OverlayOf, `Grue.overlayL]),
    ("third pruning phase", [`Grue.Clash, `Grue.clashB])]
  let env ← getEnv
  for (_, ds) in parts do for d in ds do
    unless env.contains d do throwError "definition {d} not found"
  let mut out := "Component dependencies of theorems"
  for n in [`Grue.argument, `Grue.argument_in_time, `Grue.pruned_trees_coincide, `Grue.lifespan, `Grue.effective_class_pruned,
      `Grue.pruned_restricts, `Grue.beyond_is_extension, `Grue.extension_is_humean, `Grue.gruesome_returns, `Grue.variant_returns,
      `Grue.weakening_in_general,
      `Grue.emerose₁_returns, `Grue.grueMon_returns, `Grue.grue_pruned, `Grue.F4, `Grue.thirdPhase_by_hollow_schemas,
      `Grue.unpruned_projected, `Grue.grueMon_conflict, `Grue.without_pruning, `Grue.extensions_conflict] do
    unless env.contains n do throwError "theorem {n} not found"
    let used := usedBy env n
    let hit := parts.filter (fun p => p.2.any used.contains) |>.map (·.1)
    out := out ++ s!"\n  {n.replacePrefix `Grue .anonymous} : {if hit.isEmpty then "none" else String.intercalate ", " hit}"
  logInfo out
