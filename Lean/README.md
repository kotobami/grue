# Grue — Lean 4 Formalisation

A machine-checked Lean 4 formalisation of the core argument (§§2.2–5.1), metatheoretic properties of Projection Analysis (§3.4), and worked examples and variants (§§3, 6, 7) from *Reducing the New Riddle to the Old: An Analysis of the Grue Paradox*.

## Overview

The project is written in pure Lean 4 (`v4.36.0`) with no external dependencies (such as Mathlib).

- **Main theorem (`Grue/Main.lean`)**: Consolidates the entire argument into a single theorem, `Grue.argument`, resting on five premises (see "What the main theorem says" below). It takes the output of the computable Projection Analysis function `analyze` directly, compares the projections of the two pruned trees, and shows without interruption that the remaining difference is the object of Hume's question. It holds identically in both the green–blue language and the grue–bleen language.
- **Temporal settings (`Grue/Time.lean`)**: Shows that the §2.2 setting—where the boundary is "examined before `t`" with `t ≥ o`—satisfies all five premises and thus falls out as a special case of the main theorem (`Setting.question`, `Setting.extendable`). `argument_in_time` states the main theorem in temporal terms, tracking how the lifespan unfolds as time advances. Settings using "is sampled" or "exists on Monday" as the boundary (§7) likewise satisfy all five premises (`sample_either_reading`, `monday_meets_premises`).
- **Non-vacuity and necessity of pruning (`Grue/Time.lean`, `Grue/Main.lean`)**: Witness models satisfy all five premises (`premises_are_possible`). Answering Hume's question never forces justification of the rival prediction (`answer_never_forces_rival`), whereas bypassing pruning causes the same answer to justify both incompatible predictions (`without_pruning`).
- **General theorem from pruning to reduction (`Grue/Variants.lean`)**: From the same five premises as the main theorem, covers arbitrarily compound predicates `X` and `Y` (mutually exclusive with `X`) and arbitrary boundaries (not necessarily temporal). Provided the formula under analysis is expanded in the adopted language, F1–F5 produce the same pruning in any order and the remaining difference is the object of Hume's question (`gruesome_returns`). The same theorem establishes both that `Σ⁺` arises from positive instances satisfying C2 and that the pruned tree itself has positive instances (C2 in the sense of §3.2.2). Grue (§4) and grue₂ (§7.1) share the same formula and differ only in how the boundary is read; both are instances (`grue₂_returns`). What matters is being a boundary, not whether it is a time `t` or a sample. When specifying the boundary extensionally, any extension containing the entire sample preserves Premises 1–4 (`Question.atBoundary`), yielding the riddle and pruning identically; whenever Premise 5 also holds for that extension (`Question.atBoundary_extendable`), the remaining difference likewise reduces to Hume's question.
- **General theorem for variants (`Grue/Analysis.lean` 4.8, `Grue/Variants.lean`)**: Formalises the opening thesis of §7 as a single theorem (`variant_returns`): the projection of a gruesome predicate is either subsumed under the projection of the mentioned predicate as a projection with a restricted projective class (restricted directly by the antecedent or via C3) or coincides with it, leaving only Hume's question. The three cases correspond to whether the inside-boundary restriction falls on the antecedent, on the consequent, or on neither. This covers `gruesome_returns` as well as gruesome antecedents and non-establishment pruning, all from the same five premises. The pruning-only results are `consequent_pruned` and `antecedent_pruned`.
- **General theorem for weakening in bad faith (`Grue/Analysis.lean` 4.7, `Grue/Variants.lean`)**: Defines weakening in bad faith solely from the §3.3.3 trigger (non-establishment of the added disjunct belongs to the setup) and derives from that trigger, together with the fact that the original content is observed, that nothing added survives and the result coincides with the unweakened projection (`weakening_in_general`). Both the original content and the added disjuncts may be arbitrarily compound (assuming a single-branch original tree, such as "apple → red"). In a projection scene, the fact that the original content is observed follows from C2, so the pruned projection coincides with the original (`weakening_coincides`). All examples in the paper (spaceship part, Freitag's Case 1) satisfy this trigger (`spaceship_is_malicious`, `case1_is_weakening`).
- **Worked variants (`Grue/Variants.lean`)**: Derives each §7 variant from the same five premises—varying only the formula, the boundary (examined before `t`, sampled, exists on Monday), and the reading of green/blue. Each variant is stated as a single theorem establishing that `Σ⁺` arises from C2, that F1–F5 yield the same pruned tree in any order, that the pruned tree has positive instances, and that its projection is either subsumed with a Humean remainder or coincides with the projection of the mentioned predicate (`emerose_returns`, `emerose₁_returns`, `emerose₂_coincides`, `operald_coincides`, `grue₂_returns`, `grueMon_returns`, `abduction_antecedent_returns`, `abduction_consequent_returns`). For Freitag's disjunctive riddle (§7.2), C1–C3 verdicts on the pruned reports are proved in full (`case1_verdict`, `case2_green_verdict`, `case2_blue_verdict`).
- **Metatheorems of Projection Analysis (`Grue/Pruning.lean`, `Grue/Overlay.lean`, `Grue/Unit.lean`, `Grue/Procedure.lean`)**: Proves termination, soundness, completeness, and uniqueness (including co-description, conjunctive overlay, and units), together with equivalence between the abstract procedure F1–F5 and the computable function `Grue.analyze` (`analyze_correct`).
- **Worked examples and counterexamples (`Grue/Examples.lean`, `Grue/Analysis.lean`, `Grue/Notes.lean`)**: Formalises the examples and boundary-condition counterexamples from §§3, 4, 6, and 7.
- **Axiom and dependency audit (`Audit.lean`)**: Verifies across all 527 hand-written theorems and 282 Lean-generated theorems that no `sorry` or custom axiom is used—only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## What the main theorem says

The argument rests on just five premises:

1. Green satisfies C1–C3 at the time of projection.
2. Green and grue are supported by the same evidence: every positive instance of green is also a positive instance of grue.
3. Green and blue are mutually exclusive.
4. Any instance whose colour is unsettled can be green or blue, whichever side of the boundary it lies on.
5. Even if every emerald inside the boundary is green, the emeralds outside the boundary may all be green or may include non-green ones (in the grue–bleen language, green becomes grue). Used only for conclusions 6 and 7.

The "boundary" is the condition "examined before `t`" in the definition of grue. Premise 2 is the condition for the riddle to be stateable; for this boundary, `t ≥ o` guarantees it (§2.2).

Premises 1–4 are the conditions for Goodman's question to arise. Premise 5 is the condition for Hume's question to arise, stating that whether green may be extended beyond the boundary is settled neither positively nor negatively by deduction. Premise 5 speaks only of green; conclusions 2–5 are what establish that this extension is also the difference left after pruning.

Nothing is assumed about what counts as an instance, whether colours of different instances are linked, whether colour changes over time, which instances are emeralds, or whether times are known by observation. Nor is `Σ⁺ = {Tx⁺}` an extra premise: it follows from premises 2 and 3 (`Question.inside`). "Emerald", "green", and "blue" are merely illustrative names: the antecedent content may be any predicate, green and blue any two mutually exclusive properties, and the boundary any other property.

Under these premises, all seven conclusions hold in either language (`argument`). Stated in the green–blue language with boundary "examined before `t`" (in the grue–bleen language, green and grue swap roles):

1. **Riddle (§2.2)**: Unpruned, both green and grue satisfy C1–C3, yet their predictions are incompatible (whenever there is an emerald not examined before `t`).
2. **Pruning (§4)**: Every positive instance lies in a positive-instance situation satisfying `Σ⁺ = {Tx⁺}`. Under that `Σ⁺`, the green report remains intact, while the grue report is pruned to `∀x(Ex → (Tx ∧ Gx))`.
3. **Lifespan (§4)**: The negative instances of this pruned tree are those emeralds settled not to be examined before `t`. While none exist, the pruned tree satisfies C1–C3; if even one exists, C3 fails.
4. **Subsumption (§4)**: Consequently, the pruned tree's projective class is restricted to the part of green's projective class up to `t`, where it says the same thing as green. It is therefore subsumed under the projection of green, and no conflicting predictions arise.
5. **Reduction (§5)**: The difference between the two projections is just extending green beyond `t`.
6. **Hume's question (§5)**: That difference is settled neither as true nor as false by what is known, even if every prediction of the pruned tree is granted; that is, it is neither established nor deducible.
7. **Closure in tandem (§5)**: Any answer to Hume's question justifies that difference as well.

Clauses 2–6 show that the difference is nothing more than this extension; clause 7 follows because that difference is part of green's projection.

In a temporal setting, clause 3 can be stated dynamically as time advances: before `t`, the pruned tree is projected if and only if green is; from `t` onwards, no undetermined instances remain, and any emerald not examined before `t` (the same condition as in clause 1) becomes a negative instance violating C3 (`argument_in_time`). The premises of this setting are packaged in `Setting`. Removing `t` and `t ≥ o` gives `Occasion`, used to verify the five premises for non-temporal boundaries (`Occasion.question`, `Occasion.extendable`).

## Built in as definitions

Three elements reflect the paper's philosophical stance and are built in as definitions rather than proved:

- **The Observedness Thesis (§3.2.2)**: Observation reports are read after removing what is hollow, and C1–C3 are tested on pruned reports rather than unpruned ones.
- **The ethics of formalisation (§3.1.3)**: Adopting a language means expanding the rival colour predicate in terms of one's own vocabulary.
- **Formulation of Hume's question (§5)**: Asking why an observed property may be ascribed to unexamined instances when doing so is neither a valid deduction nor granted by direct observation reports. Because observation reports are normalised by pruning first, pruning precedes Hume's question.

## Structure

For a detailed mapping between sections/claims of the paper and Lean theorems, see [PAPER_MAPPING.md](PAPER_MAPPING.md). For a first reading, `Grue/Main.lean` is the recommended entry point.

| File | Contents | Paper sections |
| --- | --- | --- |
| `Grue/Main.lean` | Main theorem: overview of the entire argument (`Question`, `argument`, `without_pruning`, `answer_never_forces_rival`) | §§2.2–5.1 |
| `Grue/Time.lean` | Temporal settings as a special case of the main theorem (`Setting`, `argument_in_time`, `premises_are_possible`) | §§2.2–5.1 |
| `Grue/Riddle.lean` | Setup of the Grue Paradox and conflict of predictions | §2.2 |
| `Grue/Pruning.lean` | Hollow schemas, general theory of pruning, and metatheorems | §3.1, §3.4 |
| `Grue/DNF.lean`, `Grue/Deletion.lean` | DNF representation and the deletion relation | §3.1.1 |
| `Grue/Overlay.lean`, `Grue/Unit.lean` | Co-description, conjunctive overlay, and units | §3.3.4, §3.4 |
| `Grue/Establish.lean` | Establishment (`⁺`), positive-instance situations (`Σ⁺`), and the third pruning phase | §3.3.3 |
| `Grue/Procedure.lean` | Decision procedure F1–F5 and uniqueness of its output | §3.3, §3.4 |
| `Grue/Calculator.lean`, `Grue/Decide.lean` | Computable Projection Analysis (`analyze`) and soundness/completeness | §3.3 |
| `Grue/Analysis.lean` | PA of grue, general pruning theorems for gruesome predicates (including gruesome antecedents), general theorem for weakening in bad faith, dependency conditions (one-way dependence, ethics of formalisation) | §2.2, §3.3.3, §4, §5.1, §7 |
| `Grue/Return.lean` | Two languages and reports, projective class, lifespan, subsumption, and reduction | §3.2, §§4–6.1 |
| `Grue/Examples.lean` | Worked examples from the paper | §3, §6, §7 |
| `Grue/Variants.lean` | General theorem from pruning to reduction, subsumption and reduction of variants, and verdicts on the disjunctive riddle (from the same five premises) | §2.2, §3.2.2, §3.3.3, §4, §5, §7 |
| `Grue/Notes.lean` | Supplementary propositions (whole-formula pruning, readings of undetermined instances, polyadic predicates, etc.) | §§2.1–7.4 |
| `Audit.lean` | Axiom audit across all theorems and component dependency check | §7.4 |

## Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands in this directory (`Lean/`). The required Lean toolchain `v4.36.0` is fetched automatically according to `lean-toolchain`.

```bash
# Build all modules and verify all proofs
lake build

# Audit axioms across all theorems and check component dependencies
lake env lean Audit.lean
```

`Build completed successfully` confirms compilation, and `Audit.lean` reports `0` theorems relying on axioms beyond Lean's standard three. The dependency table at the end of `Audit.lean` also confirms that `argument` depends on hollow schemas and the third pruning phase (§7.4); conjunctive overlay appears only because `analyze` handles co-description in general, though no co-description occurs in the formulae of §§4–5.1.
