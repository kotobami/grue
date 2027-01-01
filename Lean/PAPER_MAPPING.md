# Paper-to-Lean Mapping

This document maps each claim and concept in *Reducing the New Riddle to the Old: An Analysis of the Grue Paradox* to its corresponding definition or theorem in the `Grue` directory.

"Computation" denotes a proof verified by Lean through direct evaluation of the definitions (e.g. `decide`).

## 1. Files

| File | Contents | Paper |
| --- | --- | --- |
| `Main.lean` | Main theorem: the entire argument in a single theorem (recommended starting point) | §§2.2–5.1 |
| `Time.lean` | Temporal settings as a special case of the main theorem | §§2.2–5.1 |
| `Riddle.lean` | The riddle itself | §2.2 |
| `Pruning.lean` | General theory of pruning and metatheorems | §3.1, §3.4 |
| `DNF.lean`, `Deletion.lean` | Representation of formulae and the deletion relation | §3.1.1 |
| `Overlay.lean`, `Unit.lean` | Co-description, conjunctive overlay, and units | §3.3.4, §3.4 |
| `Establish.lean` | `⁺`, `Σ⁺`, and the third pruning phase | §3.3.3 |
| `Procedure.lean` | Procedure F1–F5 and uniqueness of its verdicts | §3.3, §3.4 |
| `Calculator.lean`, `Decide.lean` | Computable Projection Analysis | §3.3 |
| `Analysis.lean` | PA of grue, general pruning theorems for gruesome predicates (including gruesome antecedents), and general theorem for weakening in bad faith | §2.2, §3.3.3, §4, §5.1, §7 |
| `Return.lean` | Two languages and reports, projective class, lifespan, subsumption, and reduction | §3.2, §§4–6.1 |
| `Examples.lean` | Verification of worked examples from the paper | §3, §6, §7 |
| `Variants.lean` | General theorem from pruning to reduction, subsumption and reduction of variants, and verdicts on the disjunctive riddle | §2.2, §3.2.2, §3.3.3, §4, §5, §7 |
| `Notes.lean` | Supplementary propositions, boundary-condition checks, and polyadic predicates | §§2.1–7.4 |

## 2. How Concepts in the Paper Are Formalised

| Term in the paper | Formalisation in Lean | Identifier |
| --- | --- | --- |
| Γ-equivalent | Same truth value in every valuation satisfying Γ; equivalent to universal equivalence across all structures and individuals (`gequiv_iff_all_structures`) | `GEquiv` |
| Established (`X⁺`) | Imposes only the law that no positive-instance situation is inconsistent | `Plus` |
| Established (computational) | `X` holds across all remaining epistemic possibilities; satisfies the consistency law (`Situation.toPlus`), and for grue yields the same verdict (`clash_from_consistency`) | `Situation` |
| Adoption (`X`) | Determined per cell pair, imposing only "if adopted, then established" | `Report`, `Model₃` |
| Antecedent content (being an emerald) | Any predicate; "emerald" is purely illustrative | `State.E`, `Occasion.E` |
| Premises of the main theorem | Five premises: green satisfies C1–C3; every positive instance of green is a positive instance of grue; green and blue are mutually exclusive; any instance whose colour is unsettled can be green or blue on whichever side of the boundary it lies; even if every emerald inside the boundary is green, those outside may all be green or may include non-green ones (green becomes grue in the grue–bleen language) | `Question`, `State.incompatible`, `Question.Extendable` |
| Possible situation (main theorem) | Specifies which instances are emeralds, inside the boundary, green, or blue, with green and blue mutually exclusive; leaves instance type and boundary open | `State` |
| Projection scene (main theorem) | What is known at the time of projection plus the actual situation, imposing no structure on what is known | `Scene` |
| Positive / negative instance (main theorem) | Instance settled to be an emerald and green (or not green); defined analogously for any report | `Scene.Positive`, `Scene.Negative` |
| Undetermined instance (main theorem) | Emerald not settled to be either a positive or a negative instance; their totality is the projective class | `Scene.Undetermined` |
| Projection commitments (main theorem) | Existence of undetermined and positive instances, absence of negative instances | `Scene.Projected` |
| Projection scene (temporal) | Antecedent content, actual situation, time of projection `o`, and projection of green at `o`; satisfies the main theorem's premises for any harmless boundary (`Occasion.question`, `Occasion.extendable`) | `Occasion` |
| Temporal setting | Projection occasion plus boundary time `t` with `t ≥ o` | `Setting` |
| Possible situation (temporal) | Specifies examination times, existence times, and green/blue (mutually exclusive) | `World` |
| Settled truth value | Holds uniformly across all situations compatible with what is known (in temporal settings, with experience so far) | `Settled` |
| Undetermined instance (temporal) | Individual satisfying the antecedent whose truth value is unsettled; their totality is the projective class | `Undetermined` |
| Prediction subject to Hume's question | Prediction neither established by experience nor deducible from it | `Humean` |
| Adopting a language | Choosing the mentioned colour predicate and expanding the rival predicate in terms of it | `Language` |
| Unpruned report | Consequent content read as written | `State.written`, `asWritten` |
| Pruned report (pruned tree) | Direct reading of `analyze`; invariant across all execution orders of F1–F5 (`outHolds_iff_run`) | `State.pruned`, `afterPruning` |
| Gruesome consequent content | Formula equivalent to "(inside boundary ∧ X) ∨ (outside boundary ∧ Y)", with `X` and `Y` mutually exclusive and `𝒜` silent on the boundary | `GruesomeForm` |
| Non-establishment belongs to the setup | Not established in any positive-instance situation matching the setup; follows from being unobserved, having non-possession established, or being analytically impossible (`Unconfirmed.of_notEst`, `Unconfirmed.of_est`, `Unconfirmed.of_impossible`) | `Unconfirmed` |
| Weakening in bad faith | Adding as a disjunct a property whose non-establishment belongs to the setup, where added disjuncts are those standing upon entry to the third pruning phase that were not standing in the original tree | `Malicious`, `Standing`, `Added` |
| Original content is observed | Some positive-instance situation matching the setup establishes both antecedent and consequent content; follows from C2 in a projection scene (`FromPositives.observed`) | `Observed` |
| Single-branch non-vacuous original tree | Single antecedent cell and single consequent cell (e.g. "apple → red"), and not tautologous (unlike "red ∨ ¬red") | `OneBranch`, `Says` |
| Surviving vs. added content | Antecedent or consequent content entails `P ∨ N`, where `P` is the content to keep, `N`'s non-establishment belongs to the setup, and no disjunct straddles `P` and `N`; proved for all gruesome predicates (`GruesomeForm.splits`) | `Splits` |
| No straddling disjunct | Every disjunct entailing `P ∨ N` entails either `P` or `N` alone | `Separable` |
| `Σ⁺` arising from positive instances | Green has positive instances (C2), and for every positive instance what is settled forms a positive-instance situation satisfying every row of `Σ⁺` and establishing the positive-instance content | `FromPositives` |
| Pruned tree has positive instances (C2) | Some instance is settled to satisfy an antecedent cell together with some consequent cell; coincides with §3.2.1 when the antecedent remains "emerald" | `HasPositiveOf` |
| Pruned tree is `∀x(a → d)` | Every execution order of F1–F5 leaves the single cell pair `(a, d)`, with `Σ⁺` arising from C2 and the pruned tree itself having positive instances | `PrunedTo` |
| Interpretation of symbols | `𝒜` is analytically true, the boundary symbol means "inside the boundary", `X` means the mentioned property, and the antecedent cell means "emerald" (possibly restricted to inside the boundary); nothing is required of `Y` | `ReadsAs` |
| Interpretation of symbols (general) | Surviving branch's antecedent cell means "emerald" and surviving consequent means "green", each optionally restricted to inside the boundary (antecedent restricting the projective class directly, consequent via C3); nothing is required of added content | `ReadsBranch`, `Limit` |
| Projective class effectively restricted by C3 | Undetermined instances minus those that would be negative instances regardless of colour | `Scene.projection`, `EffectiveClass` |
| Projection of a pruned tree (pruned antecedent) | Projective class defined identically even when the antecedent is no longer "emerald"; agrees with the main theorem when it is (`Scene.projectionOf_emerald`) | `Scene.projectionOf`, `branchOf` |
| Harmless boundary (temporal) | Property settled to hold of all examined instances and independent of colour (e.g. "examined before `t`", "sampled", "exists on Monday") | `HarmlessBoundary` |
| Exists on Monday (temporal) | Exists at some Monday time; "exists on a non-Monday" (§7.2) is not restricted to its negation and may be any property | `OnMonday` |
| Projection with restricted projective class / subsumption | Range is a subset of the original projection's range, saying the same thing there | `Restricts` |
| Reduction of the question | Projective class is restricted to inside the boundary, subsumed under the projection of the mentioned predicate, leaving only extending the mentioned predicate beyond the boundary—which is Humean and closes in tandem with any answer | `ReturnsToHume` |
| Subsumed or coincides | Reduction holds if the inside-boundary restriction falls on the antecedent or consequent; otherwise the projection coincides with the projection of the mentioned predicate in both range and content | `SubsumedOrSame`, `Coincides` |
| Extending to the projective-class difference | Portion of the original projection lying outside the restricted projection's range | `Projection.beyond`, `Question.difference`, `Setting.difference` |
| Extending green beyond `t` | Emeralds not examined before `t` (outside the boundary) are also green | `State.extension`, `ExtendBeyond`, `Setting.extension` |
| Predicate known to apply only to the sample (Freitag) | Which balls belong to the sample and which do not is known, with balls both inside and outside; neutral between rigid and descriptive readings | `KnownSample` |
| Two readings of "sampled" (§7.1) | Both rigid specification of individuals and satisfaction of "Sample(x)" apply to the sample and nothing else in every compatible situation (`sample_either_reading`) | `FitsSample` |
| Known which objects are emeralds (balls) | Not among the main theorem's premises; used only to show that grue₂'s pruned tree fails C1 and C3 and that "sampled or blue" is unprojectible | `KindKnown` |
| Unexamined-sample scene (Freitag Case 1) | Drawn and undrawn balls exist, with no ball's colour settled; no predicate plays the role of `X` in §2.2 (satisfying C1–C3), so the main theorem does not apply, though Premise 4's colour freedom is retained | `UnexaminedSample` |
| Unordered pair | Binary-predicate instance identifying `(x, y)` with `(y, x)` | `Couple`, `couple`, `onCouple` |
| Hume's question answered | Whenever a pruned report satisfies C1–C3, ascribing it to any sub-region of its projective class is justified provided it is Humean; in temporal settings, C1–C3 is replaced by all observed instances conforming to the report | `Scene.Answered`, `HumeAnswered`, `Setting.Answered` |

## 3. Claims

| Paper | Claim | Lean identifier(s) | Kind |
| --- | --- | --- | --- |
| §§2.2–5.1 | Entire argument: from five premises, derives riddle, pruning, lifespan, subsumption, reduction, Hume's question, and closure in both languages | `argument` | Proof |
| §§2.2–5.1 | Witness satisfying all five premises | `premises_are_possible` | Proof |
| §2.2 | Setting with boundary "examined before `t`" and `t ≥ o` satisfies all five premises; `t ≥ o` guarantees shared evidence | `Setting.question`, `Setting.extendable` | Proof |
| §§2.2–5.1 | Main theorem in temporal terms, tracking lifespan over time | `argument_in_time`, `setting_is_possible` | Proof |
| §5 | Answering Hume's question never forces justification of the rival prediction | `answer_never_forces_rival` | Proof |
| §5, §7.4 | Bypassing pruning causes the same answer to justify both incompatible predictions | `without_pruning` | Proof |
| §2.1 | Extension to polyadic predicates: taking `n`-tuples as instances applies the main theorem directly (`∀x∀y(Mxy → Lxy)`) | `pair_hypothesis`, `argument_for_relations`, `argument_for_pairs`, `pairs_are_possible` | Proof |
| §2.1 | "Married couples love one another": symmetric predicates may take unordered pairs `{a, b}` as instances, and the main theorem applies directly | `couple_hypothesis`, `couple_comm`, `argument_for_couples`, `couples_are_possible` | Proof |
| §2.1 | `(a, b)` and `(b, a)` may also be counted as distinct linked instances; all five premises can still be satisfied | `linked_pairs_are_possible` | Proof |
| §2.2 | Green and grue agree on the evidence | `same_evidence` | Proof |
| §2.2 | `t ≥ o` is required | `boundary_needed` | Proof |
| §2.2 | Placing any predicate in the `Y` slot allows predicting anything | `arbitrary_prediction` | Proof |
| §2.2, §4 | Same pruning for any atomic `Y` mutually exclusive with `X` | `gruesome_survivors`, `gruesome_survivor_exists` | Proof |
| §2.2, §4 | Same result for compound `X` and `Y` (when `𝒜` is silent on the boundary) | `gruesome_in_general` | Proof |
| §2.2, §4, §5, §7 | General theorem from pruning to reduction: for compound `X`, `Y` and arbitrary boundaries, `Σ⁺` arises from positive instances, F1–F5 agree in any order, and the difference is Humean | `gruesome_returns` | Proof |
| §2.2, §4, §5, §7.1 | Instance: grue (§4) and grue₂ (§7.1) share the same formula and differ only in boundary reading | `grue₂_returns` | Proof |
| §2.2, §7.1 | The riddle arises for any boundary: unpruned reports satisfy C1–C3 on green's evidence and conflict whenever an emerald lies outside the boundary | `argument` (1) | Proof |
| §2.2, §7.1, §7.2 | Shared evidence between green and a gruesome predicate is equivalent to every positive instance of green being established as inside the boundary, regardless of what is conjoined with blue | `same_evidence_iff` | Proof |
| §2.2, §3.1.3 | Every surviving disjunct is either restricted to inside the boundary or an unexpanded gruesome predicate | `survivor_limited_or_gruesome`, `compound_Y_survives` | Proof, computation |
| §2.2, §3.3.1 | Mutual exclusivity of `X` and `Y` cannot be dropped: if `Y = X`, the formula is merely a case split of green with no lifespan | `case_split_green_is_green` | Computation |
| §2.2, §3.1.3 | Expanding an unexpanded predicate yields pruning; an independent predicate unlinked to the boundary in `𝒜` is pruned as is | `compound_Y_expanded`, `compound_Y_pruned` | Computation |
| §2.2 | In the consequent, mutual exclusivity is indispensable: a `Y` entailing `X` (e.g. dark green) survives under `Σ⁺ = {Tx⁺}` alone, unless its non-establishment is also in the setup | `special_case_survives` | Computation |
| §2.2, §7, §7.3 | Regardless of `Y`, every surviving antecedent or consequent entails `X` | `arbitrary_outside_pruned` | Proof |
| §2.2 | The two hypotheses conflict (when an emerald is not examined before `t`) | `argument` (1), `conflict`, `no_conflict_without_new_instance` | Proof |
| §3.1.1 | Definition and examples of hollow schemas | `HollowSchema`, `hollow_schema_examples` | Definition, computation |
| §3.1.1 | `person ∨ male ∨ female` has two co-description terms | `person_terms` | Proof |
| §3.1.1 | Deletion is the same whether done one step at a time or in bulk; deletion-minimality can be checked one step at a time | `deletesEq_iff_steps`, `one_at_a_time_suffices` | Proof |
| §3.1.1, §3.4 | Condition (III) is necessary: (I) and (II) alone allow order-dependent endpoints | `condition_III_needed` | Proof |
| §3.1.2 | Examples `corgi ∧ dog` and `A ∨ B` | `corgi_dog`, `to_A_or_B` | Computation |
| §3.1.2 | Under co-description, pruning halts without reaching any co-description term | `PruningFrame.coDescribed_never_reaches_term` | Proof |
| §3.1.3, §6.1 | Role of the ethics of formalisation: writing grue as a primitive predicate prevents pruning | `primitive_grue_unpruned` | Computation |
| §3.1.5 | Mutual translatability between trees and positive-instance content (with at least one consequent cell) | `graft_cellPairs` | Proof |
| §3.2.1 | Projection commitments and projective class | `Scene.Projected`, `Commitments`, `exactly_one_of_three` | Definition, proof |
| §3.2.2 | C2 holds for the pruned tree: both pruned reports have positive instances at the time of projection | `pruned_has_positive` | Proof |
| §3.2.2, §7 | Same for the general reduction theorems and every §7 variant (Freitag Case 1 & Case 2 appear under §7.2): positive instances of the mentioned predicate serve as positive instances of the pruned tree | `gruesome_returns`, `variant_returns`, `emerose_returns`, `emerose₁_returns`, `emerose₂_coincides`, `operald_coincides`, `grue₂_returns`, `grueMon_returns`, `abduction_antecedent_returns`, `abduction_consequent_returns` | Proof |
| §3.2.2 | "Did not see a cat, yet saw a dog or a cat" reduces to "saw a dog" | `cat_not_seen` | Computation |
| §3.3.1, §3.3.2 | Examples of the first and second pruning phases (the latter is not pruned in the first phase) | `case_split`, `corgi_friendly`, `corgi_friendly_not_in_first_phase` | Computation |
| §3.3, §7.4 | Role of phase order: using `Tx⁺` as `Tx` before the third pruning phase prunes grue to plain green, erasing its lifespan | `sigma_too_early_erases_lifespan` | Computation |
| §3.3.3 | Everything settled by experience for a positive instance forms a positive-instance situation | `settled_situation` | Proof |
| §3.3.3 | No positive-instance situation is inconsistent | `Plus.not_both` | Proof |
| §3.3.3 | Contrapositive (if not established, then not adopted) | `Report.contrapositive` | Proof |
| §3.3.3 | Neither `X` nor `¬X` need be established | `both_unestablished_possible` | Proof |
| §3.3.3 | One-way dependence is necessary | `two_way_would_erase_lifespan`, `one_way_keeps_lifespan` | Proof |
| §3.3.3 | Spaceship-part examples (consequent, antecedent, and via `𝒜`) | `weakening_consequent`, `weakening_antecedent`, `weakening_analytic` | Computation |
| §3.3.3 | Without establishment or analytic incompatibility, no pruning occurs; pruning is grounded in the setup | `weakening_needs_setup` | Computation |
| §3.3.3, §7.2 | General weakening in bad faith: from the trigger and the fact that the original content is observed, weakening leaves the result unchanged in any order (antecedent, consequent, or both, for single-branch trees) | `weakening_in_general` | Proof |
| §3.3.3 | Nothing added survives: for any number of added disjuncts and branches, every surviving cell pair also survives in the original projection | `added_pruned` | Proof |
| §3.3.3 | Non-interaction follows from the trigger: any disjunct absorbing the original content is itself established (e.g. adding "red and not sweet" to "red and sweet") | `absorbing_is_confirmed`, `merged_is_confirmed` | Proof, computation |
| §3.3.3 | The trigger is decidable; all spaceship-part examples satisfy it (unobserved, non-possession established, analytically incompatible) | `maliciousB_iff`, `spaceship_is_malicious`, `spaceship_undone`, `spaceship_any_writing` | Proof, computation |
| §3.3.3 | The third pruning phase consists solely in eliminating cell pairs whose non-establishment belongs to the setup | `clash_iff_unconfirmed`, `run_iff_standing` | Proof |
| §3.3.3 | Trigger evaluated on standing disjuncts: adding "non-red spaceship part" to "red" leaves "spaceship part" as the standing added disjunct | `trigger_on_standing` | Computation |
| §3.3.3 | When an original branch is covered by other disjuncts and removed earlier, nothing added still survives | `covered_by_two` | Computation, proof |
| §3.3.3, §7 | General pruning theorems for added content (consequent, antecedent), preserving the original content | `consequent_pruned`, `antecedent_pruned`, `consequent_kept` | Proof |
| §3.3.3, §7 | Pruned projection of weakening in bad faith coincides with the original projection (single-branch trees, arbitrarily compound content; that the original content is observed follows from C2) | `weakening_coincides`, `FromPositives.observed` | Proof |
| §3.3.3, §7 | Instance: adding an unestablished property (e.g. "spaceship part") to "all emeralds are green", without using boundary premises | `weakening_is_instance` | Proof |
| §3.3.3, §7.2 | Non-establishment pruning requires conjunction elimination; GrueMon with `(¬Bx)⁺` does not | `Report.not_adopt_of_not_est`, `unconfirmed_needs_part`, `grueMon_needs_part`, `grueMon_by_not_blue` | Proof |
| §3.3.3 | The third pruning phase consists solely in removing cell pairs inconsistent with Γ | `thirdPhase_by_hollow_schemas` | Proof |
| §3.3.3 | Formally, projectibility is open to both green and grue before pruning | `argument` (1), `unpruned_projected`, `written_projected` | Proof |
| §3.3.4 | Conjunctive overlay is equivalent to the conjunction of co-description terms | `overlay_iff_all_terms` | Proof |
| §3.3.4 | Examples `person ∨ male ∨ female` and `bachelor` | `person_overlay`, `bachelor_unmarried_man` | Computation |
| §3.3.4 | Splitting an overlay conjunction reverts to a choice rejected by (III) | `terms_return_if_split`, `splitting_gives_up` | Proof |
| §3.3.4 | Mixed splits cutting across two names are also disallowed (extra example) | `mixed_split` | Computation |
| §3.3.4 | Units remain intact under subsequent whole-formula pruning (extra example) | `unit_appears`, `unit_meets_ordinary_case` | Computation |
| §3.4 | Termination | `terminates`, `exists_halted` | Proof |
| §3.4 | Soundness | `sound`, `sound_only_hollow`, `overlay_equiv` | Proof |
| §3.4 | Completeness: no hollow element remains in a core formula | `complete`, `whole_complete` | Proof |
| §3.4 | Uniqueness (without co-description): every halting formula is the core formula | `confluent`, `IsCore.halts_at` | Proof |
| §3.4 | Uniqueness (with co-description): individual case pruning also yields a unique result | `overlay_path_independent`, `single_halts` | Proof |
| §3.4 | Under co-description, the co-description terms are invariant across all halting endpoints | `PruningFrame.coDescribed_terms_invariant` | Proof |
| §3.4 | Every overlay conjunction contains a case of each co-description term and cannot be deleted wholesale | `overlay_contains_case_of_each_term`, `overlay_no_deletion` | Proof |
| §3.4 | In the absence of units, unit-aware overlay coincides with plain overlay | `overlayU_noUnits` | Proof |
| §3.4 | Termination, soundness, completeness, and uniqueness hold in the presence of units | `unit_pruning`, `overlayU_equiv`, `overlayU_path_independent` | Proof |
| §3.4 | Nothing further can be deleted after overlay, and overlay is not repeated | `overlay_is_final` | Proof |
| §3.4 | Verdicts of F1–F5 are unique | `run_exists`, `run_unique` | Proof |
| §3.4 | `analyze` matches F1–F5, is order-independent, and records `△`-linked names accurately | `analyze_correct`, `analyze_order_free`, `analyze_names` | Proof |
| §3.4 | With co-description, halting endpoints may differ by order | `halted_may_differ` | Proof |
| §3.4 | `person` and `male ∨ female` are distinguished despite equivalence | `person_vs_male_or_female` | Proof |
| §3.4 | A pruned tree may be strictly stronger or strictly weaker than the original | `pruned_strictly_stronger`, `pruned_strictly_weaker` | Proof |
| §4, §7.2 | Derivation of `Σ⁺ = {Tx⁺}` from shared evidence and mutual exclusivity of green and blue | `Question.inside`, `argument` (2) | Proof |
| §4 | Derivation of `Σ⁺ = {Tx⁺}` in temporal settings from experience and `t ≥ o` | `sigma_from_experience` | Proof |
| §4 | No pruning occurs in F2 or F3 | `F2_ante`, `F2_cells`, `F2_cons`, `F3_cells`, `F3_cons` | Proof |
| §4 | Cell pair 2 is inconsistent with Γ, reducing `1 ∨ 2` to `1` | `pair₂_not_adopted`, `pair₂_clash`, `F4` | Proof |
| §4 | Pruned tree is `∀x(Ex → (Tx ∧ Gx))` regardless of execution order | `grue_pruned`, `grue_run` | Computation, proof |
| §4 | Green report remains intact regardless of execution order | `referent_unpruned`, `referent_run` | Computation, proof |
| §4 | Negative instances of the pruned tree are emeralds settled to lie outside the boundary; C1–C3 hold while none exist and C3 fails as soon as one exists | `argument` (3) | Proof |
| §4 | Post-`t` instances inevitably become negative instances | `lifespan_after` | Proof |
| §4 | The pruned tree is a projection of green with a declared lifespan ending at `t` | `life_limited`, `lifespan` | Proof |
| §4 | Violates C3 once `t` passes (when an emerald is not examined before `t`, the same condition as the riddle) | `expired_breaks_C3` | Proof |
| §4 | The projective class is effectively restricted by C3 to the part up to `t` | `argument` (4), `effective_class_pruned` | Proof |
| §4 | Excluded instances can never be positive instances and inevitably become negative instances once settled | `excluded_breaks_C3` | Proof |
| §4 | Subsumed under the projection of green as a projection with a restricted projective class; no conflicting predictions arise | `argument` (4), `pruned_restricts`, `Restricts.subsumed` | Proof |
| §5 | The demand for a criterion favouring universal green reduces to asking why green may be extended beyond `t` | `argument` (5), `beyond_is_extension` | Proof |
| §5 | That question is Hume's question | `argument` (6), `extension_is_humean` | Proof |
| §3.2.1, §5 | Undetermined instances are precisely those antecedent instances for which prediction is Humean | `undetermined_iff_humean` | Proof |
| §5 | Answering Hume's question closes the gap in tandem | `argument` (7) | Proof |
| §5.1 | Formalisation and pruning of green in the grue–bleen language; the pruned trees of both languages coincide | `green_in_GB'`, `same_property_other_language`, `pruned_trees_coincide` | Proof |
| §5.1 | Reduction occurs isomorphically across languages | `argument` (holds for both languages) | Proof |
| §5.1 | Verdicts attach to expressions rather than properties | `not_a_function_of_property` | Proof |
| §6.1 | Written with primitive predicates, neither report is pruned | `both_primitive_unpruned` | Computation |
| §6.1 | Language choice is not decided by PA; the extensions of the two languages conflict | `rival_is_the_other_language`, `extensions_conflict` | Proof |
| §6.1 | Under mutual mention, no colour term can be fully expanded | `mutual_reference_never_bottoms_out` | Proof |
| §6.2 | Examples `male ∨ female` and the male-only facility | `male_or_female_unpruned`, `male_only_facility` | Computation |
| §7 | Opening thesis: every gruesome projection is either subsumed under the projection of the mentioned predicate (restricted directly by the antecedent or via C3) or coincides with it, leaving only Hume's question; covers gruesome antecedents and non-establishment pruning from the same five premises (instantiating emerose, emerose₁, emerose₂, Operald, grue₂, GrueMon, and antecedent abduction) | `variant_returns`, `subsumed_or_same` | Proof |
| §7 | With a gruesome antecedent, every surviving antecedent is restricted to inside the boundary, restricting the projective class without relying on C3 | `gruesome_antecedent` | Proof |
| §7 | Restricting the projective class via C3 or directly via the antecedent yields the same range, subsumption, and Humean remainder | `consequent_returns`, `antecedent_returns`, `limited_class` | Proof |
| §3.2.1, §3.3.3, §7 | `Σ⁺` arises from C2 positive instances; under shared evidence, `Σ⁺` states that positive instances lie inside the boundary | `Scene.fromPositives`, `Question.fromPositives` | Proof |
| §7 | Pruning of variant formulae (`emerose`, `emerose₁`, `emerose₂`, `operald`) | `emerose`, `emerose₁`, `emerose₂`, `operald` | Computation |
| §7 | `Σ⁺` arises from C2, pruning restricts the projective class directly via the antecedent, and the remainder is Humean | `emerose_returns`, `emerose₁_returns` | Proof |
| §7 | `Σ⁺` arises from C2, and the pruned tree coincides with the projection of the mentioned predicate | `emerose₂_coincides`, `operald_coincides` | Proof |
| §7.1 | Pruning of grue₂ | `grue₂` | Computation |
| §7.1 | `Σ⁺ = {Lx⁺}` arises from C2, pruning restricts the projective class to the sample boundary, and the remainder is Humean | `grue₂_returns` | Proof |
| §7.1 | Both rigid and descriptive readings of "sampled" satisfy all five premises (the latter coincides with §4 at `t = o`) | `sample_either_reading` | Proof |
| §7.1 | Any extension containing the sample satisfies Premises 1–4 (yielding the riddle and pruning), and reduces to Hume's question whenever Premise 5 also holds for it | `Question.atBoundary`, `Question.atBoundary_extendable` | Proof |
| §7.1 | grue₂'s pruned tree has positive instances (C2) yet projects nothing; under `KindKnown`, C1 and C3 both fail (as in §4 at `t = o`) | `grue₂_only_C2` | Proof |
| §3.2.1, §7.1 | Whether the pruned tree satisfies C1–C3 at the time of projection depends on the choice of boundary, since any emerald settled to lie outside is a negative instance | `argument` (3) | Proof |
| §7.2 | Disjunctive riddle: "sampled or green" and "sampled or non-green" conflict when unsampled balls exist, yet sampled balls are positive instances of both | `disjunctive_riddle` | Proof |
| §7.2 | Pruning of Freitag's Case 1 and Case 2 | `case1`, `case2` | Computation |
| §7.2 | Case 1 disjunctive hypotheses are instances of weakening in bad faith; however written, only "sampled" survives | `case1_is_weakening`, `case1_any_writing` | Computation, proof |
| §7.2 | Case 1 verdict: unpruned, all three satisfy C1–C3, yet under `Σ⁺ = {¬(Gx⁺), ¬((¬Gx)⁺)}` all collapse to "sampled", failing C1 and C3 | `case1_verdict`, `unexamined_sample_is_possible` | Proof |
| §7.2 | Case 2 verdict: `Σ⁺ = {Gx⁺}` arises from positive instances; "sampled or green" survives unpruned, satisfies C1–C3, and predicts the same as green; "sampled or blue" collapses to "sampled" and is unprojectible under `KindKnown` | `case2_sigma`, `case2_green_verdict`, `case2_blue_verdict` | Proof |
| §7.2 | Pruning of GrueMon (non-establishment of blue suffices; establishment of Monday existence alone does not prune) | `grueMon`, `grueMon'`, `grueMon_needs_color` | Computation |
| §7.2 | GrueMon riddle (conflicts with green when an emerald does not exist on Monday) | `grueMon_conflict` | Proof |
| §7.2 | GrueMon's `Σ⁺` arises from C2; the pruned tree is subsumed under green restricted to "exists on Monday", leaving a Humean remainder ("exists on a non-Monday" may be any property) | `grueMon_returns` | Proof |
| §7.2 | If all sampled emeralds were examined on Monday and are green, all five premises hold with "exists on Monday" as the boundary | `monday_meets_premises`, `grueMon_is_possible` | Proof |
| §7.2 | Whether an unexamined emerald exists on Monday is unsettled | `unseen_monday_open` | Proof |
| §7.2 | Tamara: once framed on shared evidence (Premise 2), the sample's examination before `t` is a presupposition of the problem, yielding `Σ⁺ = {Tx⁺}` and the same formalisation as §4 | `Question.inside`, `grue_pruned`, `argument` | Computation, proof |
| §7.3 | Abduction riddle: for instances not examined before `t`, a gruesome antecedent abduces arbitrary properties from `Wc`, and a gruesome consequent abduces `Cc` from arbitrary properties | `abduction_riddle` | Proof |
| §7.3 | Pruning of abduction (antecedent and consequent) | `abduction_antecedent`, `abduction_consequent` | Computation |
| §7.3 | `Σ⁺` arises from C2, nothing is abduced for instances not examined before `t`, and the remaining difference is Humean | `abduction_antecedent_returns`, `abduction_consequent_returns` | Proof |

## 4. Supplementary Propositions (`Notes.lean`, `Examples.lean`, `Return.lean`)

| Contents | Lean identifier(s) | Kind |
| --- | --- | --- |
| "Examined before `t`" is harmless on the evidence | `riddle_needs_examined`, `examined_is_harmless`, `grue_pruned_from_same_evidence` | Proof, computation |
| Tautologies are normalised by definition and pruning | `pruning_keeps_the_report`, `tautology_is_normalised`, `tautology_alone_reports_nothing`, `person_report` | Proof |
| Establishment and adoption are distinct | `corgi_report`, `two_way_would_erase_lifespan` | Proof |
| Cell pair 2 is pruned directly from the definitions | `pair₂_not_adopted`, `Report.not_adopt_of_not_est`, `clash_from_consistency`, `unconfirmed_needs_part` | Proof |
| Reduction means the difference between the two projections is just extending green beyond `t` | `Restricts.splits`, `beyond_is_extension` | Proof |
| The written form fixes the language | `written_form_fixes_language` | Proof |
| "Dog or cat in the dark" (application of §6.2), with consistency of its `Σ⁺` | `dogcat_by_accident`, `dogcat_consistent`, `dogcat_not_projected`, `dogcat_as_animal`, `silent_setup_prunes_nothing` | Computation, proof |
| Whole-formula pruning gives the same result for grue | `grue_from_the_whole`, `corgi_dog_or_friendly`, `analyzeWith_paper` | Computation |
| Difference between the pruned tree read literally as a sentence and the restricted projection is "all emeralds are examined before `t`" | `pruned_iff_restricted_and_all_examined` | Proof |
| Comparison of readings of undetermined instances (unsettled vs. unexamined) | `narrow_agrees_on_green`, `narrow_reading_outlives_t` | Proof |
| Properties of the projective-class restriction: language-invariant, agrees with `ExpiryClass` in §4, whereas `ExpiryClass` does not narrow GrueMon | `colour_in_either_language`, `expiry_agrees`, `expiry_misses_monday` | Proof |
| Applying the projective-class definition to a colour-blind consequent | `colourless_content` | Proof |
| Units merging with ordinary cases are independent of disjunct order | `unit_meets_ordinary_case` | Computation |
