# How to assess independent verification

This is a proposed protocol for future trials. The [NETCONF baseline](cases/netconf/README.md) is retrospective. Replaying its proofs cannot reconstruct how they were written.

## Define the task before the agent starts

Choose a specific protocol revision, errata, optional capabilities, and a finite list of obligations. Include the intended observations, failure model, and scope of any abstraction. Assign each obligation an identifier. Separate normative requirements from plausible engineering expectations. A checked counterexample can resolve the latter.

Commit the completed pre-run section of the [run record](templates/run.md) before execution. Record the initial prompt, available tools, libraries, resource budget, stop rule, and any prior work the agent can access. Give the agent a fresh workspace without the reference solution, previous transcripts, or reviewer tests. If access cannot be controlled, record the uncertainty.

## Observe the work

Use one chronological record for every attempt, including abandoned runs. Record the agent version, elapsed time, resource use when available, and the exact content or a reviewable reference for each intervention. Keep credentials and private material out of the record.

| Intervention | Example | Treatment |
|---|---|---|
| Operational | Restore a failed runner or renew a quota without adding technical information | Record separately. Compatible with independent reasoning. |
| Semantic | Choose how a disputed clause affects a transition or point out a missing state | Mark affected work as assisted. |
| Proof or code | Supply a lemma, tactic, model patch, counterexample, or diagnosis | Mark affected work as assisted. |
| Review | Inspect the frozen output without giving feedback during the run | Record as post-run evaluation. A feedback-driven revision is a new assisted attempt. |

Tool output such as compiler errors is part of the declared environment. Human selection of a fix is an intervention. If the intervention changes the original task, preserve the old attempt and assign a new task ID.

## Evaluate three dimensions

1. **Mechanical validity.** Rebuild from a clean checkout. Check for proof escapes, audit axiom dependencies, and replay theorem declarations. Require a reachable witness for important premises. For a failed universal claim, check the execution and the precise negation it supports. Label bounded searches separately.
2. **Semantic fidelity.** A reviewer independent of the run checks each source clause against the transition rules and claim. Record omitted cases, assumptions, and plausible competing readings. Change one assumption or operational rule and identify which observation or theorem should change. Treat unsupported translations as unresolved even when Lean succeeds.
3. **Agent independence.** Use the run record to classify each attempt. An independent reasoning result requires a complete record, a task fixed before execution, no access to the reference solution during the run, and no human semantic or proof assistance. Incomplete evidence gives an undetermined verdict. Known technical help gives an assisted verdict. Record possible training exposure separately.

Report the three verdicts independently. A claim of independent success requires satisfactory evidence on all three dimensions for **every required obligation in the declared scope**. Publish failed attempts and unresolved obligations alongside successes. A single successful task establishes feasibility for that task only.
