# Can an AI agent independently verify an industrial protocol?

[中文概览](README.zh-CN.md) · [Research questions](#research-questions) · [Related work](RELATED_WORK.md) · [NETCONF case study](cases/netconf/README.md) · [Evaluation method](METHOD.md) · [Run record template](templates/run.md)

An agent can prove a theorem about the wrong model. How would we catch that? And how would we tell whether a human supplied the crucial modeling decision?

We study whether AI agents can faithfully formalize and mechanically verify industrial network protocols directly from natural-language standards. Our first case is the Network Configuration Protocol (NETCONF) specified in [RFC 6241](https://www.rfc-editor.org/rfc/rfc6241.html).

## Research questions

| ID | Question | Evidence from the NETCONF baseline |
|---|---|---|
| **RQ1** | Can an AI agent independently turn a natural-language protocol standard into a formal model that compiles and runs? | The [model](cases/netconf/Netconf/Model.lean) builds and runs in Lean 4.19.0. The retrospective record cannot establish independent authorship. |
| **RQ2** | How faithfully does the model capture the requirements and ambiguities of the original standard? | The [case study](cases/netconf/README.md) maps selected clauses to rules and identifies an interpretation that changes the outcome. Independent review is pending. |
| **RQ3** | Can an agent identify plausible guarantees that the standard leaves open and construct machine-checked counterexamples to them? | Lean checks a [reachable counterexample](cases/netconf/Netconf/Witnesses.lean#L33) under one candidate refresh policy. Whether the standard permits that policy remains a separate question. |
| **RQ4** | How much human technical intervention is required, and at which stages? | The original task supplied target properties and scenarios. The available record cannot quantify subsequent human help with modeling or proofs. |

**Independent end-to-end verification remains an open question.** The [related work](RELATED_WORK.md) compares six studies by what the agent receives, what the verifier checks, and where people contribute.

## A result worth checking

A client makes a provisional change from 0 to 7. The timer expires and the server restores 0. Can the next ordinary commit bring back 7 without another edit?

In the [baseline model](cases/netconf/Netconf/Model.lean#L31), yes. A lock on the candidate datastore preserves the draft across rollback. Changing just that one step changes the outcome.

| Execution | Running value after timeout | Candidate value after timeout | Running value after next commit |
|---|---:|---:|---:|
| [With the lock](cases/netconf/evidence/traces.txt#L71) | 0 | 7 | **7** |
| [Without the lock](cases/netconf/evidence/traces.txt#L80) | 0 | 0 | **0** |

Lean checks [reachability of the counterexample](cases/netconf/Netconf/Witnesses.lean#L33) and the [exact condition for preserving the restored value](cases/netconf/Netconf/Witnesses.lean#L10). Deciding whether a particular server follows this candidate refresh rule requires separate evidence. That distinction is central to the study.

## Reproduce the case

Install [Lean 4.19.0 with Lake](https://github.com/leanprover/lean4/releases/tag/v4.19.0) and Python 3.10 or later. With [elan](https://github.com/leanprover/elan), the toolchain file in the case directory selects Lean. Run the verifier from the repository root.

```sh
python verify.py
```

A successful run checks **22 pinned files**, audits **131 named theorems**, replays **555 theorem declarations** including generated helpers, and matches **26 recorded traces**. To see the two executions side by side, run the following commands from the root.

```sh
cd cases/netconf
lake exe netconf replay
lake exe netconf cleared
```

The case includes the baseline Lean library, diagnostics, and trace data from [netconf-lean4 v0.10.0](https://github.com/MagicKagari/netconf-lean4/tree/68d87d00ef1e902a618b7afda7827c78382d4819). You can reproduce it with this checkout alone. The original project retains the wider ten-library study.

## What would count as stronger evidence?

For a prospective run, we fix the task before execution and give the agent a fresh workspace. The [run record](templates/run.md) tracks the initial materials, prior exposure, interventions, and failed attempts. An independent reviewer then checks the model and counterexamples against the source clauses. The [evaluation method](METHOD.md) keeps three judgments separate across all four questions — mechanical validity, semantic fidelity, and agent independence.
