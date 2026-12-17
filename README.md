# Can an AI agent independently verify an industrial protocol?

[中文概览](README.zh-CN.md) · [NETCONF case study](cases/netconf/README.md) · [Evaluation method](METHOD.md) · [Run record template](templates/run.md)

An agent can prove a theorem about the wrong model. How would we catch that? And how would we tell whether a human supplied the crucial modeling decision?

This repository studies three questions separately. The first case uses the Network Configuration Protocol (NETCONF) from [RFC 6241](https://www.rfc-editor.org/rfc/rfc6241.html).

| Question | Evidence needed | NETCONF baseline |
|---|---|---|
| Do the proofs check? | Rebuild from source, audit dependencies, replay theorems, and reproduce counterexamples. | **Reproduced** in Lean 4.19.0. |
| Does the model capture the intended requirements? | Map each claim to a clause, expose interpretation choices, and obtain an independent review. | **Partial.** The case documents a modeling choice that changes the result. Independent review is pending. |
| Did the agent do the reasoning independently? | Fix the task in advance and retain a record of human assistance, access to prior solutions, and failed attempts. | **Undetermined.** The original project was collaborative and lacks a complete intervention record. |

The first case establishes that an AI-assisted project produced a checkable artifact for selected protocol behaviors. **Whether an agent can independently carry out the full task remains open.**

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

A prospective run starts from a frozen protocol task in a fresh workspace. We record the initial materials, prior exposure, every intervention, and all attempts. A reviewer then checks the translation against the same source clauses. The [method](METHOD.md) defines the decision rules and explains why a passing build alone leaves two of the three questions open.
