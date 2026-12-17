# Can an AI agent independently verify an industrial protocol?

[![Verify NETCONF](https://github.com/MagicKagari/ai-protocol-verification/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/MagicKagari/ai-protocol-verification/actions/workflows/verify.yml)

[中文概览](README.zh-CN.md) · [Research questions](#research-questions) · [Related work](RELATED_WORK.md) · [NETCONF case study](cases/netconf/README.md) · [Evaluation method](METHOD.md) · [Run record template](templates/run.md)

**Ongoing research prototype.** We study whether an AI agent can turn a natural-language standard into a faithful, mechanically verified model. Our first case covers selected NETCONF operations from [RFC 6241](https://www.rfc-editor.org/rfc/rfc6241.html). It does not establish conformance of a server or cover the entire RFC.

## AI contribution and research transparency

The project initiator reports that GPT-6.3 Astra Max, used through Codex, performed the overwhelming majority of the implementation, formalization, proof development, experimentation, and documentation. The human researcher initiated the study, set the original objectives, selected scenarios, and provided high-level supervision.

This first case is retrospective. The available records cannot reconstruct human interventions precisely. **How much reasoning the agent performed autonomously remains an open question.**

## Research questions

| ID | Question | Evidence from the NETCONF baseline |
|---|---|---|
| **RQ1** | Can an AI agent independently turn a natural-language protocol standard into a formal model that compiles and runs? | The [model](cases/netconf/Netconf/Model.lean) builds and runs in Lean 4.19.0. The retrospective record cannot establish independent authorship. |
| **RQ2** | How faithfully does the model capture the requirements and ambiguities of the original standard? | The [case study](cases/netconf/README.md) maps selected clauses to rules and identifies an interpretation that changes the outcome. Independent review is pending. |
| **RQ3** | Can an agent identify plausible guarantees that the standard leaves open and construct machine-checked counterexamples to them? | Lean checks a [reachable counterexample](cases/netconf/Netconf/Witnesses.lean#L33) under one candidate refresh policy. Whether the standard permits that policy remains a separate question. |
| **RQ4** | How much human technical intervention is required, and at which stages? | The original task supplied target properties and scenarios. The available record cannot quantify subsequent human help with modeling or proofs. |

The [related work](RELATED_WORK.md) compares six studies by their inputs, verification scope, and human involvement.

## A result worth checking

A client makes a provisional change from 0 to 7. The timer expires and the server restores 0. Can the next ordinary commit bring back 7 without another edit?

In the [baseline model](cases/netconf/Netconf/Model.lean#L31), yes. A lock on the candidate datastore preserves the draft across rollback. Changing just that one step changes the outcome.

| Execution | Running value after timeout | Candidate value after timeout | Running value after next commit |
|---|---:|---:|---:|
| [With the lock](cases/netconf/evidence/traces.txt#L71) | 0 | 7 | **7** |
| [Without the lock](cases/netconf/evidence/traces.txt#L80) | 0 | 0 | **0** |

Lean checks [reachability of the counterexample](cases/netconf/Netconf/Witnesses.lean#L33). The [exact condition for preserving the restored value](cases/netconf/Netconf/Witnesses.lean#L10) assumes an ordinary commit succeeds immediately after expiry. Whether a particular server uses this refresh rule requires separate evidence.

## Reproduce the case

Use Python 3.10 or later (CI uses 3.14) and [Lean 4.19.0 with Lake](https://github.com/leanprover/lean4/releases/tag/v4.19.0). With [elan](https://github.com/leanprover/elan), the [toolchain file](cases/netconf/lean-toolchain) selects the version and the first run can download it. The verifier uses only the Python standard library and the bundled Lean libraries. It needs no credentials or other repositories. Run it from the repository root.

```sh
python verify.py
```

A successful run checks **22 pinned files**, audits **131 named theorems**, replays **555 theorem declarations** including generated helpers, and matches **26 recorded traces**. To see the two executions side by side, run the following commands from the root.

```sh
cd cases/netconf
lake exe netconf replay
lake exe netconf cleared
```

The [CI workflow](.github/workflows/verify.yml) runs the same verifier on pushes, pull requests, and manual dispatch only when the repository is public. A skipped job provides no verification result.

## What would count as stronger evidence?

The [evaluation method](METHOD.md) separates **mechanical validity**, **semantic fidelity**, and **agent independence**. For a future trial, we would fix the task in advance, use a fresh workspace, and [record](templates/run.md) prior exposure, interventions, and failed attempts. An independent reviewer would check the model and counterexamples against the source clauses.

## License and provenance

[Apache License 2.0](LICENSE). The [case provenance](cases/netconf/README.md#provenance-and-third-party-materials) identifies the private source revision, the 22 included files, and external references.
