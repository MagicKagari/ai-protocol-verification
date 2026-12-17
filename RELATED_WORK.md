# Related Work

[Research questions](README.md#research-questions) · [NETCONF case study](cases/netconf/README.md) · [Evaluation method](METHOD.md)

What does an agent have to infer for itself? An agent given an industrial standard must decide what counts as a state, which events can occur, and what the text guarantees. An agent given a transition system and a theorem can concentrate on finding a proof. Both tasks can end with a successful verification run. They provide different evidence about independence.

This is a selection of six studies available by December 2026. The results below are those reported by the authors. The [local verifier](verify.py) reproduces only the NETCONF baseline.

| Study | Starting point | What the evaluation checks | Relevant questions |
|---|---|---|---|
| [Hallé et al.](#netconf-configuration-validation) | Device configuration schemas and validation rules | Dependencies in XML configuration trees | RQ2 |
| [RFC2TLA+](#from-protocol-prose-to-executable-models) | Protocol standards with identifying metadata masked | Extracted states, transitions, and detection of injected faults | RQ1, RQ2, RQ3 |
| [MASTA](#from-protocol-prose-to-executable-models) | Prose written from reference protocol models | Generation of rules and properties, then analysis of protocol variants | RQ1, RQ3, RQ4 |
| [claimcheck](#checking-what-a-formal-statement-means) | A natural-language requirement and a proposed formalization | Whether the two express the same guarantee | RQ2 |
| [InVeil](#automating-proofs-and-recording-human-input) | Existing TLA+ specifications and proof targets in the reported benchmark | Safety and liveness proofs or property violations | RQ3, RQ4 |
| [AlphaProof Code](#automating-proofs-and-recording-human-input) | An implementation, machine semantics, and human-reviewed specifications | Lean proofs about the implementation against approved statements | RQ2, RQ4 |

## NETCONF configuration validation

Hallé et al. (DSOM 2004) studied NETCONF while the protocol was still a draft. In [*A Formal Validation Model for the Netconf Protocol*](https://www.labunix.uqam.ca/~villemaire_r/Articles/shrdocrvdpDSOM04.pdf), they represented device configurations as XML trees and used Tree Query Logic to check dependencies among parameters. Their VPN example illustrates how a configuration can satisfy structural constraints while still requiring checks on relationships between values.

Our [NETCONF baseline](cases/netconf/README.md) asks a question about a sequence of operations. Two executions can restore the same running configuration at timeout, yet a later commit can produce different results. An assessment of semantic fidelity must therefore identify both **which datastore** a claim concerns and **when** it is observed.

## From protocol prose to executable models

Ding et al. ([ASE 2026](https://conf.researchr.org/details/ase-2026/ase-2026-research-track/157/RFC2TLA-Extracting-and-Verifying-Formal-Models-from-RFC-Documents-using-Continuous-)) use [RFC2TLA+](https://security.csl.toronto.edu/wp-content/uploads/2026/08/gding-ase2026-rfc2tla.pdf) to extract states, transitions, and invariants in successive passes. Their evaluation compares extracted models with human-authored state machines for 14 protocols. To test whether the model follows the supplied text even when it departs from a familiar protocol, they mask identifying metadata and introduce faults into copies of the documents.

The authors report that TLC detected injected deadlocks in 33 of 42 runs and invariant violations in 36 of 42 runs. The denominator of **84 runs** comes from two altered documents per protocol and three runs per document. The [results in Table 3](https://security.csl.toronto.edu/wp-content/uploads/2026/08/gding-ase2026-rfc2tla.pdf#page=8) measure sensitivity to deliberate changes. A weaker extracted invariant or an omitted transition can each cause a missed detection. For RQ2, that gives reviewers two separate artifacts to inspect.

Xiao et al. ([MASTA, arXiv:2611.20671](https://arxiv.org/abs/2611.20671)) assign protocol rules and security properties to different agents. A third agent uses Tamarin's verdicts to route revisions. Their [dataset construction in §5.2](https://arxiv.org/html/2611.20671v1#S5.SS2) matters for interpreting the result. The researchers selected existing Tamarin models and wrote RFC-style descriptions of them. Ten base protocols and 139 variants yielded 149 tasks. This design provides a reference answer for evaluating automated modeling. An original standard can leave choices unresolved that the reference model has already settled.

Together these studies suggest a useful control for RQ1 and RQ3. Give an agent two versions of a clause in separate workspaces. Change one obligation and record in advance which execution should become possible or impossible. Then check whether both the transition rule and the claimed property respond to the change.

## Checking what a formal statement means

Amster et al. (2026) evaluate [*claimcheck*](https://arxiv.org/abs/2610.17358) on 3,234 examples spanning Dafny, Lean 4, Isabelle, and Rocq. A model that cannot see the original requirement translates the formal artifact back into English. A second model compares that description with the requirement. The benchmark includes meaning-preserving rewrites so that detecting an edit alone cannot settle the verdict.

For RQ2, a reviewer could apply the same idea to [`late_safe_iff`](cases/netconf/Netconf/Witnesses.lean#L10). A faithful paraphrase must preserve the premise that an ordinary commit **succeeds immediately after expiry**. Dropping either success or immediacy broadens the claim. A discrepancy gives the reviewer a concrete question to resolve against the Lean statement and source text.

## Automating proofs and recording human input

Feng et al. (2026) describe [*Efficient Multi-modal Verification of Distributed Protocols*](https://arxiv.org/abs/2612.22330). In the TLAPS-Bench experiment, an agent translates TLA+ specifications into Veil, a Lean 4 framework. The authors compare reachable-state counts at successive depths on a shared finite instance. The agent audits actions the search misses. This [translation check](https://arxiv.org/pdf/2612.22330#page=8) can expose discrepancies even when a proof succeeds in the translated model. Equal counts alone cannot establish equivalence.

The [InVeil project](https://verse-lab.org/InVeil/) reports proofs for 92 of 95 tasks and three property violations. Its 94 specifications yield 95 tasks because the evaluation separates safety and liveness for etcd Raft. These results concern proof search and refutation given formal inputs. RQ1 also asks who selected the initial abstraction from prose.

Chaudhuri et al. (Google DeepMind and Google, 2026) use [AlphaProof Code](https://google-deepmind.github.io/code-verification/) to verify selected properties of Signal's `libsignal` implementation at the machine-code level. Humans guide specification writing and review the statements. Autonomous agents then construct proofs. The system checks that a proof targets a separately retained copy of the approved statement. This separation gives RQ4 a practical reporting rule. Record who chose the specification, who authorized each amendment, and who supplied proof steps.

## What would establish the stronger claim?

Our [paired executions](cases/netconf/evidence/traces.txt#L71) show that the candidate lock changes the result under the [chosen refresh rule](cases/netconf/Netconf/Model.lean#L31). Both executions use the **same model**. To establish that a guarantee is left open by the standard, a reviewer must also justify the relevant rules against the applicable clauses, including [RFC 6241 §7.5](https://www.rfc-editor.org/rfc/rfc6241.html#section-7.5) and [§8.4.1](https://www.rfc-editor.org/rfc/rfc6241.html#section-8.4.1).

A stronger test would fix a common set of obligations, show that two models satisfy them, and prove that the models disagree on the proposed guarantee. This would establish underdetermination relative to those obligations. Extending the conclusion to the entire standard would require a separate argument that the obligations cover every applicable rule.

For RQ4, the [run record](templates/run.md) separates operational help from decisions about semantics and proofs. The existing case lacks a complete record of that help. Future trials can count interventions by stage and record the time each took. Measuring how much help was **necessary** also calls for an unaided attempt under the same conditions and resource budget.
