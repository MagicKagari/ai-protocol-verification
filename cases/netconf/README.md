# Case 01 · NETCONF confirmed commits

**Retrospective case.** We test which expected guarantees follow from a particular model of selected NETCONF operations. The results depend on the assumptions below.

## From a requirement to a test

The baseline models multiple sessions sharing running and candidate datastores. A confirmed commit saves a snapshot and starts a timer. Clock advancement, link loss, faults, and requests are explicit inputs. The [transition function](Netconf/Model.lean#L256) takes one such input at a time.

| Source | Rule in this model | Evidence |
|---|---|---|
| [RFC 6241 §7.5](https://www.rfc-editor.org/rfc/rfc6241.html#section-7.5) | A datastore has at most one lock holder, and that session is live. | [Mutual exclusion and live ownership](Netconf/Invariants.lean#L248-L253) |
| [§8.3.4.1](https://www.rfc-editor.org/rfc/rfc6241.html#section-8.3.4.1) | A successful commit installs the complete candidate in running. On failure the RFC protects running. The model preserves the entire state. | [Commit atomicity](Netconf/Contracts.lean#L129) |
| [§8.4.1](https://www.rfc-editor.org/rfc/rfc6241.html#section-8.4.1) | Expiry [restores the saved running configuration](Netconf/Model.lean#L201). A later ordinary commit can reapply a preserved draft. | [Reachable witness](Netconf/Witnesses.lean#L33) and [recovery criterion](Netconf/Witnesses.lean#L10) |
| [§8.4.1](https://www.rfc-editor.org/rfc/rfc6241.html#section-8.4.1) | With unbounded elapsed time and no successful renewal while pending, the pending operation eventually clears. | [Conditional progress](Netconf/Time.lean#L134) and [infinite renewal counterexample](Netconf/Progress.lean#L32) |

For reboot behavior the model follows [verified erratum 5790](https://www.rfc-editor.org/rfc/inline-errata/rfc6241.html). The [reboot transition](Netconf/Model.lean#L231-L237) permits either continuation or restoration for a persistent confirmed commit. A nonpersistent one rolls back.

### The interpretation that matters

When running changes through [`writeRunning`](Netconf/Model.lean#L31), a clean, unlocked candidate follows it. Otherwise the model keeps the existing draft. A lock can therefore let a draft survive rollback even when its dirty flag is clear. The lock in this example is acquired **after** the confirmed commit has cleared the dirty flag. Whether this refresh policy is permitted by the applicable clauses needs independent review.

Run these commands in this directory.

```sh
lake exe netconf replay
lake exe netconf cleared
lake exe netconf loss
lake exe netconf search
```

Compare [replay](evidence/traces.txt#L71) with [cleared](evidence/traces.txt#L80). Session 1 edits x to 7 and starts a two-second confirmed commit. It locks candidate in the first run only. Expiry restores running to 0 in both runs. The next successful commit produces 7 in the first run and 0 in the second. The [general criterion](Netconf/Witnesses.lean#L10) assumes that this ordinary commit succeeds immediately after expiry.

In the [loss trace](evidence/traces.txt#L45), session 2 writes y successfully during session 1's pending commit. Whole-snapshot restoration then erases the write. Lean proves [the execution exists](Netconf/Witnesses.lean#L27). [RFC 6241 §8.4.1](https://www.rfc-editor.org/rfc/rfc6241.html#section-8.4.1) already warns that rollback can remove other sessions' changes and recommends locking before edits to shared configurations.

The [bounded search](Netconf/Search.lean) enumerates 111,110 nonempty sequences of one to five actions after two successful session openings. Its ten-action alphabet yields 16 matches for erased writes and 6 for replay. These counts describe the selected alphabet and depth. They give no estimate of frequency on real devices. The universal results use separate proofs.

## What is reproduced

Run `python verify.py` from the repository root. It checks the [manifest](SHA256SUMS), builds the case, evaluates the [axiom audit](Audit.lean), replays the library through the [Lean kernel](Replay.lean), and compares the executable output to the [archived traces](evidence/traces.txt).

The audit checks 131 named theorems and permits only `propext`, `Quot.sound`, and `Classical.choice` as axiom dependencies. Replay checks 555 theorem declarations, including generated helpers. It excludes unsafe or partial definitions and rejects any such theorem. The [axiom report](evidence/axioms.txt) and [kernel log](evidence/replay.txt) are reference outputs. The verifier checks dependencies and the replay summary, and compares the full trace text.

## Provenance and third-party materials

The [22 pinned files](SHA256SUMS) match the private source repository `MagicKagari/netconf-lean4` at tag `v0.10.0`, commit `68d87d00ef1e902a618b7afda7827c78382d4819`. They include 17 Lean files, the toolchain pin, the Lake manifest, and three evidence files. This identifier records origin only. All files needed for verification are here.

The standalone [Lake configuration](lakefile.toml) builds the baseline library and executable. Use [Replay.lean](Replay.lean) without arguments. Its optional selectors refer to nine other libraries outside this case. The [Lake manifest](lake-manifest.json) lists no external packages.

The [project license](../../LICENSE) applies to the project materials. [RFC 6241](https://www.rfc-editor.org/rfc/rfc6241.html), the [cited studies](../../RELATED_WORK.md), and the [Lean distribution](https://github.com/leanprover/lean4/releases/tag/v4.19.0) retain their own terms. The repository contains an abstract Lean model and generated evidence. It does not bundle the RFC, its XML or YANG modules, the papers, or the toolchain.

## What remains open

This model abstracts away XML encoding, transport delivery, full access control, and device behavior. Its results are scoped to the modeled transitions. The original human task supplied the protocol, target properties, and scenarios worth challenging. The available artifacts cannot establish which later decisions were made without human guidance. There was no prospective intervention log or independent semantic assessment under the [new method](../../METHOD.md).
