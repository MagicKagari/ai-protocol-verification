# Case 01 · NETCONF confirmed commits

**Retrospective case.** The question is whether a checkable model can expose differences between an expected guarantee and the behavior of an industrial protocol under explicit assumptions.

## From a requirement to a test

The baseline models multiple sessions sharing running and candidate datastores. A confirmed commit saves a snapshot and starts a timer. Clock advancement, link loss, faults, and requests are explicit inputs. The [transition function](Netconf/Model.lean#L256) takes one such input at a time.

| Source | Rule in this model | Evidence |
|---|---|---|
| [RFC 6241 §7.5](https://www.rfc-editor.org/rfc/rfc6241.html#section-7.5) | Only one live session can hold a datastore lock. | [Reachable-state invariant](Netconf/Invariants.lean#L248) |
| [§8.3.4.1](https://www.rfc-editor.org/rfc/rfc6241.html#section-8.3.4.1) | Commit installs the complete candidate or leaves the state unchanged. | [Commit atomicity](Netconf/Contracts.lean#L129) |
| [§8.4.1](https://www.rfc-editor.org/rfc/rfc6241.html#section-8.4.1) | Expiry [restores the saved running configuration](Netconf/Model.lean#L201). A later ordinary commit can reapply a preserved draft. | [Reachable witness](Netconf/Witnesses.lean#L33) and [recovery criterion](Netconf/Witnesses.lean#L10) |
| [§8.4.1](https://www.rfc-editor.org/rfc/rfc6241.html#section-8.4.1) | With unbounded elapsed time and no successful renewal while pending, the pending operation eventually clears. | [Conditional progress](Netconf/Time.lean#L134) and [infinite renewal counterexample](Netconf/Progress.lean#L32) |

### The interpretation that matters

The [candidate refresh rule](Netconf/Model.lean#L31) follows running when the candidate is clean and unlocked. Otherwise it keeps the existing draft. A lock can therefore let a draft survive rollback even when its dirty flag is clear. This is a policy choice that needs review against the intended server profile.

Run these commands in this directory.

```sh
lake exe netconf replay
lake exe netconf cleared
lake exe netconf loss
lake exe netconf search
```

Compare [replay](evidence/traces.txt#L71) with [cleared](evidence/traces.txt#L80). Session 1 edits x to 7 and starts a two-second confirmed commit. It locks candidate in the first run only. Expiry restores running to 0 in both runs. The next successful commit produces 7 in the first run and 0 in the second. The theorem covers this exact ordering without an intervening edit.

The [loss trace](evidence/traces.txt#L45) exercises a different failure. Session 2 writes y successfully during session 1's pending commit. Whole-snapshot restoration then erases the write. Lean proves [the execution exists](Netconf/Witnesses.lean#L27).

The [bounded search](Netconf/Search.lean) enumerates 111,110 nonempty sequences of one to five actions after two successful session openings. Its ten-action alphabet yields 16 matches for erased writes and 6 for replay. These counts describe the selected alphabet and depth. They give no estimate of frequency on real devices. The universal results use separate proofs.

## What is reproduced

The [input manifest](SHA256SUMS) records 22 byte-identical files from [netconf-lean4 at 68d87d0](https://github.com/MagicKagari/netconf-lean4/tree/68d87d00ef1e902a618b7afda7827c78382d4819), tagged `v0.10.0`. The standalone [Lake configuration](lakefile.toml) selects the baseline library and executable. The other nine libraries from the parent project are outside this case.

Run `python verify.py` from the repository root. It checks the manifest, builds the case, evaluates the [axiom audit](Audit.lean), replays the library through the [Lean kernel](Replay.lean), and compares the executable output to the [archived traces](evidence/traces.txt). The reference [axiom report](evidence/axioms.txt) and [kernel log](evidence/replay.txt) are included for inspection. The allowed axiom dependencies are `propext`, `Quot.sound`, and `Classical.choice`. The 555 replayed declarations include generated helpers. Only 131 are named theorems in the audit.

## What remains open

This model abstracts away XML encoding, transport delivery, full access control, and device behavior. Its results are scoped to the modeled transitions. The original human task supplied the protocol, target properties, and scenarios worth challenging. The available artifacts cannot establish which later decisions were made without human guidance. There was no prospective intervention log or independent semantic assessment under the [new method](../../METHOD.md).
