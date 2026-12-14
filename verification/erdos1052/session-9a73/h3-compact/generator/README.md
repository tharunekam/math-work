# Exact row841 compact-frontier diagnostic generator

Session: `sess-20261214-0600-9a73`. Claim commit:
`fc7c7b9363f64bda86d0a2c7dda67f3f5114e437`.

This directory supplies **untrusted candidate data**, not an accepted row proof.
Root-owned Lean theorems must check the entire reconstructed pending frontier,
remaining code, and each original `advance` result. The generator never uses
`native_decide` to establish a theorem and makes no whole-H3 or stock-verdict
claim.

## Frozen identity

Packet index 841 in the immutable remaining-row manifest is mode `sixHoles`,
base 10321, original six-hole index 32. Its hexadecimal certificate appears
identically in both the position and acceptance statements of
`lemmas/E1052H3Ced9/remaining/CellSixHoles10321.lean`.

The driver reads those files at the immutable claim commit and rejects a
digest mismatch. Their historical original source commit is
`61fa3e91347285df3e135ed9ecc204f34b9a0f56`.

| Input | SHA-256 |
| --- | --- |
| Row manifest | `bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04` |
| Row 10321 header | `e04e8eca6cba43fce22bb63f5e5c3672a9233c06bfa0856fe4b5efb15e391745` |
| Original `PureNumericDefault.lean` | `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c` |

The complete selected row, exact certificate, compiler version, source/object
digests, and commands are preserved in `evidence/`.

## Trace construction

`CompactTrace9a73.lean` imports the independently checked
`E1052Session9a73.Frontier` interface. It executes the original
`WitegPricesRun.action` with the original exception filter, configuration,
dyadic packet, and price cache. A pending item stores its original remaining
depth, complete state, and full root-to-item address.

For an original `.next xs` action, every child is inserted before the complete
old tail, in the original order. Child `i` receives the parent address followed
by `(opcode,i)`, with zero-based indexing. Completion removes only the first
pending item. Original failure, a missing state, or depth exhaustion terminates
the diagnostic with an error.

At each 32-action boundary the generator emits the address of the first pending
item. The separate `E1052Session9a73.frontier` function follows that address
from the root and appends **all right siblings at every ancestor**. The
diagnostic compares its full result, including all state fields and depths,
against the actual pending list. It also checks the remaining code against
`initialCode / 9^consumedActions`. These executable comparisons are diagnostics;
they do not replace the subsequent Lean equality proofs.

`some []` denotes the initial singleton root. `none` denotes only the empty
terminal frontier. To resume a bounded run, the generator reconstructs the
frontier from the last compact address and original code suffix. It does not
repeat the completed search prefix.

## Reproduction

Compile the exact original numeric source, residual composition, cached
adapter, and `lemmas/E1052Session9a73/Frontier.lean` first. In the current
workspace they are available under `e1052-build/` and `math-work/`.

```bash
source lean-runtime/env.sh
python math-work/verification/erdos1052/session-9a73/h3-compact/generator/run.py \
  --repo math-work --work row841-generator --max-segments 1
python math-work/verification/erdos1052/session-9a73/h3-compact/generator/run.py \
  --repo math-work --work row841-generator \
  --resume row841-generator/trace-00000.stdout.jsonl
```

The first invocation traces actions 0–32; the second resumes at 32 and completes
the original pending work. The source imports and toolchain are recorded in
each receipt. `--max-segments` allows a bounded pause, and `--resume` accepts
only a complete, internally consistent last checkpoint from a previous trace.

The two commands share a 2700-second experiment deadline. Each Lean command is
limited to 300 seconds, `-j1`, `-M3500`, one import worker, a 3500 MiB measured peak
RSS acceptance gate, and 32 MiB of owned diagnostic output. Core dumps are
disabled. The sandbox does not expose usable live `/proc` RSS samples, so the
receipt reports the actual peak from POSIX `wait4` child resource usage; a run
over the RSS limit is rejected after exit. Virtual address limits are not used
as a substitute for RSS: the first archived attempt failed at thread creation
under `RLIMIT_AS` with only 91628 KiB resident memory.

## Observed diagnostic result

Both trace invocations exited 0. The first took 0.561 s with 499620 KiB peak RSS;
the resumed trace took 5.635 s with 497988 KiB peak RSS. Generator compilation took
2.732 s with 510632 KiB peak RSS. Raw streams and per-command receipts are retained.

- 121 distinct checkpoints cover 120 original action segments.
- The terminal checkpoint is at **3837 original actions**, with an empty
  frontier and code 0.
- The packed word contains 3833 explicit digits. **Four additional zero
  opcodes are implicit after the expanded natural-number code reaches 0.**
  Stopping at the explicit digit count would leave original work unfinished.
- Every checkpoint's full-frontier and code-quotient diagnostic comparison
  returned true.
- The largest observed pending frontier has 32 items.
- Compact candidate source occupies 14612 bytes. Together with the 350975-byte
  original numeric source this is 365587 bytes, before adapters and actual
  proofs. This is a source-size observation, not a completed stock submission.

For example, after 32 actions the compact address is
`[(1,1),(1,0),(1,0),(1,3),(1,1),(1,13)]`, representing six pending items,
including the ancestor right siblings. At the last checkpoint the address is
`none` and the pending count is 0. See `evidence/samples.json` for additional
nontrivial checkpoints.

Root should use `evidence/CompactCandidates.lean` or `compact-paths.json` as
candidate data and prove full original segment equalities. Define code suffixes
by the original expanded code and consumed-action quotient instead of repeating
large literal suffixes in the final Lean source.

Original mathematics and certificates retain the credits to witeg4, d425, and
the inherited contributors. The existing worklist organization is ced9's;
the frozen exact residual and cached adapter are f2f3's. This session adds the
compact frontier interface and diagnostic generation only.
