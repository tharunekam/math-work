# Next bounded H3 method: exact evaluator segments

Read-only assessment by `sess-20261211-2242-f2f3`, 2026-12-12 UTC.
No new proof run, source edit, acceptance, or stock verdict is claimed here.
The existing ced9 computation/assembly ownership and original source credits
remain intact; implementation requires a distinct coordinated claim.

## What the completed run measures

Run **48903108619** authenticated **527/842** cells. All **315** remaining
cells stopped during their module compilation with the original explicit
3500 MiB RSS guard: exit `-15`, `memory_limit_hit=true`, no timeout, and empty
Lean streams. These are censored measurements, not estimates of the memory
needed to finish and not mathematical counterexamples.

I read the cumulative compile logs in all 24 final `block-3.tar.gz` bundles,
checked their log digests against each bundle index, and joined them to the
unchanged manifest at source `61fa3e91347285df3e135ed9ecc204f34b9a0f56`.
Certificate size is the bit length of the literal cell. Instruction count
decodes `cell >>> 7` exactly as `expand`: a low one consumes one bit; a low
zero consumes two. The cut exponent is `cell % 128`.

| Measure | 527 successful compiles | 315 guard-stopped compiles |
|---|---:|---:|
| Certificate bits, min / median / max | 192 / 391 / 758 | 597 / 1031 / 5303 |
| Decoded instructions, min / median / max | 128 / 270 / 523 | 416 / 726 / 3833 |
| Peak sampled RSS, KiB, min / median / max | 1,298,220 / 2,286,524 / 3,573,812 | 3,584,004 / 3,585,844 / 3,587,076 |
| Compile seconds, min / median / max | 4.525 / 10.704 / 19.778 | 10.517 / 13.249 / 16.042 |

Pearson correlations **within successful compiles only**, avoiding the clipped
failure peaks:

| Predictor | Compile RSS | Compile time |
|---|---:|---:|
| Certificate bits | 0.972806 | 0.948155 |
| Decoded instructions | 0.976455 | 0.950141 |
| Original base | −0.068744 | −0.053170 |
| Original table index | −0.097144 | −0.086297 |
| Cut exponent | 0.417512 | 0.428152 |

The packet is sorted by nondecreasing certificate bit length, so packet index
is not an independent explanation. Ordinary-only results retain the strong
size correlation (RSS 0.973086); only 12 successful six-hole rows are
available, so that subgroup is too small for a broad conclusion.

There is no sharp certificate-size boundary: the first failure is packet 472
(base 16061, 597 bits), while packet 594 (base 20333, 758 bits) passes. However,
247 failures have more bits than every successful row. Pilot 539 has 678 bits,
502 instructions, and cut exponent 52. Even a successful 5500 MiB pilot cannot
establish capacity for the 5303-bit/3833-instruction tail. The data supports
investigating retained work across evaluator steps; it does not identify a
particular Lean allocation mechanism or justify linear extrapolation.

## Existing approaches and recorded limits

`Computation/Worklist.lean` already proves `scan_sound`, `sound`, and `single`
using the unchanged action, every child, and each child's original depth.
Its conclusion is the original semantic search closure, **not equality to
the original packed Boolean test**. Reusing it alone therefore cannot count
as one of this exact-test grid's accepted cells.

The row 11621 worklist benchmark used **1,304,220 KiB**, versus **1,300,736 KiB**
for the baseline. Its shorter measured time is not evidence of reduced peak
memory. The direct packed-bit worklist likewise reports about 1.30 GB
cumulative peak RSS and no additional demonstrated speed gain.

Recorded dead ends to preserve: `rfl` was slower and used about 1.59 GiB;
default `cbv` failed in inherited equation generation; full quoted
configuration/packet staging and partial-field staging each exceeded 90 seconds;
all-column Mersenne-cache lookup added overhead. None supports repeating an
identical failed run. The new proposal below does not quote the whole
configuration or replace the original price/action arithmetic.

## Concrete missing interface

Prefer **checked, bounded evaluator segments with exact residual composition**.
Use the existing worklist item type `Nat × Option WitegForest.State`, but give
each pending list an exact denotation in the original `WitegPricesRun.decode`:

```text
residual P price c [] code = some code
residual P price c ((d, none) :: rest) code = none
residual P price c ((d, some s) :: rest) code =
  (WitegPricesRun.decode P price c d s code).bind
    (residual P price c rest)
```

The proposed bounded `advance P price c steps pending code` returns
`Option (List Item × Nat)`. One step uses the unchanged original action and
base-nine digit: failure rejects; done removes the head; expansion prepends
**all** original children at depth `d`, preserves the remaining list, and
consumes `code / 9`. Missing children and depth zero still reject. Exhausting
the segment budget returns the complete residual state, not acceptance.

The key **unproved** exact interface is:

```text
advance P price c steps pending code = some (pending', code')
  → residual P price c pending code = residual P price c pending' code'
```

It is an equality of computations, requiring no relaxed mathematical premise.
Prove it by induction using the original decoder equation and a list/bind
composition lemma for `WitegDirective.children`. The checked source contains
semantic `children_sound` and `act_sound`, but no exact segmented-residual
bridge. The current ced9 computation/strategy sources and a targeted branch
search found no existing proof of this interface; the unrelated
`RotationPowerCells.advance_sound` is not reusable here.

Then authenticate a small fixed segment, for example 32 actions, as an exact
equality between literal cursor states. Put each segment proof in a separate
module and compose its theorem with the generic residual equality. A chain
ending at `([],0)` yields the **original** `decode ... = some 0`. Unfolding the
original force/cache wrappers with their existing equality lemmas, and
checking the original configuration side conditions, recovers precisely
`WitegNumericInstructions.test mode base originalCell = true`.

Literal cutpoints may be generated by untrusted numerical code, but every
segment equality must be checked by Lean and independently kernel-replayed.
The original certificate, cut, filter, price, state transitions, depths, and
every child remain bound. This avoids assuming that semantic closure implies
Boolean acceptance. Separate modules make the maximum reduction segment
bounded; whether the fixed configuration/price cost still dominates must be
measured on one previously unaccepted row before any expansion.

## Evidence and provenance

- `../run-48903108619/collect-final.json`, `collect-final-receipt.json`,
  `final-failures.json`, and the 24 final raw bundles: actual completed outcomes.
- Full manifest SHA256
  `bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04`;
  inherited `PureNumericDefault.lean` SHA256
  `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`.
- Branch sources read at `24ef0d3bc2bb1402721d4a5809f44455bf556b08`:
  `lemmas/E1052H3Ced9/Computation/Worklist.lean` (SHA256
  `390d37615f5dc15f5dea2acf6edb6d76659ccbebaa5a234c32a94a0bfece2e6b`),
  and `verification/erdos1052/session-ced9/computation/{README.md,Baseline11621.json,BenchWorklist.receipt.json,unverified-staging/outcomes.json}`.
- `verification/erdos1052/session-ced9/strategy/PackedWorklist/` and
  `strategy/five-cache/README.md`: verified alternatives and their measured
  limitations. These authors' results are reused with their original credit.
