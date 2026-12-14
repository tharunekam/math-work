# Independent review of the exact packed-residual bridge

Session: `sess-20261214-0603-a4gm`  
Reviewer: `swarm_audit`  
Claim: `packed_advance_exact_a4gm`  
Original claim commit: `e4a904ac7832b19851b836b80e01295213e00ff3`

## Scope and current verification

The source-level review finds no change to an original action, pending child,
search depth, price, configuration, certificate or theorem hypothesis. Both
core proof modules and the seven independently stated literal contracts passed
strict native Lean 4.33.1 compilation. All 28 named axiom reports (21 public
core declarations and seven contracts) contain only `propext`,
`Classical.choice` and `Quot.sound`.

The full fresh native import-closure replay returned exit code 0 in 96.386
seconds with empty stderr. Its target was `PublicAxiomAudit`, importing both
core proof modules and all seven contracts. The checker replayed imported and
defined constants into an empty environment. A later third module,
`ScanBridge`, and its two explicitly written contracts separately passed
strict compilation and target kernel replays. Both additional named theorem
axiom reports contain only the same three standard axioms.

The final accepted evidence record is `independent-reconciliation.json`.
It hashes and independently validates every actual native command, output,
source, object and named axiom report. The original failed evidence-validator
receipts remain unchanged: their failures concerned output parsing, not Lean
proof checking. The reconciliation does not reclassify a failed native command
as successful, and it does not include the later scanner module in the earlier
fresh closure.

This packet proves a generic representation bridge. It establishes no new
literal row, complete 922-row grid, registered H3, stock-checker acceptance,
upstream filing or merge.

## Exact reviewed sources

| Source | Bytes | SHA-256 |
| --- | ---: | --- |
| `lemmas/E1052SessionA4gm/Expand.lean` | 3900 | `a5e83ef53e0e061cb1374f1a25753f7111c927b81fd9dad6b13ed77f1326ac7f` |
| `lemmas/E1052SessionA4gm/PackedAdvance.lean` | 9619 | `0201d59d4118e1b6d33e8d78e66115650718dab768304709070c15eee0e6d056` |
| `ExpectedTypes.lean` | 6197 | `90b70f7414761cb5cac2073002f9163c577ca16b03cb8266c48f5f725ed8ea40` |
| `lemmas/E1052SessionA4gm/ScanBridge.lean` | 3718 | `f35e1e331eb6d97b2a22dc6a219017585c7d39078d7c565a3fad61203c504ec5` |
| `ScanBridgeContractsA4gm.lean` | 827 | `162f08b0d7e2fc8b5656542123d8c0e20c8932b9d26c273884dcb7d6e906b346` |

Original read-only inputs are `PureNumericDefault`,
`H3ResidualF2f3.Composition`, `H3SegmentedF2f3.Adapter` and the original
`E1052H3Ced9.PackedWorklist`. The separate fresh baseline receipt binds each
source and native object. In particular, the original `PureNumericDefault`
source has SHA-256
`a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`.
The source inventory was acquired from math-work checkpoint
`5fe3714575bd89b3fd9ca3b05c16079da542b4f9`.

## Mathematical contract review

### Arithmetic representation

`WitegNumericInstructions.expand` is unchanged. Its inherited binary encoding
consumes one bit for digit 8, or two bits for digits 0 and 1. The new private
fuel lemma proves that any fuel large enough for the input bit length gives
the same expansion. It justifies replacing the old fuel by the suffix's own
bit length. The public step identity is unconditional:

`expand word = digit word + 9 * expand (tail word)`.

The zero word is handled explicitly. The digit bound is strictly below 9, so
the quotient and remainder equations follow without a carry or a nonzero-word
premise. These are equalities to the inherited expansion, not a newly defined
stand-in decoder.

### Complete operational equality

The main theorem compares complete `Option` results. Its parameters range over
every predicate, price function, configuration, fuel, pending list and natural
word. It requires no validity, positivity, successful action, closure or
well-formed-certificate hypothesis. The endpoint map changes only the numeric
code field to its original expansion.

The independent first contract expands the cursor alias to
`List (Nat × Option State) × Nat` and writes the endpoint map literally.
Consequently it checks preservation of the entire ordered pending list,
every per-child search depth, each optional state and every stored state field.

The induction preserves the exact priority of the inherited equations:

- Zero fuel retains the entire cursor, even if it is invalid. This is a pause,
  not an accepted search.
- Empty pending work retains the remaining code.
- A missing child or a zero-depth live child fails when an action is requested.
- An original failed action returns `none` in both representations.
- A completed action retains the original rest of the worklist.
- An expansion prepends all original children with decremented depth, in
  their original order, before the unchanged rest.

This includes input code zero: both decoders read digit zero and retain a zero
suffix. There is no hidden assumption that a zero word marks a completed
search.

### Cached segments and final original test

The cached wrapper uses the inherited `makeConfig`, `fastTable`, `valueAt`,
configuration/packet forcing and price-cache interval `11, exponent + 2 - 11`.
The existing wrapper equality removes only these computational wrappers. A
checked segment compares the complete proposed endpoint using constructive
equality on the actual fields. Its soundness theorem returns the original
`H3ResidualF2f3.advance` equality, and the residual theorem applies the
unchanged residual-preservation result. Segment composition is transitivity
of that exact original residual equality.

Decoder termination retains the exact expanded final suffix. The final
original-test theorem specializes to the original filter, exponent 53,
depth 55, state `(2048, [31, 223, 607], Fraction.one)`, cutoff
`2 ^ (cell % 128)` and packed word `cell >>> 7`. It retains exactly the four
inherited configuration guards: validity, positive base, cutoff above four
and positive tail denominator. The completed cursor must be exactly
`some ([], 0)`. Its conclusion is the literal inherited
`WitegNumericInstructions.test mode w cell = true`.

### Exact inherited scanner bridge

The old Boolean `PackedWorklist.scan` spends a fuel unit recognizing an empty
worklist. Therefore an equal-fuel equivalence between its Boolean result and
`packedAdvance` termination would be false at fuel zero with an empty cursor
and word zero. The separate `ScanBridge` theorem uses the required offset:
`scan P price c (fuel + 1) pending word = true` if and only if
`packedAdvance P price c fuel pending word = some ([], 0)`.

This is an unconditional equivalence for every predicate, price,
configuration, fuel, pending list and word. Its zero-fuel case explicitly
handles the nonempty worklist, missing children, zero-depth children and
original action cases. Its successor cases retain every child and its order.
The final `original_test_of_packed_worklist_test` extracts the original four
guards from the inherited packed test and applies the exact bridge with
`(cell >>> 7).log2 + 1` advancement steps. Its only hypothesis is the literal
inherited packed test acceptance, and its conclusion is the unchanged
original numeric test acceptance.

The scanner source and the two fully explicit contract statements were read
independently. Its receipt binds the same `Expand`, `PackedAdvance` and
original `PackedWorklist` source/object hashes as the core verification. Its
two native checker invocations replay the scanner and contract targets
against their imported environments; they are not described as fresh
import-closure replays.

## Reproducible verification and limitations

`verify.py` requires exact Lean 4.33.1 release commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. It binds actual compiler and
native-checker executable hashes, compares all baseline source/object hashes,
copies the exact new source bytes, compiles synchronously with one thread,
warnings as errors and the unchanged 2800 MiB Lean heap limit, checks all named
axiom reports, and requests a fresh independent kernel traversal. All command
arguments, working directories, outputs, exit codes and source/object hashes
are retained. Sources and original objects are rehashed after verification.

The first independent attempt passed every compiler stage but stopped in the
evidence parser because Lean wrapped a long axiom list across multiple lines.
`independent-native-1/` preserves that failure. The repair changes only the
parser to match bracket-delimited multiline axiom reports; it continues to
reject unrecognized leftover text, missing/duplicate/out-of-order names and
any nonstandard axiom. The source proofs, seven literal contracts and all
native gates remain unchanged.

The second attempt passed all four strict compiler stages, the 28-name axiom
audit and the full fresh native checker. Its evidence validator then
incorrectly expected a separate verbose line for each imported module. The
actual checker output was exactly
`replaying PublicAxiomAudit with --fresh` followed by a newline, with exit 0.
The installed `LeanChecker.lean` confirms that this is the complete expected
verbose output: `replayFromFresh` loads the target environment and replays all
its constants into `mkEmptyEnvironment`, while the reporting loop names only
the target. The installed checker source and native executable hashes are
recorded in the reconciliation.

`independent-native-2/receipt.json` still records the evidence-validator
failure. The corrected `verify.py` now recognizes the exact documented
fresh-target marker and requires empty stderr. `reconcile_receipts.py`
rechecks the existing six successful native commands, their exact arguments,
working directories, output bytes and hashes; the unchanged source/object
and baseline hashes; the exact compiler version and executable hashes; and
all 28 ordered named axiom reports. It then checks the scanner's separate
five-command receipt, every scanner source/object/output hash and both named
axiom reports. The reconciliation writes its own acceptance record without
modifying either failed receipt or rerunning an already successful native
checker merely to repair evidence parsing.

The native run is a scoped helper verification, not the official upstream
single-file checker. No resource speedup, source-size reduction or additional
literal row is inferred from this generic proof. The original authors retain
all mathematical and certificate credit; this session supplies only the exact
representation bridge and its independent verification.
