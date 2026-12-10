# Exact one-step reader transport

The [source](ExactReaderZero.lean) is the authenticated 244,183-byte ExactCore prefix (SHA256 ce625e61d87e9a9a12a8d2ec72b9b25a42de23d3872f47bba23492b67ac1ea16) followed by [the new declarations](reader-zero.lean.inc). Its exact compiled source is 247,874 bytes and has SHA256 62a885a2d1d48aeb21feb34a3663e7acda91b912721d3e8fec907024eda9f4d9. Original computational definitions, 990-case inputs, split hints, and authorship are unchanged. This isolated Init-only projection does not have the canonical imported private declaration identities.

## What was proved

[Compiler, independent kernel, object, and named-axiom receipt](receipt.json). Stock Lean 4.33.1 at 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 compiled the source strictly in 7.635 seconds, with 679,500 KiB peak RSS. Both the compiler and standalone leanchecker exited 0. All six exact final theorem names have unique allowed axiom reports.

- `readClause_push_last` reads the newly pushed item at the original array size.
- `traceChecks_singleton` eliminates construction of the final one-element extension of the database.
- `withParents_reader` preserves the ordered resolution fold when a reader agrees at every referenced parent.
- `traceChecks_singleton_reader` combines those facts to reduce one-step acceptance to a fold over a reader with the stated finite agreement.
- `cached_zero_accepts` establishes the exact original resolution computation on the twelve supplied case-0 clauses. These five theorems each use only propext.
- `complete_zero_of_agreement` transports that checked computation back to the unchanged original e107DispatchCase 0 **under** caseZeroAgreement. Its axiom set is propext and Quot.sound.

The candidate clauses were obtained by evaluating the original source in Lean. Evaluation only proposed the inputs. Their acceptance under the original resolve/cut/pivot semantics has been checked by the kernel. Equality to the original database remains an explicit hypothesis: no evaluated output is taken as a proof.

## Remaining obligation

Prove `∀ j ∈ 9317 :: zeroParents, readClause caseZeroDB j = lookupZero j`. The twelve references in original resolution order are 9317, 8475, 6634, 5589, 3363, 1848, 9547, 9546, 9543, 9542, 9541, and 9536. With the anticipated selected-base length 9,538, seven are base rows and five are unit offsets 9, 8, 5, 4, and 3. The selected length and reads must be established inside Lean to discharge the premise. This checkpoint proves no unconditional finite case and does not count as a registered H2 acceptance.

## Reproduce

Use the exact official Lean 4.33.1 release and the source in this directory. The proof does not require Mathlib.

```sh
lean -j1 -s65536 -M1200 -DElab.async=false -DautoImplicit=false -DwarningAsError=true -o ExactReaderZero.olean ExactReaderZero.lean
LEAN_PATH=. leanchecker -v ExactReaderZero
```

Validate the source and binary hashes and the six named axiom reports against receipt.json. No upstream filing is authorized by these component checks.
