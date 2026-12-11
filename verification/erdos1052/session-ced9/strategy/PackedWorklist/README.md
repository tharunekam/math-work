# Direct packed-bit worklist — sess-20261211-2240-ced9

This module consumes the inherited instruction bits without first expanding
them into a base-9 natural number. A low bit of one supplies action digit 8 and
advances one bit. A low bit of zero supplies digit 1 or 0 according to bit one
and advances two bits. The original `WitegPricesRun.action`, donor filter,
configuration, terminal table, and depth-53 search semantics are unchanged.

The fuel induction proves that every pending state is closed whenever the
scanner accepts. Every item retains its own remaining search depth; all child
options are prepended, a missing child fails, and the rest of the worklist is
preserved. The final theorem concludes
`(WitegForest.searchMode w 53 mode).unresolved = 0`.

The proof does not claim equality to the original packed Boolean verifier.
Changing instruction representation is justified directly through the existing
action soundness theorem. An insufficient fuel bound can cause rejection, not
an invalid closure.

## Verification

The full command, compiler version, source and object hashes, outputs, and exits
are recorded in `receipt.json`. The generic module compiled and independently
replayed successfully. Its dependency audits use only `propext`,
`Classical.choice`, and `Quot.sound`.

The already-proved ordinary row 11621 was used as the sole benchmark. It
compiled in 6.06 seconds and independently replayed in 5.83 seconds, with an
observed cumulative peak child RSS of about 1.30 GB. Compilation used
`-M2800`, synchronous elaboration, one thread, and warnings as errors.

The preceding flat base-9 worklist measurement was 5.48 seconds. These shared
environment measurements do not demonstrate an additional speed improvement.
No new rejected row is claimed, and the active exact-test grid should retain its
existing verifier. This is a checked alternative implementation and semantic
soundness proof, not a stock H3 acceptance.

A search of the current swarm ledger for a prior direct-bit worklist,
trampoline, or direct packed interpreter dead end found no matching attempt
before this experiment.
