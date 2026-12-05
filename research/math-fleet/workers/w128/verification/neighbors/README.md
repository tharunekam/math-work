# Neighbor bounds for the 90-position problem

Partition the 90 positions into consecutive blocks of lengths 32, 26 and 32.
A length-32 block containing 18 selected points leaves at least 14 distinct
omissions in either adjacent 26 positions. Thus its 58-position union has at
most 30 points. A length-26 block containing 15 selected points leaves at least
16 omissions in either adjacent 32 positions, giving at most 31 across the union.

An extremal outer block therefore gives at most 30 + 18 = 48 in all. If both
outer blocks contain at most 17 points, an extremal middle block gives at most
31 + 17 = 48. In the remaining case the three caps sum to 17 + 14 + 17 = 48.

Each packing witness is an arithmetic progression whose terms outside the
fixed block are disjoint from the residual terms of every other witness.
Progression-freeness requires at least one omission in each of these groups.
The exact extremizer classification and its local cardinality assumptions are
separate proof prerequisites.

Run python check_witnesses.py to verify both JSON tables using integer arithmetic.
Run python emit_packing.py to generate the Lean modules without a numerical solver.
The packing.py script can independently find these witnesses with SciPy from the
sorted physical mask lists. The 201 masks give 402 directional checks.

With the repository's pinned Lean 4.33.1 and LEAN_PATH including the preceding
PackingCheck, WindowBound90, Extrema, ExtremaData and their transitive imports,
compile NeighborPacking, NeighborGlobal, and BoundaryFromClassification.
Then run python run_checks.py to build the generated chunks and both joined
tables, setting LEAN and PACKING_JOBS when needed. Compile the two
AfterClassification modules. Finally compile NeighborVerified49 with Classify32
and NeighborVerified48 with both Classify26 and Classify32.

The full 90-position target is 40. File names identify theorem statements.
Verified results and compiler audits are recorded in separate receipts.

The adjacent source archive is GNU tar compressed with gzip and encoded in base64. Extract it into a fresh directory with the following command.

```sh
base64 -d neighbors-source.tar.gz.b64 | tar xz
```

The compressed tar SHA-256 is 90b25dd752ffa1506d10caf926a362aeaed8b9b66cf17b6fd4a39a8b4817f488.
