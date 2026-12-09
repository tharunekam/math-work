# E107 five-sign obstruction

The source proves that for a table on 16 ordered labels satisfying the candidate's
geometric laws, the following five consecutive triples cannot all be negative.

    (3,4,5), (4,5,6), (5,6,7), (8,9,10), (9,10,11)

The central condition supplies the negative sign of (6,8,9).
This gives two negative five-point chains, (3,4,5,6,7) and (6,8,9,10,11).
If the sign of (6,7,11) is negative, the first chain extends to a forbidden
negative six-point chain. If it is positive, it contradicts the second chain by
the original apart35 law. The proof also works directly with the candidate's
row laws zStop and zNoTurn.

More generally, for arbitrary labels a,d,e,t,f, the two negative five-chains
Five h false a d e and Five h false d t f are incompatible whenever e < f.
The first chain already supplies d < e. The two general theorems are
incompatible_fives_of_laws and incompatible_fives_of_row_laws.

## Case classification

A single kernel-checked pass through the candidate's 990-element validWords array
computes every pair (case index, sign word) with bits 3,4,5,8,9 clear. Exactly
18 pairs are returned. Each is checked against the candidate's actual unit codes
551,683,793,1011,1053 at those positions. The lemma
caseZero_classified_index_impossible takes RowLaws h, membership of the (j,w) pair
in caseZeroCases, and the equality unitsAt j = unitsOf (fromTable h) supplied
by the original classify theorem. Its conclusion is False. These geometric
consequences can discharge the corresponding 18 semantic branches in a
decomposition of the original target. The other 972 cases remain outside this
proof. The source does not assert the candidate's solver-specific complete j.

| Zero-based cases | Sign words |
|---|---|
| 0–2 | 1092–1094 |
| 180–182 | 3140–3142 |
| 330–332 | 5188–5190 |
| 570–572 | 9284–9286 |
| 750–752 | 11332–11334 |
| 900–902 | 13380–13382 |

## Relation to the selected clauses

seven_clauses_refute proves a propositional contradiction from the seven
explicit signed clauses and the five negative units. Both this theorem and the
general row-law theorem have empty axiom reports. caseZero_raw_literals verifies
the signs and variable indices of the candidate's seven row constructors.
caseZero_selected_bits checks the seven bits in its original selection mask.
A separate compiled native evaluation confirms each corresponding clause in
the full 26,849-row raw array and again in its 9,538-row selected array.

| Full row | Selected rank | Signed clause |
|---:|---:|---|
| 26515 | 9317 | −1850, −444 |
| 25366 | 8475 | −1707, +444 |
| 22237 | 6634 | −1318, +526, +1850 |
| 20885 | 5589 | −1032, +396, +1707 |
| 16389 | 3363 | +449, +505, +1318 |
| 11059 | 1848 | +275, +341, +1032 |
| 26847 | 9536 | −449 |

## Reproduction

E107CaseZero.lean is standalone and uses only Init. assemble.py can reconstruct
it from the candidate and Proof.lean.inc. It rejects any candidate whose SHA-256
differs from 53e0f187ea17db7a6b65ea38e2ed19b54c9a15e13215ab4a6908ee603530a703.
The copied source spans and their hashes are recorded in source-spans.json;
the original geometry and certificate declarations retain their namespaces.
The W9061580 candidate and W9061629 selection supply these inputs.

Run this command from the artifact directory with the stock Lean 4.33.1 release.

    python3 replay.py /path/to/lean-4.33.1-linux

The optional --candidate /path/to/original.lean argument also checks the input
and reconstructs the projection. The run compiles with warnings as errors,
invokes the separate leanchecker on the emitted object, and records the
12 named axiom reports. receipt.json records each exit status and the file
digests. The optional native ordinal cross-check uses the full precompiled
E107FixedLeaves object from the source extraction.

    python3 runtime-replay.py /path/to/lean-4.33.1-linux /path/to/native-build

runtime-receipt.json records those evaluation results and the inputs actually
used. The candidate's full raw-array ordinal computation is recorded as a
native evaluation; the geometric contradiction, 990-element coverage, row
constructor decoding and selection-mask bit checks are stock-kernel theorems.
