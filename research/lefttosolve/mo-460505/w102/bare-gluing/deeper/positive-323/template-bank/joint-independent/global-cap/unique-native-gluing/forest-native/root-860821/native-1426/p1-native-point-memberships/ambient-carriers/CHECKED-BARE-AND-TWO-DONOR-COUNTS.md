# Seventeen signed exclusions for rooted specimen 323

Every regular translation extension of the bare specimen must avoid the 17 triples of signed entries listed below. The first column identifies a long orbit by its least projective direction. Each signed sum applies on all three arms of its orbit.

| Least direction | Sum | Least direction | Sum |
| ---: | ---: | ---: | ---: |
| 110 | 948 | 113 | 279 |
| 154 | 298 | 154 | 1444 |
| 154 | 1835 | 259 | 180 |
| 265 | 749 | 307 | 1908 |
| 312 | 1418 | 345 | 1687 |
| 371 | 932 | 371 | 1618 |
| 422 | 730 | 463 | 1225 |
| 742 | 442 | 762 | 87 |
| 863 | 345 | | |

The proofs use 194 original-coordinate contradictions discovered in two searches. Replaying the hypotheses against the bare incidence ledger leaves 159 distinct incompatible signed sets. Their 1,223 signed joins and 1,140 transports along original membership equivalences end at 124 contradictions with known exterior points and 70 planes forced above capacity 27. The hypotheses used for those searches have been removed from these witnesses.

Of the 59,415 previously admissible signed native tables, exactly 90 prescribe every member of one or more complete incompatible sets. Removing those tables leaves 59,325. Each of the 17 new long orbits intersects an original compulsory support at a nonshort direction, including the case where the intersection is the hole of a long orbit. Two distinct vector hosts cannot meet at a nonshort direction. Thus the unique host of the proposed long orbit must realize one of the original marked tables. The exhaustive catalogue check lists each previous carrier on a marked support and the signed contradiction eliminating it. The three arms per orbit add 51 cells to the bare exclusion count, raising it from 665,559 to 665,610.

The mask uses bit index \(2187d+t\), little-endian within each byte. Its raw SHA-256 is `5dec0e7a860d7a17de6c2d76d9df0175a7206e044bf4c71f2f08815108abbce7`. The 36 native ID bitmaps use bit \(8192m+i\) and have raw SHA-256 `7556246604b84d5998bfe9dd59f747320dc6cb2ba86bc75408a5697d4f634dec`. [Full masks and carrier witnesses](../../../../native-hole-coverage/absolute-665610-and-native-59325.json)

In a Git clone with the W102 branch fetched, the standalone verifier reads the original specimen, four raw physical membership shards, the 13 original equivalence-class shards, both physical proof archives, the 59,415-row starting bitmap, the underlying signed tables and the previous 665,559-cell mask. It uses Python's standard library.

```bash
python verify-rooted-665610.py --repo /path/to/math-work --ref origin/research/math-fleet/w102
```

## The conditional census at D(1297) = 57

The established two-carrier proof requires native mark 7 to realize table 1352 or table 1426. Exact ambient enumeration on table 1426 inspected all 925,771 projective planes, then checked every signed local choice in planes meeting a compulsory original nonshort support. A separate 326-case disjunction produced five additional forbidden long families. A direct physical survey of the other 34 native marks tested 20,470 signed tables and ruled out 2,331. Its 13,839 signed joins and 18,391 class transports end at 1,619 exterior contradictions and 712 capacity contradictions. The loss of these native tables excludes 1,276 further signed long families under table 1426. [Physical witnesses](two-native-34-physical.json)

The 1426-conditional mask contains 1,620,746 signed cells. Intersecting it with the corresponding 1,621,667-cell 1352-conditional mask gives 1,518,969 cells excluded whenever D(1297) = 57. Every one of the 51 new bare cells already occurs in both conditional masks. [Two-donor signed census](d57-both-physical-native-masks.json)

The corresponding positive census proves 69,072 implications on 12,334 distinct antecedents. For 20,231 of the implications, both donor masks still allow the antecedent. For the rest, the antecedent is already excluded for one choice of mark 7. The positive verifier checks each conclusion separately in the two exhaustive alternatives. Transitive closure of these implications with the tested geometric and signed-clause checks yielded no additional signed singleton at this checkpoint. [Positive implications](native-d57-positive-implications.json) | [Verification](d57-positive-verification.json)
