# Sample 323, first host 3 and second host 1392

This pair of signed hosts cannot extend to a translation-invariant candidate with 27-point noncollinear triangle hulls. The result concerns one rooted partial structure on 2,187 points in the search for `mo-460505`.

The minimum remaining host orbit after choosing these two hosts is orbit 23. Its 2,820 signed placements give 2,756 canonical failures and 64 canonical positives. Of those 64, an actual physical obstruction excludes 59 (58 at the original intersection step and one recovered from a separate direct certificate). The other five require a fourth-orbit census. Every signed placement in a path is numbered from one. Orbit identifiers are numbered from zero.

| Third placement | Compulsory fourth orbit | Fourth signed placements | Fourth canonical positives | Closure |
| ---: | ---: | ---: | ---: | --- |
| 135 | 20 | 2,244 | 1 | The one positive admits an oversized triangle. |
| 1177 | 35 | 1,964 | 2 | Conditional intersections exclude both. |
| 1178 | 35 | 1,964 | 1 | Conditional intersections exclude the single positive. |
| 2353 | 35 | 2,068 | 6 | Five have direct geometric obstructions. Fourth host 1091 fails every fifth placement. |
| 2354 | 35 | 2,068 | 8 | Seven have direct geometric obstructions. Fourth host 1091 fails every fifth placement. |

Each of the two distinct fourth hosts numbered 1091 requires orbit 32 next. Every one of the 1,464 signed fifth placements in each branch has a mandatory triangle that generates at least 28 points. Across eight compulsory orbit domains this gives 16,056 signed placements. The verifier reconstructed the orbit choices, their full signed order, the host assignment of every canonical positive, and the nested parent/child links. It physically replayed 75 noncanonical terminal certificates on their actual defect tables. They comprise 64 oversized triangle hulls, seven closed nine-point subsystems, three contradictions between forced sums and one four-point intersection contradiction.

The standard coordinator resumes through `nodes/`, `receipts/`, `geometry/` and `pruned/` in `bare-gluing/deeper/positive-323`. The top node is `3faa163bb92e58c7d12bde071a6a0d5ebf00ac8941bb76550707fe795fe0a9e7`. Its complete signed receipt is also in `case-1392/canonical-third.json`. The independent recursive evidence ledger is in `case-1392/closed-subtree.json` at commit `456620ca8dc40a968ad7453a4973e824cd58386d`. All four local reservations are released through `5475b8b062d2ee981556a807e98b409d59d6f6b1`.

## Replaying the result

Set `CANONICAL` to an extract of the W102 `constructions` directory from commit `b64214ec2bc8459016e98b38bdd3a4be5cb333ce`. Set `DEEP` to the W102 `bare-gluing/deeper` directory on the worker branch, `SCOPE=$DEEP/positive-323`, and `CONTROL=$DEEP/../continuation-control`. Run from a normal Python environment with assertions enabled.

```sh
python "$CONTROL/verify-closed-positive-tree.py" \
  --canonical "$CANONICAL" --geometry "$DEEP" --scope "$SCOPE" \
  --output checked-tree.json
```

This verifies every physical terminal proof directly and checks canonical output against the complete independently reconstructed signed order and SHA-256 evidence. To recompute every canonical result from the tables, also pass `--checker` with the worker's pinned compiled `check-plane-classes.cpp` shared library. Its SHA-256 digest is `9fbfb6803f5eccec9aedb331b36b5b53115e0ca432a5ed960a492ec2bf4a3862`. Each canonical row records its status and concrete witness or successful global counters.

## A consequence for the bare specimen

Removing unneeded assignment hypotheses yielded 25 distinct forbidden conjunctions from 29 new exemplars and 25 certificate digests. Twenty-two conjunctions contain no full previous forbidden conjunction. One is a single fact, the short assignment `D(1446)=0`. The geometric replay uses the 218 originally prescribed signed differences plus these two orientations of one new short direction.

Starting from the two triangles of sizes six and seven, the initial common-plane assumption produces a 15-point joint hull. A third seven-point fragment shares a noncollinear triple with it. Adding that fragment and taking forced joins gives 28 points. The first two generated planes must therefore be distinct, so their three shared points 4, 64 and 1067 lie on one line. Its ternary sum is 1132. With its signed differences prescribed, the actual triangle on 0, 16 and 28 grows to 28 points. The full ordered joins and noncollinearity witnesses are recorded at `d42e31c1fb3e546d58d097bb1735dc4cd51351e9`.

Across the original 167,076 signed native host choices in 36 orbits, the expanded bank rules out 448 individual placements. Of these, 432 match the forbidden short direction and 16 satisfy the second new two-fact rule. On pairs, 67,016,056 structurally compatible signed choices match a proven clause, including 1,804,408 whose exclusion requires both hosts together. The previous 31 clauses ruled out 894,728 compatible pairs, so the increase is 66,121,328. The proof bank is `a59a3288ec8931a93ea0fbeabf2e2d16be932da9`. Every single-host exclusion was independently replayed on the full host table. The representative pair for each of 21 realized clauses was checked in both insertion orders.
