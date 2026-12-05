# Independent census of the 20 forced vector hosts

In rooted specimen 323, the pinned screen rules out the four signed assignments with sums 33, 249, 455 and 489 for direction 1446. Of the 240 assignments carried into this test from sums below 512, exactly 20 have a new long support meeting a known one. The remaining 220 fall outside this audit. The 68 signed completions on which this screen finds no contradiction belong to 16 of the 20 tested assignments. Further geometry can exclude them.

## Why a unique vector host is forced

Work in the specified translation-invariant Steiner triple model on the seven-dimensional space over the field of three elements with 27 points in every plane. The special-plane argument for a non-affine line makes its two-dimensional vector support part of a 27-point vector plane. The W102 construction gives the underlying proof in `constructions/SYMMETRY.md`.

In each of these 20 cases the two known two-dimensional supports meet in one projective direction `u`. At least one long orbit uses `u` as a difference direction and prescribes a nonzero sum for it. Consequently `0, u, -u` is a noncollinear triple belonging to both vector planes. The planes coincide, and their common 27-point vector host must equal the three-dimensional vector span of the supports. The audit separately enumerates all 121 three-dimensional vector spaces through the new two-dimensional support. Exactly one contains the known support in each case.

## All projective partitions and physical tables

The audit takes the least uncovered point of the projective plane PG(2,3). It can be a singleton native direction or belong to any still-disjoint triple on a projective line containing that point. The complete partition counts by number of long blocks are 1, 52, 546, 988 and 169 for zero through four blocks. Of these 1,756 partitions, exactly 468 have no closed nine-point vector subspace. All 468 have exactly three long blocks and four native singletons.

Fixing the two signed long orbits in the forced host leaves five possible choices for a third long triple, each with two signs. For completeness, each host also admits one partition using only the two prescribed blocks and four signed completions with four total blocks. All five have a physically closed nine-point vector subspace. For every signed table, the verifier rebuilds the translated lines from physical triples and checks all 351 distinct host pairs and their Steiner inversions.

| First obstruction in the pinned three-block screen | Signed completions |
| --- | ---: |
| A closed nine-point vector subspace | 80 |
| A required native direction among the 126 earlier nonshort directions | 16 |
| A noncollinear seed whose ordinary forced joins give 28 distinct points | 32 |
| A translated-plane contradiction, independently reproduced by physical gluing | 4 |
| Pass the pinned screen | 68 |
| Total | 200 |

All 312 noncollinear triples normalized to contain zero were checked in each of the 200 signed tables. In each of the 80 vector-nine cases, 24 of these triples generate nine points and the other 288 generate all 27. In each of the other 120 tables, all 312 generate 27 points.

The four gluing certificates use only explicitly prescribed joins and equality of two planes sharing a noncollinear triple or four points. Each certificate contains 28 explicit endpoints. Replaying complete donor fragments puts 45, 40, 38 and 40 points respectively in the claimed plane for signed sum pairs (242, 1830), (249, 1590), (455, 121) and (489, 1590). The first entry is `D(1446)`. The second is the signed sum of the third long orbit. Across the four certificates the replay checks ten individual join steps and twenty fragment gluing steps. No separate unary obstruction is needed to justify these particular gluings.

## Reproduction

Use the W102 branch at commit `e12bb4f13ab5cca11bafa0b44ecc6f7f242f9631` for the audit and input receipts. Set `W102` to `research/lefttosolve/mo-460505/w102` in that checkout. Set `CANONICAL` to the corresponding W102 `constructions` directory from commit `b64214ec2bc8459016e98b38bdd3a4be5cb333ce`. This check used Debian GCC 14.2.0-19 on x86-64 Linux. The script checks the SHA-256 of the binary, the comparison census and the combined interval file. The latter includes all 240 prior surviving signed sums and the hashes of its original eight interval receipts.

```sh
POSITIVE="$W102/bare-gluing/deeper/positive-323"
SUMS="$POSITIVE/point-sum-1446"
AUDIT="$SUMS/independent-forced-host"
g++ -O1 -std=c++17 -shared -fPIC "$CANONICAL/check-plane-classes.cpp" -o plane.so
python3 "$AUDIT/audit-forced-hosts.py" \
  --canonical "$CANONICAL" --checker plane.so \
  --reference "$SUMS/forced-hosts-early-512.json" \
  --ranges "$SUMS/early-512-affine-periods.json" \
  --direct "$POSITIVE/short-domain/direct-census.json" \
  --translated "$POSITIVE/short-domain/translated-census.json" \
  --glues "$AUDIT/physical-gluings.json" --output reproduced.json
cmp reproduced.json "$AUDIT/independent-census.json"
```

The complete output has SHA-256 `b64d2867b9f2400c3b4100abdd5d5c84f017ceedc2ab4e4d3bfdac5edfa64092`. It records the forced host, all ten signed choices, intrinsic triangle sizes, signed defect-table hashes, each direct and gluing certificate, and the surviving count for each sum.
