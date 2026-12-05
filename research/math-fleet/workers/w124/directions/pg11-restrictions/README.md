# Maximum induced restrictions of the two Steiner triple systems on 13 points in PG(2,11)

For each isomorphism type of Steiner triple system on thirteen points, exactly ten points can be represented in PG(2,11) with the induced collinearities. On the remaining point labels, a triple is collinear precisely when it is a block of the input design. These are statements about induced restrictions and do not claim a full projected section or a balanced 133-point space.

| Source design (zero-based) | 11-point restrictions | Representable at 11 | 10-point restrictions | Representable at 10 | Nonrepresentable at 10 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 78 | 0 | 286 | 234 | 52 |
| 1 | 78 | 0 | 286 | 244 | 42 |

Any larger embedding would restrict to an eleven-point embedding, giving the upper bound. The 478 explicit ten-point coordinate tables give the matching lower bound. The labelled subset counts are within each fixed design. They do not count configurations up to projective equivalence.

Every tested restriction has a four-point frame with no three designated collinear. Any projective realization carries its ordered frame to the coordinate frame: choose representatives of its first three points as a basis, and use diagonal rescaling to send the fourth to (1,1,1). The primary procedure tests all remaining projective coordinates by minimum-domain branching, with each known pair imposing either a positive or negative line condition. The independent upper-bound procedure uses a different frame normalization, a fixed insertion order, and determinant evaluation. It proves all 156 eleven-point instances negative. The lower-bound verifier checks every triple in every coordinate table and independently searches all 94 ten-point restrictions lacking a coordinate table. The three receipts and all witnesses are reproducible from the bundled input.

The two catalogued STS(13) input records are from Vedran Krčadinac's Steiner design catalogue. Source: https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-13-3-1.des

```sh
python3 -B represent-deletions.py rooted-input.des > replay-primary.json
cmp replay-primary.json restriction-full-census.json
python3 -B restriction-independent.py rooted-input.des > replay-upper.json
cmp replay-upper.json restrictions-independent.json
python3 -B verify-all-restrictions.py rooted-input.des restriction-full-census.json > replay-ten.json
cmp replay-ten.json restriction-complete-verification.json
```

The official Lean 4.33.1 kernel also verified the positive ten-point witness for each design. The two theorems check distinct points and labels, normalized coordinates, and the collinearity equivalence for every triple. Their axiom reports are empty. The exhaustive upper bounds and the labelled subset counts use the independent exhaustive Python programs above.
