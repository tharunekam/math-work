# Real extension obstruction for the two exact eleven-site golden metrics

Source checkpoint: 2f5868a805095dd8f91f9af68633541b799463f1. Independent W50 arithmetic evidence only, not a root proof or publication intent.

**Theorem (ordinary exact finite certificate).** Neither of the two certified 11-site metrics, in either real embedding, can be contained in a planar configuration with at most eight distinct distances and at least twelve points. This no longer requires any valuation assumption on the additional point or on its distances.

Proof. Fix either metric, write d_ij for squared distances and g_ij=d_0i+d_0j-d_ij. Let D=2g_22-g_12² be the positive doubled Gram determinant, since g_11=2. Define X_i=g_1i and Y_i=2g_2i-g_12 g_1i. In either real embedding the squared distance is (D (X_i-X_j)²+(Y_i-Y_j)²)/(4D). The executable checks this for every ordered pair. A new point in this chart has real variables X,Y. If the resulting set has at most eight labels, all distances to the original sites are either one of the seven old squared distances or a single common fresh squared distance. The latter sites are on a circle centered at the new point. The exact census of lines and circumcircles (all pairs, all noncollinear triples) gives max line L and max circle C with L+C<11. This proves that the old-distance hits contain three noncollinear sites. Circle coverage follows because any circle containing >=3 distinct points has a noncollinear triple; line coverage uses all pairs.

For each such triple i,j,k and each ordered assignment r,s,t of old squared distances, subtract the two distance equations from the first. The resulting two linear equations have nonzero determinant because the triple is noncollinear. Solve by Cramer's rule over Z[t]/(t²-3t+1), retaining the common determinant E and numerator coordinates U,V. In the code the quadratic numerator for distance to h is D(U-E X_h)²+(V-E Y_h)², and the common denominator is 4D E². Both real embeddings of the golden field are injective, so ring equalities and inequalities of labels can be tested exactly by pair equality; all denominators are nonzero in both embeddings. First test the assigned distance r, then check the remaining two assigned distances, reject coincident sites, and count the distinct values outside the old palette. Zero assignments survive. This is exhaustive for real points, including points with coordinates outside the golden field (the noncollinear triple forces their chart coordinates into that field).

Exact output:
```json
[
  {
    "case": "A",
    "max_line": 3,
    "max_circle": 5,
    "noncollinear_triples": 156,
    "assignments": 53508,
    "first_distance_passed": 3158,
    "surviving_assignments": 0
  },
  {
    "case": "B",
    "max_line": 4,
    "max_circle": 5,
    "noncollinear_triples": 140,
    "assignments": 48020,
    "first_distance_passed": 1680,
    "surviving_assignments": 0
  }
]
```

Reproduce: node w50_golden_extensions.js. A separate locally executed Python implementation used coefficients in the original anchor basis and the quadratic form g (rather than this transformed chart), with independent arithmetic and loops, obtaining the same line/circle maxima, triple counts, assignment counts, first-distance passes, and zero one-point extensions. Its source is not yet in this commit. No Lean kernel acceptance is claimed.

Consequence: if a real configuration with at most eight distances contains either golden boundary metric as a subset, it is exactly that 11-site set up to the normalizing similarity. The conclusion is not an unconditional classification of all 11-site configurations; the previous specialization hypotheses are still required to identify these two metrics. The unrestricted root remains open.

Ownership check: operations registry blob 67354c79d2acb77ef05f5d4169ba0909fef71da2 (subsequent refresh retained generation 3 through 08:03:25Z Dec 9), W9061637 and W9061638 active through 08:03:25Z and 08:01:48Z. Both exact child scopes protected; checker runs queued. W116 manifest pinned fork head 37d2b9048521ac00ac77a6b6ef202e8cb89cb3e8 read; #206831 exact covering parent file confirmed. Canonical head 615a40c937d1128fe7bfd2efc038a9e6708644a6, fork main 685422d9bdcba9e1481394a1fe219a5c18cc1048. 19 all-author open title matches, no root title; no submission. Provider 47717898983 and historical gates 48031861010,48032105606 passed; 48032649103 failed and replacement 48237822591 queued. Signed entries and archive bytes not freshly verified.
