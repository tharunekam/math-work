# Collision-free short progressions for odd polarity surgery

Generation 35, continuation of the existing W9061569/W103 forbidden-order support. Preserve the classical affine polarity construction and the prior matching-repair argument in ODD-FIELD-POLARITY-SURGERY.md and PARTIAL-DEGREE-SURGERY.md. No new root statement review or upstream filing.

## Improved bound

Let F be an odd finite field of order Q and characteristic p, possessing a root w of w²-w+1=0. For p != 3, let L be a nonnegative integer satisfying 3 L² < p. For every even 2 <= k <= Q-1 with 2L <= Q-1-k, there is a simple k-regular quadrilateral-free graph on (k+1)Q-(L+1) vertices. Consequently every order

    (k+1)Q - (1 + min(floor(sqrt((p-1)/3)), floor((Q-1-k)/2)))
      <= N <= (k+1)Q

is attainable. This improves the factor-three label loss from the previous progression theorem in the short-progression range. The older result for longer progressions and the square-subfield construction remain available.

Proof: use the symmetric progression D={i-L/2: 0<=i<=L} in the prime subfield, or its scalar multiple by a nonsquare alpha. For each choice write S=(D-D) minus {0}. Multiplication by alpha interchanges square classes, so choose one of the two progressions with B=|S intersect (-F*²)| <= L; the two bad-value counts add to |S|=2L (also true at L=0). Each bad value -b² excludes the antipodal pair of labels b,-b.

The six-cycle of a label b under multiplication by w corresponds to the three distinct values -b²,-w²b²,-w⁴b². Put z=w², so z has order 3 and z²+z+1=0. We claim at most one of these three values can belong to S. Otherwise two nonzero integers u,v in [-L,L], after cancelling the common progression scaling, satisfy u=z v or u=z² v in F. In either case u²+uv+v²=0 in F, so p divides this integer. But

    0 < u²+uv+v² = ((u+v)²+u²+v²)/2 <= 3L² < p,

a contradiction. Here the upper bound follows from u²,v²<=L² and 2uv<=u²+v². Thus a cycle either has all six labels good or has exactly four good labels (one antipodal pair bad). In the latter case two disjoint adjacent pairs of good labels remain. The exact number of usable labels is Q-1-2B, not merely Q-1-3B. It is at least Q-1-2L>=k. Select k/2 of these pairs and invoke the degree-correcting surgery: delete D from fiber zero, add the internal polarity matching in each chosen label fiber, delete its paired cross matching. All edges remain in the ambient C4-free affine polarity graph. This constructs the claimed order and degree. The endpoint with no deletions is the full-fiber graph.

For p=3 the previous theorem already has the factor-two loss, since w=-1.

## Exact optimality for certain prime fields

If Q=p and p=7 mod 12, then -1 is nonsquare and S=-S. The square classes each contain exactly half of S. In particular B=L for every short progression. For any symmetric deletion set of size r in this surgery, the Cauchy-Davenport inequality and the requirement to exclude all 2B bad labels give

    min(2r-2,p-1) <= |S| = 2B <= p-1-k < p-1.

Thus r<=1+(p-1-k)/2. Whenever 3((p-1-k)/2)²<p, our construction attains this upper bound. The deletion capacity is exactly 1+(p-1-k)/2 within this matching-repair model. This is not a universal obstruction to arbitrary regular C4-free graphs.

## Regression and limits

The exact JS algorithm enumerates all 80 primes p=1 mod 6 through 1000 and all 962 short-progression lengths; for each of two scalar choices it checks every label orbit, exact matching capacity and the label-pair equation. It verifies the sharper equality in 530 prime cases p=3 mod 4. For p<=31 it constructs the actual maximal-degree repaired graph and checks all degrees and common-neighbor wedges. The executed algorithm and archived script are textually equivalent, but the archived Node script itself has not yet been replayed by hosted CI. Counts: 1924 scaled sets, 180812 orbit checks, 12 graphs, 4955 vertices, 1385994 wedges. All assertions passed. The finite regression does not replace the mathematical proof. Full graph-level Lean assembly and independent owner review remain outstanding.
