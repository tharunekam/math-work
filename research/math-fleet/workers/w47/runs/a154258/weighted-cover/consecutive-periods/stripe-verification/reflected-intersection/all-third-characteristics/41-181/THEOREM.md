# The two characteristics 41 and 181 cannot both occur in a three-row obstruction

**Theorem.** For either input parity, an arbitrary finite regular background together with the prime characteristics 41, 181 and one unrestricted odd prime Q always leaves an admissible shift outside all forbidden residues. Each characteristic in the statement has one independently assigned forbidden shift residue. Here a prime is regular when its normalized Fibonacci period d=T/gcd(T,6) is 1, a power of two, an odd prime power, or twice an odd prime power.

Work on the sixteen eligible even-even index phases s=2h+12i, t=2g+12j for each parity, and the 64 labels obtained by specifying i,j modulo two. The 41 row depends only on this binary label and the pair of first quinary digits. The period-90 characteristic 181 depends only on the first ternary and quinary digit pairs. Thus on each phase, for every residue at 181, its entire forbidden set is a 9×25 Boolean matrix. These coordinates can be chosen independently prior to imposing the 181 equation.

## A rectangle of choices outside both rows

The all-phase regular ternary mass is strictly greater than 2/9 and therefore at least three of its nine first-digit pairs survive with positive mass. For a fixed binary label and forbidden residues at 41 and 181, make a graph on the nine ternary pairs. A pair of distinct vertices is joined if the union of the 41 quinary mask and the two corresponding rows of the 181 matrix leaves quinary survivor measure strictly greater than 2/25. We use sufficient tests for these edges, which need only guarantee the stated measure. When the complement graph has no triangle, any three actual surviving ternary digits contain an edge. Its two endpoints and at least three common quinary first digits now form a full rectangle of choices outside 41 and 181. The surviving quinary mass shared by the two rows exceeds 2/25. All chosen restrictions are constant across higher binary digits of this fixed label.

For the first edge test unite the three raw masks and count their bits. An at-most-three-bit union passes since regular quinary survival exceeds 5/25. If needed, fix the residues at 5 and 11 by CRT to w modulo 55, intersect the masks with the quinary digits allowed by both low rows, and compare that union cardinality to the phase-specific support entry minus three. Those support entries arise by rounding the actual absolute phase mass upwards in units of 1/25, so the strict measure implication is justified. The quinary support table and binary full-signature bounds are the same data archived at 2404af57306b8287acc9553b9c61b1e040145c57.

Call a binary label good when its certified complement graph has no triangle. For a fixed signature at 3,7,23, let m count the good labels that still have an allowed low binary lift. Subtract the low-surviving raw capacity of all other labels from the full, absolute binary lower bound. This proves a lower bound for the final binary survivor mass on good labels without distributing a global bound proportionally. The strong initial target is max(1/32,m/1024).

| Parity | Initial joint choices | Coarse pass | Additional tests conditioned at 5,11 | Remaining after the strong test |
| --- | ---: | ---: | ---: | ---: |
| Even | 3,584,343 | 3,576,699 | 420,420 | 13 |
| Odd | 3,584,343 | 3,581,799 | 139,920 | 51 |

The initial choices run over 41·181·483 possibilities on each parity. The 13 and 51 remaining tuples still have positive margins above 1/128: the respective minima of mass minus 1/128 on those tuples are 1640877045525763/2^60 and 5811874405494019/2^60. Their minima of mass minus m/4096 are 4455626812632323/2^60 and 8063674219179267/2^60. All other tuples meet both of these weaker requirements immediately.

## Restricting the arbitrary third characteristic

A three-exception cover must have all normalized orders supported on 2,3,5 by THREE-EXCEPTION-SEVEN.md. If 15|d(Q), use the surviving 2×3 rectangle on a good label. The reflected-intersection result at 084b472ce35657332818f7632268514050d1969f shows that two distinct ternary translations of the Q sum curve cannot contain three quinary points of this grid simultaneously. The admissible phase ensures the required noninverse ternary translations.

If 25|d(Q), fix either selected ternary coordinate. The common remaining quinary mass exceeds 2/25 and a row projected to quinary order at least 25 meets at most 2/25 of that full coordinate. If 9|d(Q), the one-coordinate ternary bound on an admissible phase is at most 1/9, as in the earlier reflected-intersection proof. On any phase and for every forbidden residue at 181 there are at most two quinary digits whose 181 matrix columns have two or more hits (two on the even parity, one on the odd). Among the three common surviving quinary digits choose one outside these columns. At this fixed quinary digit at most one of the nine ternary digits is removed by 181, while 41 is already avoided. The surviving ternary mass then exceeds 1/9. The finite column test is included in the audit.

Consequently an exceptional Q must have d(Q)=2^a q, where q is 3 or 5 and a≥2. On each good label the rectangle allows two distinct ternary alternatives or two noninverse quinary alternatives, respectively. The two reflected translates then admit at most two binary image pairs on that label, out of N=2^(2a−5) for a≥3. All good labels combined would have surviving mass at most m/(32N). Since the actual mass exceeds m/4096 on every tuple, all a≥6 are impossible. Repeated characteristics and regular Q are already covered by the earlier two-exception theorem.

## Complete finite cases a=2,3,4,5

The normalized-order products for a≤4 were established in d817cf65a09d8a2c12055cf0ebd9affa6748a9ef. The two additional products are

* d=96: 115561578124838522881.
* d=160: 23725145626561·281490241·1999653272832963841.

For each normalized order d evaluate G(d)=gcd(F_(6d),F_(6d+1)−1) and strip all factors shared with G(d/l), l prime dividing d, with their full multiplicities. The code checks that the exact remaining integer equals the displayed product. For all four factors it exhibits a complete Lucas n−1 proof: the full predecessor factors completely into trial-verified primes, and a separate unit-order witness at each such prime obtains full order divisibility in every prime characteristic dividing n. This proves primality without a probable-prime assumption.

A first ternary-only candidate must hit at least two ternary digits on every covered good binary subtype. A first quinary-only candidate must hit at least three quinary digits there. Enumerate the exact (forbidden residue, binary subtype) matrices by recurrence. For the new d=96 and d=160 fields, any given residue has at most four high subtypes out of 2048; in particular no more than 1/128. The inherited census gives the same 1/128 exclusion for all older candidates apart from 241,2161,103681 and the distinguished 41 or 107. A repeated 41 is redundant, and Q=107 is already excluded by the earlier 41/107 theorem. For the remaining three candidates the largest high-subtype fraction is 1/32, so only the 13/51 tuples that had failed the strong binary criterion need testing.

At every candidate high residue, intersect its high-subtype set with the good labels and the actual three low dyadic exclusions. If this intersection has smaller raw mass than the lower bound on good survivors, it cannot cover every good binary lift. Among the 1300 even and 1224 odd tests only 110 even and 60 odd tuples remain.

Finally fix the binary subtype i modulo 4 and j modulo 2. The third candidate removes a mask in exactly one of the two odd-primary coordinates. Keep the other dimension's mask for the base pair. In the ternary coordinate define t as three minus the number of first-digit pairs forbidden by its unary row. In the quinary coordinate define u as the mod-55 phase support minus the union cardinality of the 41 and third quinary masks after the actual 5 and 11 exclusions. When both are positive, enumerate the t-subsets of the permitted ternary digits and take the intersection of their row neighborhoods in the 181 matrix and the permitted quinary digits. If each such intersection has fewer than u elements, a complete t-by-u forbidden rectangle is impossible. Hence some actual product of surviving primary choices escapes all three fields. Charge any uncertified binary subtype its total raw mass surviving 3,7,23 and subtract from the absolute full-signature lower bound. All 170 terminal checks pass, with minimum binary margins 172777662885604611/2^60 even and 104891066207644931/2^60 odd.

Periodic lifting supplies actual indices s,t>1. Applying Dirichlet to the reduced prime residual progression gives infinitely many represented integers in each arithmetic progression whose odd prime factors fall in this regular-plus-three class. A154258's pointwise assertion for all integers remains open.

Run `node verify.mjs` alongside the two included data inputs and compare its JSON with `results.json`. The binary thresholds, all terminal possibilities, new primitive products and order witnesses, and exact high-incidence matrices are replayable from ordinary integer arithmetic. The separate programs inherited from the earlier papers establish the stated global survival and curve-intersection bounds.
