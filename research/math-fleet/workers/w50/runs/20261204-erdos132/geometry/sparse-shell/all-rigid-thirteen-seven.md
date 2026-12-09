# All rigid eight-point anchors at thirteen sites

Suppose a thirteen-point seven-distance set has at most one three-term arithmetic progression, at most three collinear sites and at most four concyclic sites. It cannot contain any rigid eight-site anchor with six or fewer distances from the published L8 catalogue. The preceding field enumeration covers 402 initially sparse anchor realizations with five or six old values and rejects 9,492 otherwise compatible completions. Of 1,567 rigid Galois orbits only three further initially sparse examples remain; the patterns 188, 494 and 495 all have four old distances. Their normalized squared lengths have monic quadratic field polynomials. The following construction also handles a pair of old spokes with no third old spoke.

If an observer has three equal spokes, the three distinct pin ends cannot be collinear, and their circumcenter gives its coordinates in the pin's oblique basis. Otherwise at most six spokes can have new lengths because three new colors are available and each occurs at most twice. Hence two of its eight spokes have old lengths. For an ordered pair of old squared radii and distinct pins, let e be their difference, d its squared norm, t=(d+r-s)/(2d), and f the point at fraction t along e. Choose any field-valued nonzero n metric-orthogonal to e. The two candidate points then have the form f ± sqrt(c)n, where c=(r-t²d)/||n||². This covers every real candidate in every archimedean embedding.

The field square test in four-old-quadratic-pins.js is exact. For c=u+v√D, with rational u,v, a square (x+y√D)² has (x²−Dy²)²=u²−Dv². The rational square roots of (u ± sqrt(u²−Dv²))/2 give all possible x; rational c additionally allows x=0. Every returned root is checked by squaring. If c is nonsquare, 1 and √c are linearly independent over the pin field. In particular the pinned squared distances of f+sqrt(c)n have exact coefficient pairs (||f−p||²+c||n||², 2⟨f−p,n⟩). Comparing each against the old scalar values and against other pairs rejects every outside-field candidate, regardless of real embedding. Checking f−sqrt(c)n gives the same equality pattern.

| L8 pattern | Candidate field sites | Admissible nonsquare pairs | Five-site compatible subsets |
| --- | ---: | ---: | ---: |
| 188 | 30 | 0 | 0 |
| 494 | 29 | 0 | 0 |
| 495 | 33 | 0 | 0 |

The earlier 402-orbit receipt is at 4c23a1f5e0a0d03a6a8615639d38b1a2bb0a71ed. The new code exports check(pattern, solution), taking the word from the L8 publication and a solution object from fourteen/solutions8.json in alonamit1729/planar-distance-sets at 78a847bf10c6e12b12b89091d19947b1f828e500. Public inputs, fields and normalization are exactly the same in both runs. This result covers rigid anchors, and the fourteen flexible patterns are graded separately.
