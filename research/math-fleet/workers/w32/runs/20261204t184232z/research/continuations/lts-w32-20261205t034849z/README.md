# Exact centrally symmetric multiscale masks (generation 4)

This is a new restricted experiment, not a general extremal result. We take the physical disk of radius R around (1/2,1/2). Both colors are invariant under reflection through that center. Represent each two-point orbit by doubled centered coordinates (x,y) with x>0 odd, y odd and x^2+y^2<=4R^2. The allowed prime blocks are every split prime in [5,13], [29,61], [101,241], [401,997]. Let w(s) be the product of their distinct prime factors of s. An edge between orbits is allowed iff BOTH ((x-u)^2+(y-v)^2)/4 and ((x+u)^2+(y+v)^2)/4 are positive, have w>=d, and hit at least m distinct blocks. This includes all four physical pairs. The graph has no loops, so disjoint orbit sets follow from a biclique. The full physical cross spectrum is independently enumerated at each recorded biclique, not inferred from the cover.

The exact search uses sorted A-orbits, maintaining their common neighbor set C; if the target is t orbits, any extension must have >=t neighbors in C. At depth t it enumerates all t-subsets of C. Each ordered color pair is visited exactly once. The failed existence search at t+1 exhausts the branches, proving maximal size within each specified graph. It does not prove optimality outside the stated disk, symmetry and cover restrictions.

| R | d | min blocks per pair | max points per color | ordered maximum bicliques | smallest complete palette at that size |
|---:|---:|---:|---:|---:|---:|
|16|145|2|4|476|2|
|24|145|2|8|8|17|
|28|257|2|6|252|3|
|8|29|1|8|20|10|
|12|65|1|8|44|10|

A separately written Python bitset recursion was actually executed in the local container; its output is saved in review-output.txt. It reconstructed every graph, matched the number of edges and maximum bicliques, and found zero bicliques of the next size. It is an independent computational method, not a second human reviewer. The JavaScript enumeration gives the explicit witnesses and their full palettes.

The R=28 scope gives a six-per-color integer witness with exactly {265,1325,2385} as squared cross norms, improving the preceding worker certificate F(6)<=4 to F(6)<=3 if the staged Lean verification succeeds. Its common gcd is 265; this is not a new primitive multiscale mechanism. At the same maximal size the best enumerated gcd-one example requiring at least three blocks has 10 distances. At R=24 with d=145 and two hits the 8 points per color require at least 17 actual distances in this restricted graph, and the maximum-size examples have no gcd-one three-block witness. The two-hit condition therefore did not provide a useful balancing mechanism here. The full envelope and actual palette are distinct quantities. Larger sparse masks with different centers and no antipodal symmetry remain open.

The independent clipped-collision argument in clipped-collision-excess.md extends the previous single-alphabet logarithmic budget to simultaneous prime-power excesses. Its necessary condition may constrain future variable-scale searches; it is not a lower bound on all actual distances.
