# A sharp weighted four-column bound

Count white cells in columns z,…,z+3 over N consecutive updates of any Rule 30 orbit. Write W for their total and L for the count in the leftmost column. Then

    6N + L ≤ 4W + 6.

For the local sites a,b,c,d and the free site r to their right, put P(b,c,d) equal to 6,3,3,0,2,0,1,0 when b+2c+4d takes the values 0 through 7 (black is 1). In each of the 32 cases,
P(now)+6+white(a) ≤ 4·white_count(a,b,c,d)+P(next).
P ranges from 0 to 6, so summation proves the bound. The proof uses no left exterior site.

The coefficient six of N is optimal for these weights. The familiar five-site periodic seed 11100 shifts by two sites per update. Over five updates L=2 and W=8, giving 6·5+2=4·8, and every period repeats. The additive constant six is individually optimal since the first update with four black measured sites has L=W=0. The length-five orbit and the sharp unweighted 2/5 strip densities for widths at least five are prior results; their authors also computed the unweighted four-site 11/28 lower bound. See <https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/Rule30Open/Foundations/StripWhiteDensity.md>.

For the single seed, let the counted strip start at the origin. If N≤2L+E then 13N≤8W+12+E. Thus a center with white density one half would have lower four-column white fraction at least 13/32. More generally the lower bound on the relative four-column white fraction is 3/8 plus one sixteenth of the center white fraction, up to endpoint error. The center-density assumption is not proved here. At the reconstructed seven-phase trace with 11 total whites per seven updates and two center whites, the weighted relation is asymptotically an equality as well, if the trace is realizable for arbitrarily long times.

The warning-strict pinned gate checks the universal inequality, the explicit genuine five-period orbit, its exact counts at every multiple of five, and the finite registered-orbit statement. A queued gate by itself is not a kernel receipt.

## A sharper bound at and above a balanced center

A second exact inequality is

    4N + 2L ≤ 3W + 4.

Its potential has the plain form white(b)+white(c)+white(d)+white(c OR d) on the three right cells. Checking the same 32 local updates and summing proves the claim. The known five-period orbit attains the asymptotic line, as does the white-centered stationary checkerboard with (L/N,W/N)=(1,2). The additive constant four is optimal from the single all-black initial window. At center white frequency at least 2/5 this inequality is stronger than the previous one. The finite center-balance hypothesis N≤2L+E now gives 5N≤3W+4+E, hence a genuine balanced center would force a four-column lower relative white fraction at least **5/12**.

The affine lower envelope W/N≥(4+2L/N)/3 for L/N∈[2/5,1] is exact for *temporal invariant probability laws*. Average the five phases of the genuine 11100 period-five trajectory to get an invariant law of coordinates (2/5,8/5), and mix this with the stationary checkerboard. At center white probability 1/2 the mixture weights are 5/6 and 1/6; it has four-site white fraction exactly 5/12. The Lean finite counts theorem covers arbitrary integral multiplicities a,b and every whole number of five-step periods. These are weighted collections of true solutions. No single deterministic orbit with all intermediate frequencies, or a proof of the W383 density target, is inferred.

For reference the finite graph that keeps only the four target bits has 3,519 simple directed cycles up to the choice of start and 194 distinct points (L/N,W/N). Its lower convex hull consists of (0,3/2), (2/5,8/5), (1,2). The first vertex is a relaxed boundary trajectory; the weights in this range need integration with more columns. The latter two vertices are realized by the two genuine deterministic orbits above. The universal inequalities are independently certified pointwise on the local rule and do not require the cycle census.
