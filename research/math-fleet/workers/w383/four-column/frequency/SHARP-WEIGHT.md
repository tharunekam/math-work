# A sharp weighted four-column bound

Count white cells in columns z,…,z+3 over N consecutive updates of any Rule 30 orbit. Write W for their total and L for the count in the leftmost column. Then

    6N + L ≤ 4W + 6.

For the local sites a,b,c,d and the free site r to their right, put P(b,c,d) equal to 6,3,3,0,2,0,1,0 when b+2c+4d takes the values 0 through 7 (black is 1). In each of the 32 cases,
P(now)+6+white(a) ≤ 4·white_count(a,b,c,d)+P(next).
P ranges from 0 to 6, so summation proves the bound. The proof uses no left exterior site.

The coefficient six of N is optimal for these weights. The familiar five-site periodic seed 11100 shifts by two sites per update. Over five updates L=2 and W=8, giving 6·5+2=4·8, and every period repeats. The additive constant six is individually optimal since the first update with four black measured sites has L=W=0. The length-five orbit and the sharp unweighted 2/5 strip densities for widths at least five are prior results; their authors also computed the unweighted four-site 11/28 lower bound. See <https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/Rule30Open/Foundations/StripWhiteDensity.md>.

For the single seed, let the counted strip start at the origin. If N≤2L+E then 13N≤8W+12+E. Thus a center with white density one half would have lower four-column white fraction at least 13/32. More generally the lower bound on the relative four-column white fraction is 3/8 plus one sixteenth of the center white fraction, up to endpoint error. The center-density assumption is not proved here. At the reconstructed seven-phase trace with 11 total whites per seven updates and two center whites, the weighted relation is asymptotically an equality as well, if the trace is realizable for arbitrarily long times.

The warning-strict pinned gate checks the universal inequality, the explicit genuine five-period orbit, its exact counts at every multiple of five, and the finite registered-orbit statement. A queued gate by itself is not a kernel receipt.
