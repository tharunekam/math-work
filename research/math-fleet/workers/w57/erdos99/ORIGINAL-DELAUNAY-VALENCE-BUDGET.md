# Original Delaunay valence defect budget

2026-12-10 UTC, w57 generation 3. Written consequence of ORIGINAL-DELAUNAY-STRAIN-BUDGET.md, not Lean-verified or independently reviewed.

Use that note's notation: B bad-radius faces, L good long faces, E nonnegative excess on good faces, b original hull boundary sites. Exclude all vertices on the hull boundary or incident to a bad/long face; at most b+3(B+L) vertices are excluded. Every remaining vertex is interior with every incident face good short, and the full cyclic fan belongs to the ORIGINAL Delaunay triangulation.

For a good short face with side lengths a,b,c in [1,3/2], let x=a^2-1,y=b^2-1,z=c^2-1. Its angles differ from pi/3 by at most 3(x+y+z). For the angle theta between sides a,b, the cosine law gives

    |cos theta - 1/2|
      = |a^2+b^2-c^2-ab|/(2ab)
      <= (x+y+z+(ab-1))/2
      <= 3(x+y+z)/4.

The last step uses 2ab<=a^2+b^2 and ab>=1. Moreover sin theta=2 area/(ab)>=(sqrt(3)/2)/(9/4)=2 sqrt(3)/9>1/3. On the interval between theta and pi/3 the sine is >=min(sin theta,sin(pi/3))>1/3, since sine is concave on [0,pi]. Apply the mean value theorem to cosine to obtain the angle estimate (in fact 9/4 instead of 3).

For each nonexcluded site p let d_p denote its full ORIGINAL Delaunay degree. The angles of its incident faces sum to 2*pi and there are exactly d_p such faces. Therefore

    (pi/3)|d_p-6| <= sum_{faces T incident to p} |angle_T(p)-pi/3|.

Sum over all nonexcluded vertices. Each good short face contributes at most 9 times its total squared-side excess, counting at most three incidences. By the previous strain budget, the sum of these face excesses is <=50 E. Hence

    sum_{p nonexcluded}|d_p-6| <= 1350 E/pi.

In particular the count of ORIGINAL vertices of Delaunay degree not equal to six is at most

    b+3(B+L)+1350 E/pi = O(D+c) = O(D)

when C is a minimum diameter cover. This is uniform over all Delaunay triangulations, including arbitrary cocircular diagonals.

There is a further original-label consequence: for each real eta>0, the number of good short faces containing any side with squared-length excess >=eta is at most 50 E/eta, by the nonnegative strain sum. Excluding their vertices as well leaves at least n-b-3(B+L)-150E/eta-1350E/pi original sites with degree exactly six and all six incident faces having all squared-side excesses <eta. The constants are not optimized. Unlike a fixed short-edge graph threshold count, the valence estimate refers to the full Delaunay triangulation and incurs only O(D) exceptions before choosing eta.

This does not imply a common exact triangular lattice phase, nor that an original near-unit triangle has any unit side. A sufficiently tiny positive strain at positive density remains compatible with the budget. A next step is to use the O(D) disclination/large-face vertices to build exact-boundary cages or a collective deformation, with careful attention to nontrivial periods and original versus auxiliary sites. No unrestricted proof or new native geometric theorem is asserted.
