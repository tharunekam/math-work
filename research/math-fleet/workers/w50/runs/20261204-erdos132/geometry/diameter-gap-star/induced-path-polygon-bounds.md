# Four-disk separation at D/d ≥ 1969/1250

The induced-diameter-path proof of induced-path-eight-fifths-audit.md extends down to D/d=1969/1250=1.5752. Here d denotes the second-largest distance. This note derives its finite rational verification and specifies which parts are ordinary geometry. The companion integer checker uses only built-in arbitrary-precision integers. Run it with `node induced-path-polygon-bounds.js`.

Measure distances in units of d, and put T=1969/1250. Only T≤D≤φ matters, since a larger ratio excludes induced diameter paths by the four-point projection inequality. Use the same coordinates U=(−D/2,0), V=(D/2,0), P=(p,y), Q=(−q,z), with y,z positive. From subtracting squared distances, p,q≥(D−1/D)/2≥(T−1/T)/2>.47. Also p+q≤1 from |P−Q|≤1, so p,q<.53. The ordinates satisfy

    y = sqrt(D²−(D/2+p)²),    z = sqrt(D²−(D/2+q)²).

The expression in the radicals increases in D for these p,q. Substitution gives y,z>.86; both are ≤1 and have the same sign. Let I consist of points within unit distance of all four path sites. We prove diam(I)<T−1=.5752.

## Bounding the four unit disks by rational polygons

Fix a rational interval [l,u] containing p. Then q≤v=1−l. A point (X,Y) in I satisfies |X|≤1−T/2. A Pythagorean triple A²+B²=G² with A,B>0 gives the two half-planes A X+B Y≤G−AT/2 and −A X+B Y≤G−AT/2 from the U,V disks. Use the upper triple (1640,1281,2081).

Write f(s)=sqrt(T²−(T/2+s)²). For each lower tangent triple (A,B,G) from the table below, f(s)+(A/B)s is decreasing on the interval of possible abscissae. Its derivative is at most −(T/2+s)/T+A/B<0; the last strict inequality is checked exactly at the common lower bound. The actual ordinates at D are ≥f(p),f(q). The P and Q disks therefore imply

    −A X−B Y ≤ G−Au−B f(u),
     A X−B Y ≤ G−Av−B f(v).

These are just the projections of disk inequalities onto the unit directions (±A/G,B/G), with a uniform lower bound on the ordinate-plus-abscissa term. The four lower triples are (8,15,17), (120,209,241), (28,45,53), and (60,91,109).

Let N=10⁷, so T N=15752000 is integral. The entire p-range is covered by 200 successive integer-endpoint intervals in units of 1/N. The first lower endpoint is floor(N(T−1/T)/2); the final upper endpoint is N minus this lower endpoint. Use the ceiling of the total interval width divided by 200 as the step and truncate at the upper endpoint. In each lower half-plane replace N f(u), N f(v) by their exact integer floors. This rounds boundaries outward. Every I site is now contained in one common bounded rational polygon for the actual fixed P,Q, defined by 12 integer half-planes.

The farthest pair of a compact polygon is attained at vertices, by convexity of distance in each point separately. The checker enumerates every intersection of two nonparallel boundary lines by Cramer's rule and retains precisely the feasible intersections. It checks squared distances of every retained pair, including repetitions if several inequalities meet. Across the 200 polygons it checks exactly 8100 such pairs. The greatest squared separation in units of d² is

    15170278967452656675883949521 / 45874443162240000000000000000
    < (719/1250)².

This audit uses exact rational comparisons, with an integer square-root routine checking its lower and upper enclosure at every invocation. The enclosing polygon is selected separately for the fixed four-site path; no single polygon needs to bound all possible paths simultaneously.

## The other groups

As in the 8/5 proof, U-only clones are on the P branch with .47<p<.53 and y>.86. Its derivative in horizontal coordinate has magnitude below (.53+φ/2)/.86<1.56. Thus the cluster diameter is at most .06 sqrt(1+1.56²)<.12. The Q branch enjoys the same bound. The two clusters have horizontal separation >.94; either cluster is at vertical distance >.86 from U,V.

The possible common U,V neighbor is the unique upper equilateral point. It is at distance greater than sqrt(.47²+(sqrt(3)T/2−1)²)>.59 from the two top clusters. Any remaining point with a diameter to P or Q lies in the two endpoint disks, hence |X|≤1−T/2<.213 and |Y|≤sqrt(1−T²/4)<.62. Its horizontal separation from an attached P or Q is <.743, so its vertical separation is greater than sqrt(T²−.743²)>1.38. Thus its ordinate is below −.38 and it has diameter distance to both P and Q; there is at most one. Its distance from U,V exceeds T−1 by the horizontal bound and negative ordinate. It lies more than 1.24 below the top clusters. Every non-I site has a path vertex as diameter mate, so its distance to every I site is ≥D−1≥T−1.

There are at most seven groups including I. All within-group diameters are strictly smaller than T−1; all cross-group distances are greater than or equal to T−1. At n≥8, the greatest positive within-group diameter is globally rare by summing the planar diameter theorem over groups. Together with the small-order results this proves the claimed two-distance conclusion for induced diameter paths in this ratio range. This argument and its finite exact arithmetic have been independently executed; a kernel-verified formalization of the full reduction is still pending.
