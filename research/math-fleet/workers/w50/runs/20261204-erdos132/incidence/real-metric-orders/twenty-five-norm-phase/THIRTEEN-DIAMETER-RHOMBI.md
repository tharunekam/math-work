# The short diagonals in the first full-support residual profile

The inner multiplicity argument (FULL-SUPPORT-THROUGH-SIXTY-THREE.md) first retains, at full F25 support and n=64, thirteen four-site digits and twelve singleton digits. Their 78 internal edges must supply 65 edges of an abundant shorter length. Since no four sites carry more than five copies of a distance, every four-site digit must attain five. Two triangles sharing the same edge are therefore equilateral and on opposite sides of that edge, so each digit is a Euclidean rhombus with perpendicular diagonals in ratio √3. Its long diagonal is the global diameter D. In particular no cross-digit edge is D, since D belongs to the internal valuation bank.

For any two such rhombi, every distance joining endpoints of their short diagonals is strictly smaller than some distance joining endpoints of their long diagonals. This applies to all multiplicities and all locations satisfying the same common-diameter and cross-digit hypotheses.

Scale to D=1. Write u,v for half the long diagonals, each of length 1/2, and c for the vector between rhombus centers. Reverse v if necessary so that a=|u+v|≥b=|u−v|. The two vectors u+v and u−v are perpendicular and a²+b²=1. If b=0, two of the long-endpoint cross vectors have forms c±(u+v). The fact that both lengths are at most one forces c=0 and gives a cross diameter, contrary to the hypotheses. We can use the axes of u+v and u−v, and write X,Y for the absolute values of the components of c in these axes.

The largest squared cross distance between endpoints of the long diagonals is
$
 L=|c|²+\max(a²+2aX,\;b²+2bY).
$
It is strictly less than 1. In particular |c|²<1−a²=b², so Y<b. The half-short-diagonal vectors are 90-degree rotations of u,v, scaled by 1/√3; changing their signs does not change the four endpoint distances. The largest of the short-to-short squared lengths is therefore
$
 H=|c|²+\max(a²/3+2aY/\sqrt3,\;b²/3+2bX/\sqrt3).
$
The second term inside this maximum is strictly below a²+2aX, since b/√3<a. If b≤a/√3, then Y<b≤a/√3 and the first term is strictly below a². If b>a/√3, then the first term is strictly below b²+2bY. Thus H<L.

With at least two such rhombi their largest long-endpoint cross distance is at least a≥1/√2, exceeding their short diagonal 1/√3. Hence the second-largest global distance is never an internal edge or an edge between short-diagonal endpoints of two different four-site digits. It may still join a long endpoint, or a singleton, to other sites. This geometric exclusion alone does not settle the n=64 profile.

## One inactive short tip per rhombus

For any collection of p≥5 such diameter rhombi, order the directions of the p unoriented long diagonals in the projective circle of circumference π. Some pair has angle at most π/p. With a,b as above, its long endpoint cross distances have maximum at least a=cos(angle/2)≥cos(π/(2p))≥cos(π/10). Every cross distance is less than D=1, so the second-largest distance is at least this large.

Use axes with the long endpoints of one rhombus at (±1/2,0). The tips are (0,±1/(2√3)). From the two unit disks about the long endpoints every site satisfies |x|≤1/2 and |y|≤√3/2. If y≥−1/2, its squared distance to the upper tip is bounded by 1/4+(1/2+1/(2√3))², since the greatest vertical separation in this range is 1/2+1/(2√3). This is below 7/8: it equals 7/12+1/(2√3), and 1/(2√3)<7/24 after squaring. Meanwhile cos²(π/10)=(5+√5)/8>7/8. Thus every second-distance neighbor of the upper tip has y<−1/2. By reflection every second-distance neighbor of the lower tip has y>1/2. Two such neighbors cannot both exist because their distance would exceed 1.

At n=64 at least thirteen sites are consequently isolated in the graph of the second-largest distance. After removing one inactive tip per rhombus, the other 51 sites retain all its edges and all thirteen diameter pairs.
