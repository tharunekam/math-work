# Ten circular sites in a regular host at order seventeen

Suppose a planar set of at least seventeen distinct points realizes at most eight positive distances. Suppose ten sites B lie on the unit circle at vertices of a regular N-gon for 10≤N≤17. Then the entire configuration lies on this circle and at its center. In particular such a set has two rare distances. The finite table and the exceptional dodecagon calculation below sharpen the eleven-site argument.

B contains more than half of the N host vertices. Hence every host chord occurs, giving q=floor(N/2) distinct positive lengths. Every off-circle, noncentral point X is on a host reflection axis: otherwise its distances to the ten members of B are all distinct. Write X=t ζ^j with ζ a primitive 2N-th root of unity, t real, j modulo N, and host vertices ζ^(2i). At most 8−q distance values can be fresh. Each occurs at most twice among the ten spokes, so at least 10−2(8−q)≥4 host pins have old spokes. These include two different old lengths. Subtracting squared-spoke formulas 1+t²−t Tr(ζ^(2i−j)) identifies t as a ratio of two cyclotomic integers. The denominator is a difference of distinct pin traces. At a split prime with a primitive 2N-th root g, unequal pin traces remain unequal: x+x⁻¹=y+y⁻¹ in a field forces x=y or x=y⁻¹. Thus t reduces at our chosen split prime. Old chord squares are also pairwise distinct modulo the prime. A noncentral X cannot reduce to t=0, since two distinct old spokes would then have equal residues. If X reduces to a host vertex, each of the at least four old spokes has the same squared length as from that host vertex to the same pin, because the old residues are distinct and nonzero. Three pins are noncollinear and force X equal to that host vertex.

For both axis parities, enumerate nonzero residues other than those of host vertices. Compute all N modular spoke squares. Sum the counts of old residues and the largest 8−q multiplicities among fresh residues. This is an upper bound on eligible pins of B. The following split primes, primitive roots and maxima are independently reproducible by verify_ten_regular.py.

| N | prime | root | maximum |
|---|---|---|---|
|10|61|8|9|
|11|331|38|8|
|12|73|7|10|
|13|53|4|9|
|14|113|2|7|
|15|31|3|8|
|16|97|19|5|
|17|103|3|4|

Only N=12 allows ten pins. The successful residues occur on an odd (edge) axis. For j=1, the six possible t values modulo 73 are 13,28,32,41,45,60. Rotation gives all other odd axes. For each successful t, exactly six of the twelve host pins have old spokes, in three paired fibers. The six remaining pins split into three fresh pairs. Since q=6, B must contain all six old pins and exactly two complete fresh pairs. Thus the two missing host vertices form a reflection pair for the axis. Their perpendicular bisector uniquely specifies the axis, independent of which off-host site was chosen. Nor can there be an eleventh actual host vertex while X belongs to the set, by the same capacity ten.

All off-circle noncentral sites therefore lie on one axis. If two such points have the same t residue, they have the same six old pins and each of those pin-lengths agrees over the reals because the old residues distinguish old lengths. Three of the pins determine the point uniquely. Thus there are at most six off-circle noncentral points. Every site on the original unit circle must also be considered: an extra circular site that is not a host vertex falls under the same calculation, since the reflection and field argument used only that X was not the center or a host vertex. It too is one of these six candidates. In fact such a site on the axis would have t=±1 and neither is a successful odd-axis residue.

If the configuration has ≥17 sites and there is a noncentral nonhost site, it must have exactly ten host vertices, the center, and all six nonhost points. The seven axial coordinates then reduce modulo 73 to 0,13,28,32,41,45,60. Their pairwise squared differences alone occupy the nine residues 2,6,8,16,19,23,54,69,70. This contradicts at most eight positive distances. This exhausts the regular-host case.

For ten arbitrary concyclic sites with at most eight distances, the Kneser reduction also permits a union of two distinct cosets of a regular pentagon that is not such a regular-host subset. This file does not exclude that case. The regular-host result and the remaining alternative can be used when a graph search forces a ten-site circle. The modular table is an exact computational claim; the proof of transfer is written here in ordinary mathematics.
