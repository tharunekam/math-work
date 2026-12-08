# The two largest distances separated by a factor of at least √3

Let n≥5 finite planar sites have diameter D and second-largest distance d. If D≥√3 d, then at least two positive distances have unordered multiplicity at most n. The proof actually finds both within the three largest lengths. It requires no arithmetic, classification, limiting, or convex-position assumption. Scale d to one below.

## The diameter graph

Two different sites cannot have two common diameter neighbors: the two intersections of their radius-D circles, if both present, are at least √3 D apart since the centers are at distance at most D. For disjoint diameter edges their four cross-pair squared lengths sum to 2D² plus four times the squared distance between the midpoints. If at most one cross length is D, the sum is at most D²+3≤2D². Equality would require coincident midpoints and exactly one cross length D, whereas coincident midpoints put the four cross lengths in two equal pairs. Therefore there are at least two cross diameter edges.

In the absence of triangles the diameter graph is a star on its nonisolated vertices: disjoint edges would have either two adjacent cross edges making a triangle, or two disjoint cross edges making a four-cycle, already excluded. A triangle-free family of pairwise intersecting edges has a common vertex.

If there is a triangle, no outside vertex is adjacent to two triangle vertices by the four-cycle exclusion. An edge xy between two outside vertices would have at least two cross connections to each of the three triangle edges. Summing these requirements demands at least three connections from x,y into the triangle, yet there are at most two. Hence every nonisolated outside site is a leaf at a triangle vertex. Leaves at two different triangle vertices yield disjoint leaf edges with only one cross diameter edge, impossible. All leaves therefore have a common hub C.

## Triangle case

The equilateral diameter triangle has circumradius D/√3. Any site within distance 1 of its three vertices must be its circumcenter and requires D=√3: sum its three squared vertex distances to obtain D² plus three times its squared distance from the center. Thus at most one diameter-isolated site occurs.

The two other triangle vertices are the ends of a 60° arc on the circle of radius D about C. All leaves are in the open arc since all pairwise chords are at most D. Set φ=2 arcsin(1/(2D))<60°. A leaf must be within angular distance φ of both ends and so belongs to the middle interval of width 2φ−60°<φ (the interval may be empty). Two such leaves cannot be at distance 1. Each arc end has at most one leaf at distance 1. A circumcenter, when present, has distance 1 to all three triangle vertices and strictly smaller distance to any open-arc leaf: its direction from C bisects the arc and squared distance increases strictly with absolute angle up to 30°. Thus the second length has at most five occurrences, as required.

## A star with at least two leaves

The unique-diameter case, including D=√3 and its equilateral rhombus, is proved separately in [the midpoint-disk theorem](https://github.com/tharunekam/math-work/commit/9739eca057155c34766fcef1c21b86e073f1104b). Now let b≥2 be the number of leaves, i the number of isolated sites and n=1+b+i. The leaves lie on the circle of radius D about the hub C. Their chords are at most 1, so they lie on an arc of width at most φ. Indeed, measured about any one leaf their phases lie in [−φ,φ], with 2φ<180°, and the two extreme phases must differ by at most φ. Denote the extreme leaves by U,V. At most one pair of leaves, namely U,V, has length 1.

Each isolate belongs to all the unit disks centered at the hub and the leaves. Its distance to a leaf maximizes at one of U,V and is strictly smaller at interior leaves. To see this, its vector from C makes acute angles with all the leaf directions, by expanding its squared distance to a leaf and using D>1. The largest angular difference on the short leaf arc is at an end.

No two isolates are at distance 1. For each leaf L the intersection of the unit disks around C,L lies in the disk centered at their midpoint of radius √(1−D²/4)≤1/2, by adding the two squared inequalities. A unit pair in it would be antipodal about that midpoint. Two different leaves give different midpoints, ruling this out.

All remaining unit edges go from isolates to one of C,U,V. There is at most one isolate at unit distance from each specified pair of these three hubs. For U,V this follows since their circle intersections are symmetric across UV, with at most one on the C side. All isolates lie strictly on that side: their distance to C is ≤1 and the altitude from C to UV is √(D²−|UV|²/4)>1. For C,U, take U as angular direction zero about C, and V to its positive side. The potential unit intersections are at phases ±arccos(D/2) on the unit circle about C (if D≤2). The negative-phase intersection is strictly farther from V than from U and hence outside V’s unit disk; at tangency there is only one. Interchanging U,V gives the third pair.

If q sees k of these hubs at unit distance, its excess over one initial allowance is at most binom(k,2). The sum of those pair counts is at most three. With any uncovered isolates subtract one further allowance each. Hence the unit multiplicity is at most i+3 plus the possible unit edge UV. This is at most n when b≥3, or when b=2 and |UV|<1. For b=2, |UV|=1, exceeding n additionally requires *every* isolate to meet at least one hub circle.

## The last isosceles triangle

Put U=(0,1/2), V=(0,−1/2), C=(L,0) with L=√(D²−1/4)≥√11/2. There are i=n−3≥2 isolates in the intersection of the three unit disks, and all have a unit contact. They lie strictly inside triangle CUV. The half-plane UV was treated above. For side UC take coordinates with U at the origin, C=(D,0), and V=(1/(2D),v) with v>0. For a candidate (t,w) on the opposite side w≤0, the C disk forces t≥D−1>1/D. Then its squared V distance is at least 1+t²−t/D>1. Interchange U,V for the last side.

In the original (x,y) coordinates, all isolates satisfy 0.65<x<0.87 and |y|<0.26. The lower x bound comes from x≥L−1, and the other bounds follow from x²+(|y|+1/2)²≤1. The mutual isolate distances are therefore less than 0.57. Every hub-isolate distance is at least D−1>0.7, by choosing another hub at distance D. Some hub-isolate distance is less than 1, since three noncollinear hubs have at most one common unit neighbor and i≥2. The third-largest length e is therefore realized only by hub-isolate pairs.

Each isolate meets at most two hubs at e since it has a unit contact. For each of the three unordered pairs of hubs, at most one isolate meets both at e: the intersections of their e-circles are symmetric across their line, and the isolates all lie strictly inside the triangle. Thus there are at most three double incidences, and m(e)≤i+3=n. This completes the proof. The diameter itself is rare directly from the classified graph: it has at most n edges.

The geometric conclusions here are ordinary mathematical proofs. The separate stock Lean checks for other Erdős 132 components do not certify this combined theorem.
