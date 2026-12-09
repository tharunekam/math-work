# Sharp short-boundary shielding and zero-surplus lattice rigidity

2026-12-09 UTC, w57 generation 2. Written mathematics, not Lean-verified or independently reviewed. Extends UNIT-CAGE-LATTICE-EXCHANGE.md. Every old site below is original, not a contact-minimal replacement.

## 1. Sharp sqrt(3) shielding

Suppose the segments ab and pq cross in both relative interiors, with distinct endpoints, and all four cross distances |pa|, |pb|, |qa|, |qb| at least one. If |pq|<1, then |ab|>sqrt(3).

In triangle apq the cosine of the angle at a is
  1 + ((|ap|-|aq|)^2 - |pq|^2)/(2|ap||aq|) > 1/2.
Thus this angle is strictly below pi/3; likewise at b. The convex quadrilateral with alternating vertices a,p,b,q has total angle 2pi, so at least one of its angles at p,q is strictly above 2pi/3. At that vertex its two incident sides are >=1. The cosine rule gives |ab|^2 > |pa|^2+|pb|^2+|pa||pb| >=3 (or the same at q).

Consequently any simple closed polygon P with edges of length <=sqrt(3) shields compatible interior and exterior sites p,q: if both are at least one from all boundary vertices then |pq|>=1. Indeed, if |pq|<1, the segment pq must cross the boundary. It cannot meet a boundary vertex (it would then have length >=2), and cannot meet a collinear boundary edge: neither endpoint can lie on that edge, whose length is <2 and hence every point of it lies <1 from at least one endpoint; crossing it collinearly without meeting a vertex is impossible. A transverse crossing in both relative interiors remains, contradicting the first paragraph. No requirement of exact unit edges remains.

The constant is sharp. For sqrt(3)<s<2, take a=(-s/2,0), b=(s/2,0), p=(0,sqrt(1-s^2/4)), q=(0,-sqrt(1-s^2/4)). The four cross distances are 1, the diagonals cross, and |pq|<1.

Equality version: if |pq|=1 and |ab|<=sqrt(3), with a proper crossing and the four cross distances >=1, all inequalities in the angle argument must be equalities. The angles at a,b are both pi/3, at p,q both 2pi/3, the four cross distances are all 1, and |ab|=sqrt(3). Thus a,p,b,q is the unit rhombus with short diagonal pq and long diagonal ab. For a fixed long diagonal there is only one unordered pair of short-diagonal endpoints.

## 2. Exact area and equality over the entire wider side range

For a triangle whose side lengths are all in [1,sqrt(3)], let x,y,z be their squares and f(x,y,z)=16 area^2=2xy+2yz+2zx-x^2-y^2-z^2. All such triples are nondegenerate, since sqrt(3)<2.

On [1,3]^3 let L be the trilinear interpolation of f at the eight corners. The mixed terms interpolate exactly, and the one-coordinate quadratic gives the exact identity
  f = L + (x-1)(3-x)+(y-1)(3-y)+(z-1)(3-z).
At a corner with zero, one, two or three coordinates equal to 3, f is respectively 3,3,11,27. Hence L>=3 and
  area >= a0 = sqrt(3)/4.
Equality holds precisely for squared side triples (1,1,1) and permutations of (1,1,3): an interior coordinate contributes a strictly positive summand, and the corners of larger f are excluded.

Since area <=3/2 and area+a0<2, division also yields
  area-a0 >= (1/32) sum_{r in {x,y,z}} (r-1)(3-r).
Unlike the old narrow-box bound, this permits the exact 120-degree rhombus half as a zero-excess face.

## 3. Generalized lattice cage and a zero-surplus rigidity theorem

Let P be a simple polygon with boundary vertices in a unit triangular lattice Lambda, each boundary edge of length <=sqrt(3). These edges are primitive: a third lattice site on a segment would split it into two segments each >=1, contradicting sqrt(3)<2. The only nonzero squared lengths <=3 in Lambda are 1,3, by the integer norm m^2+mn+n^2 (the value 2 is impossible modulo 3). Let b be the boundary vertex count and b3 the number of its length-sqrt(3) edges.

Suppose the original packing A intersects P in exactly the vertices of a straight-line triangulation of the disk P, with all its edges in [1,sqrt(3)]. There are no additional original boundary sites by separation. Write I for the old interior count and I_L for the number of lattice sites strictly inside P. Pick's theorem after a lattice-linear coordinate change gives
  area(P)=(sqrt(3)/4)(2 I_L+b-2).
Euler and incidence count the old triangular faces as 2I+b-2. Section 2 therefore gives
  S(P)=I_L-I=(2/sqrt(3)) sum_T (area(T)-a0) >=0,
an integer, and the quantitative estimate
  S(P)>=(1/(16 sqrt(3))) sum_T sum_{e in sides(T)}
             (|e|^2-1)(3-|e|^2).

If S(P)=0 then EVERY face is a unit triangle or a triangle with sides 1,1,sqrt(3). Moreover every original site in P lies in Lambda. Start with any boundary edge; its two endpoints are lattice sites. If the shared edge has length 1, put its endpoints at 0 and 1 in lattice coordinates. A possible third site has real part 1/2, -1/2 or 3/2 and imaginary part +/-sqrt(3)/2, by the cosine rule, hence belongs to Lambda. If the shared edge has length sqrt(3), lattice symmetry puts it at 0 and 1+omega, omega=exp(i*pi/3); the two possible third sites are 1 and omega. Propagate across adjacent triangles: the dual adjacency graph of a disk triangulation is connected (a generic path between interior face points avoids vertices and crosses edges transversely). Thus all old sites belong to Lambda. Because boundary and interior counts agree, A intersect P is exactly Lambda intersect P.

In particular, if A has no exact unit triangle and S(P)=0, then 3I<=b3. To prove this, at an interior lattice site x, at most three of its six unit lattice neighbors can be in P: any adjacent pair would give a unit triangle of old sites. Each of at least three neighbors y outside P is separated by a boundary edge crossed properly by xy. As both x,y are lattice points distinct from boundary vertices, the four cross distances are >=1. Section 1's equality version forces that edge to have length sqrt(3) and fixes the unordered pair {x,y} uniquely. Choosing a crossed edge for each such inside-outside unit pair gives an injection into the b3 long boundary edges, since one endpoint is interior and one exterior. Hence 3I<=b3.

Therefore for any triangle-free original A, a generalized cage with 3I>b3 has S>=1 even if long internal edges are allowed. A second sufficient condition is I>=2 and every nonboundary triangulation edge <sqrt(3): if S=0 and no unit face, every face needs a long boundary edge, but 2I+b-2>b>=b3, impossible. These conditions do not assume a uniform positive excess in the near edges.

## 4. Global optimality budget

For disjoint-interior generalized cages P_j in an original global minimizer of diameter D>1, simultaneously replace every interior by its entire corresponding lattice interior, retaining original boundaries. Section 1 supplies all inter-cage and exterior separations, exactly as in UNIT-CAGE-LATTICE-EXCHANGE.md, now without requiring unit boundary edges. Each inserted site is in int(conv(A)), so it cannot belong to a diameter pair. No original diameter endpoint was removed. If total surplus >=tau, the size of a minimum original diameter vertex cover, delete that cover and choose n remaining sites. The diameter is then strictly smaller, contradicting global optimality (rescale if the attained minimum distance is >1).

Thus sum S(P_j)<=tau-1. In particular there cannot be tau disjoint generalized cages satisfying 3I>b3 in a triangle-free optimizer; and the summed squared-side product bound from section 3 is at most 16 sqrt(3)(tau-1).

The added flexibility is exact lattice boundary edges of length sqrt(3), plus original triangulation edges all the way up to sqrt(3); the sharp shielding does not need any arithmetic hypothesis. The remaining gap is establishing enough exact lattice boundary certificates (or a robust variant) in an arbitrary original optimizer. A near-unit matching alone does not give them. No unrestricted triangle theorem, no verified Lean statement, and no submission claimed.
