# Largest Singer vertex subsets with cube-free or progression-free pair clouds

Let `A` be the q+1 projective Singer vertices in the cyclic group G of order (q+1)(q²+1). Put m=q+1, n=q²+1, H=nG, and write B⊂Z/m for the split part of the distinguished coset in A+A after translation and division by n. Let r≤2 be the number of fixed vertices of the matching involution. Then |B|=(m+r)/2. A cube here has all three directions nonzero, with repeated directions allowed. An AP of length four has a nonzero common difference. These conventions apply even when some cube vertices coincide.

For a configuration family P, let R_P(B) be the largest size of a subset of B avoiding P in Z/m. For P equal to either such cubes or such progressions, the maximum over subsets V of the original Singer vertices whose full pair cloud V+V avoids P in G is **exactly**

    (m−r)/2 + R_P(B).

Indeed the central involution has (m−r)/2 two-vertex orbits and r singleton orbits. Each orbit corresponds to exactly one distinct site of B. To prescribe D⊂B as the surviving sites, take both endpoints of the two-vertex orbits selected by D, take one arbitrary endpoint from every other two-vertex orbit, and retain a singleton precisely when its site belongs to D. This achieves (m−r)/2+|D| vertices, and every choice with central trace D satisfies that upper bound. By the shifted-plane classification in [ShiftFibersAndCubes.md](ShiftFibersAndCubes.md), every cube in the full Singer cloud lies in the distinguished coset. A progression of length four is the cube with all three directions equal. Hence either forbidden pattern can occur in V+V precisely when it occurs in D. This gives equality, including both parities and the double roots of the pencil.

## Quantitative finite-size bounds for cube avoidance

Write L(m)=floor((1+sqrt(4m−3))/2). Every cube-free D⊂Z/m satisfies

    |D|(|D|−1) ≤ (m−1)L(m).

For h≠0 let T_h={x:x,x+h∈D}. A nonzero ordered difference d cannot appear twice inside T_h. If x,x+d and y,y+d were two different representations, then x,y,x+d,y+d and their h-translates form a cube of nonzero directions h,d,y−x. This proof covers all possible coincidences between the eight displayed vertices. Thus |T_h|(|T_h|−1)≤m−1. Summation of |T_h| over h≠0 gives the inequality. In particular R_cube(B)≤m^(3/4)+O(m^(1/2)).

Conversely R_cube(B)≥c m^(2/3) for all large m with an absolute c>0. Here is a direct construction that works in every cyclic order, without a primality condition on m.

1. Take an odd prime p of size comparable to m^(1/3) such that 4(p−1)(1+L+L²)<m for L=2p+1. For large m this is possible by Bertrand's postulate, using a sufficiently small absolute constant for the upper endpoint of the prime interval. Choose a nonsquare ν in F_p.
2. In F_p³ use the graph of Q(x,y)=x²−νy². It contains no cube with all directions nonzero. In a cube on the graph, each nonzero direction has nonzero projection u_i to F_p². Every two-dimensional face gives u_(i,1)u_(j,1)−νu_(i,2)u_(j,2)=0. The form is nondegenerate and anisotropic. Two nonzero orthogonal vectors must be independent, since no nonzero vector is orthogonal to itself. A third vector orthogonal to both must vanish.
3. Write the coordinates x,y,z of graph sites in [0,p−1]. Encode them by x+Ly+L²z in Z/m to obtain P of size p². Its representatives lie in [0,m/4). Every modular face equation among four sites lifts to an integer face equation. Since 2(p−1)<L, the two-term digit sums have no carries and satisfy the face equation coordinatewise in F_p. The cube therefore lifts to a vector cube on the graph. Distinct adjacent coded sites give a nonzero vector direction. Hence P is cube-free.
4. Some translate of P meets B in at least |P||B|/m≥p²/2 sites by averaging. Its intersection is the required D.

It follows that the largest cube-free vertex selection has size between (m−r)/2+c m^(2/3) and (m−r)/2+m^(3/4)+O(m^(1/2)). This resolves the leading coefficient 1/2 and gives two different polynomial bounds on the correction. No equality of these exponents is claimed.

The same exponents bracket the largest selection admitting cube-free integer lifts of diameter ≤Cq³ whenever the diameter allowance includes ordinary cyclic representatives. For the upper bound, its surviving central pair sites are integers in one residue class modulo n spread over an interval of length ≤2Cq³. After division by n they occupy an integer interval of length N=O_C(m). For each positive integer shift h the lower endpoints T_h have distinct positive differences if the cloud is cube-free, hence |T_h| choose 2 ≤ N. Summing over h gives |D| choose 2 ≤ N(1+sqrt(2N)), which suffices. For the lower bound, the modularly cube-free selections above are cube-free in every integer lift. Each pair has a unique modular sum, so reduction is injective on the integer pair cloud and each nonzero edge remains nonzero. For example intervals of length (q+1)(q²+1) always suffice for ordinary representatives.

## Four-term progression avoidance

By the four-term case of Szemerédi's theorem, R_AP4(B)=o(m) as m grows. Conversely R_AP4(B)≥m exp(−C sqrt(log m)) for some absolute C. For completeness take d=floor(sqrt(log m)) and choose L with (2L)^d≤m/4 and L of order (m/4)^(1/d)/2. One common squared-length sphere among digit vectors in {0,…,L−1}^d has at least L^d/(1+d(L−1)^2) points. Their base-2L encodings in [0,m/4) form a 3AP-free subset of Z/m: the midpoint equation lifts without wraps or carries, and two different points on a Euclidean sphere cannot have their midpoint on that sphere. The displayed cardinality exceeds m exp(−C sqrt(log m)) after enlarging C. Translate and intersect B as above. Thus the finite-size correction for avoiding four-term progressions alone is at least m^(1−o(1)), whereas cube avoidance costs a polynomial factor in that correction.

The classical four-term density theorem is E. Szemerédi, *On sets of integers containing no four elements in arithmetic progression*, Acta Math. Acad. Sci. Hungar. 20 (1969), 89–104. [Paper](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/szdensity.pdf).

The accompanying standalone JavaScript validator exhausts all vertex subsets for 27 small Singer instances over nine field sizes through q=13, checks the exact maximum for both pattern families by independent enumeration in G and H, and checks the anisotropic integer construction for p=3,5,7,11,13,17. These are finite Singer-model results. The unrestricted infinite Erdős 41 conjecture is open.
