# Joint obstruction to local stress pruning and local refill

2026-12-13 UTC. Supporting research, w57 run w57-erdos99-20261205, generation 5. Written mathematics, not a Lean acceptance or independent review. Foreground ownership unchanged. Inputs: LOCAL-MINIMA.md, PERIODIC-REFILL-BARRIER.md and STRESS-PROJECTED-CYCLE-PRUNING.md. This combines the formerly separate local-minimum and arbitrary-refill countermodels in a single connected packing with a stronger disjoint-triangle count. It is NOT a counterexample to Erdos 99: the packing has an explicit strictly better global competitor.

## Statement

For every odd integer K>=1001 there is a finite connected one-separated packing A of n>=23801 sites, attained separation 1 and diameter D>=160, with:
* no exact unit triangle and exactly K diameter chords;
* t>n/8 vertex-disjoint triangles of side lengths 1,1,sqrt(1+2/K^2), hence in [1,1+8/D]; the long edges form a matching and their reduced squared-distance denominators exceed D^2/(16D+64);
* no positive cardinality gain by ANY one-separated local replacement within a disk of radius D/10 about ANY of the 3t displayed vertices (arbitrary insertion coordinates and deletion choices);
* a normalized positive-on-the-ring equilibrium stress, with all K ring contacts and all K diameter chords surviving every iteration of directional SCC pruning of the full active graph;
* genuine labeled local diameter minimality, even if the core labels may move arbitrarily provided all ring labels remain within the stated small neighborhood;
* a same-cardinality one-separated competitor of diameter strictly less than D-1 (normalization to attained separation 1 can only improve it).

Thus even the joint assumptions of connectedness, near-triangle/denominator matching, macroscopic refill saturation at all those endpoints, local diameter minimality, and surviving vector equilibrium do not force an exact triangle. True global comparison is indispensable for such a route. This theorem does not assert that any of these packings are global optimizers.

## 1. Ring and connected rhombic core

Use the construction and connectivity proof of LOCAL-MINIMA.md with the explicit parameter eta=1/K^2. Let
    R=1/(2 sin(pi/K)), D=1/(2 sin(pi/(2K))),
    c=1/2-eta, h=sqrt(1-c^2),
    u=(1,0), v=(c,h), Lambda=Zu+Zv, q=(R-3)u.
Take the K vertices of a regular K-gon of side 1, with a vertex z=Ru; take all of q+Lambda strictly inside the radius-(R-3) disk, together with q itself; and add q+u,q+2u. Here R>150 (sin x<=x and pi<10/3), R<=K/4 (sin x>=2x/pi on [0,pi/2]), D<2R and D>R. The ring is the unique source of diameter pairs; all other sites have norm <=R-1 and 2R-D<1. Separation and connectedness are as proved in LOCAL-MINIMA.md: squared lattice lengths are i^2+j^2+2cij, equal to 1 only for the four signed basis steps. Every nonzero core site of radius >=1 has an inward unit step making angle <pi/3 with its inward radius, and repeated steps reach radius <1; the small central cluster connects by at most two basis steps to the lattice point on the horizontal axis closest to zero. The radial chain joins q to z. Neither the core nor ring nor chain creates an exact unit triangle.

For completeness the centered fundamental cell of Lambda has area h and is contained in the unit disk. If M counts core lattice sites, the cell tiling gives
    pi(R-4)^2/h <= M <= pi(R-2)^2/h.
There are n=M+K+2 sites, K<=2pi R, and h<=1, so
    n<=pi R^2/h
because 4pi(R-1)/h >= 2pi R+2 for R>150. Also n>=M>3*146^2>23801.

## 2. Explicit disjoint triangles

Take anchors p in q+2Lambda strictly within radius 3R/4-2. Use the triangle p,p+u,p+v at each anchor. These sites lie strictly within radius 3R/4-1<R-3, hence are retained. Distinct anchors give disjoint triangles because offsets 0,u,v are distinct modulo 2Lambda. A centered 2Lambda cell has area 4h and lies in a disk of radius 2 about its anchor. Covering the disk of radius 3R/4-4 by these cells, ignoring null boundaries, gives
    t >= pi(3R/4-4)^2/(4h).
Since R>150, 3/4-4/R>18/25 and (18/25)^2>1/2. Thus t>pi R^2/(8h)>=n/8.

The long edge length is sqrt(2-2c)=sqrt(1+2/K^2)>1 and its excess over 1 is <=1/K^2<8/D (D<2R<=K/2). Its squared distance has reduced denominator K^2, since K is odd. This is larger than D^2/(16D+64)<D/16<=K/32. All t selected long edges are disjoint. Both existing n/14 and n/19 near-triangle thresholds hold, with two exact sides on each triangle.

## 3. Arbitrary local refill obstruction on the same configuration

Put rho=R/4-5; since R>150, rho>R/5>D/10. For every displayed vertex p, the packing coincides with q+Lambda throughout B(p,rho+1): the whole ball lies strictly inside the radius-(R-3) disk, and all other sites lie outside. This is stronger than saying the displayed triangle alone is nearly equilateral.

The periodic argument of PERIODIC-REFILL-BARRIER.md applies to any one-separated lattice of covolume h: if a finite replacement supported in B(p,rho) gains g sites, repeat it at every translate by mLambda for an integer m>2rho+1. The replacement supports have pairwise distance >1, so the repeated packing is one-separated and has m^2+g sites per cell of area m^2 h. Thue's density bound gives
    g <= m^2(h/c0-1), c0=sqrt(3)/2.
This uses compatibility with all original sites within distance <1 of each support; those are unchanged lattice sites, except for the deletions. Any putative exchange of the finite A extends to this infinite exchange by the radius-(rho+1) agreement.

Choose m=floor(2rho+1)+1, so m<=2rho+2=R/2-8<K. Since h^2=3/4+eta-eta^2,
    h/c0-1 = (eta-eta^2)/(c0(h+c0)) <= 2eta/3 = 2/(3K^2).
Therefore g<1, and integer g is <=0. This excludes arbitrary positive-cardinality local exchanges at every displayed triangle vertex, on a scale exceeding D/10. It does not exclude nonlocal replacement or moving ring labels.

## 4. Equilibrium and local diameter obstruction

Let z_j be the ring vertices modulo K, and l=(K-1)/2. For any velocities w_j define
    E_a=sum_j (z_j-z_(j+a)) dot (w_j-w_(j+a)).
The polygon identity E_a=2(1-cos(2pi a/K)) sum_j z_j dot w_j follows by regrouping, since z_(j+a)+z_(j-a)=2cos(2pi a/K)z_j. Thus E_l=D^2 E_1. Assign alpha=1/K on ring unit edges and beta=1/K on ring diameter edges, zero elsewhere. Each is a probability distribution and satisfies the exact vertexwise equilibrium identity for every velocity of the whole packing, since core/chain velocities have zero coefficients. The positive flows induced by this stress in any projection are circulations, so every nonperpendicular positive edge is in a directed cycle. Inductively none of the K ring unit edges or K diameter chords can be removed by the SCC pruning theorem; perpendicular edges are never removed in that projection. This conclusion holds for the FULL active graph including the connected core.

The regular ring gives stronger local minimality than the stress alone. If every ring label moves by less than sin(pi/K)/2, each still uniquely exposes itself in its original radial direction among ring labels, because the original support gap is at least sin(pi/K). They therefore still form a convex K-gon. Unit separation forces its perimeter >=K. Any convex K-gon of diameter d has perimeter <=2Kd sin(pi/(2K)), by applying the cyclic chord perimeter bound to its difference body (at most 2K vertices, circumradius <=d, perimeter twice the original). Consequently d>=D. This is true even for arbitrary changes in the other labels and includes all higher-order local motions.

## 5. Explicit global shortening

The above cell upper bound with h>=c0 and K<=2pi R gives
    n <= pi(R-2)^2/c0+2pi R+2 < pi(R-1)^2/c0.
For the strict inequality subtract the left from the right: pi(2R-3)/c0-2pi R-2>0 at R>150, using 1/2<c0<7/8. Translation averaging of the unit triangular lattice in the disk of radius R-1 therefore supplies at least n sites. Select exactly n and if necessary rescale to attained minimum separation 1. Their diameter is at most 2R-2<D-1. This is a strict global shortening of the constructed packing. The lattice packing density theorem used in Section 3 is the same classical external input as in PERIODIC-REFILL-BARRIER.md; the rest uses elementary geometry.

## Scope

No inference is made from the triangle in a replacement configuration to the original. This result demonstrates a limitation of combining the latest SCC/stress tests with the earlier local-exchange and arithmetic matching results: a single explicit family satisfies all the relevant local and counting conditions, yet is triangle-free. Future arguments need genuinely global optimality, not just its first/second-order consequences or macroscopic local no-gain. The unrestricted root stays open.
