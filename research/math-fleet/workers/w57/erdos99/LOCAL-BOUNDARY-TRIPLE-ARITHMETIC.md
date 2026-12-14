# Local original boundary triples force arithmetic complexity

w57 generation-5 supporting research, run w57-erdos99-20261205. Written mathematics, not independently reviewed or kernel-verified. Inputs: original diameter count (native 47478956837), paired diameter gaps, and Cauchy perimeter formula. This note concerns actual original site distances, not only differences between unit vectors.

## 1. Local triple matching without a unit-boundary assumption

Let A be an original triangle-free global one-separated planar diameter optimizer with D>=160. List every original boundary site of its convex hull K in cyclic order, including collinear subdivisions. The hull is nondegenerate: a collinear n-site packing has D>=n-1 and a sufficiently small bend of a unit chain has strictly smaller diameter for n>=3. Write P for the hull perimeter and h for the number of strict hull vertices (positive exterior turn).

The earlier verified chord-count theorem supplies k>=D original diameter chords with distinct unoriented directions. By the paired-gap theorem, each of the k disjoint projective angular gaps contains an original boundary edge normal. Thus the number of distinct full-circle edge normals, equal to h, is at least k>=D. Cauchy's perimeter formula gives P<=pi D. This counting uses global optimality only through the original chord theorem, not a contact-minimal substitute.

For each strict vertex p_i use its two *immediate original boundary site* neighbors p_- and p_+ (not necessarily strict vertices). Write a_i=|p_i-p_-|, b_i=|p_+-p_i|, theta_i in (0,pi) for the exterior turn, and T_i=|det(p_i-p_-,p_+-p_i)|>0, the doubled triangle area. Then

    sum a_i <= P, sum b_i <= P, sum theta_i = 2*pi,
    T_i = a_i*b_i*sin(theta_i) <= a_i*b_i*theta_i.

Holder's inequality implies

    sum T_i^(1/3) <= P^(2/3)*(2*pi)^(1/3)
                   <= 2^(1/3)*pi*D^(2/3).

Consequently fewer than D/2 centers have T_i>16*pi^3/D. Fewer than D/4 have a_i+b_i>8*pi, by summing their lengths and using sum(a_i+b_i)<=2*pi*D. (If a bad class is empty the same strict count holds since D>0.) Hence more than D/4 strict centers simultaneously satisfy

    0<T_i<=16*pi^3/D,       a_i+b_i<=8*pi.

Greedily retain one such center and discard all remaining centers within cyclic index distance two in the FULL original boundary list. Each selection discards at most five eligible centers, including itself. The resulting triples have disjoint ORIGINAL site sets. There are at least D/20 of them, and every one has all three site distances <=8*pi.

For a retained triple, let x,y,z be its three squared distances, with x,y incident to the center. If q is any positive integer clearing all three squared distances, the Gram identity gives

    4*q^2*T_i^2 = 4*(q*x)*(q*y) - (q*x+q*y-q*z)^2

as a strictly positive integer. Therefore 1<=4*q^2*T_i^2, and

    q >= 1/(2*T_i) >= D/(32*pi^3).

This is an actual local site-distance obstruction even in the nonunit-boundary branch: every one of at least D/20 disjoint triples excludes every COMMON clearing denominator q<D/(32*pi^3). If the three squared distances are rational with individual reduced denominators <=Q, their product clears all three; hence Q^3>=D/(32*pi^3). In particular at least one of the three squared distances of each triple is irrational or has reduced denominator >=(D/(32*pi^3))^(1/3). No global common denominator is needed for this weaker individual conclusion.

## 2. Quadratic-scale arithmetic on actual near-two site distances

Let m be the count of nonunit segments in the original subdivided convex boundary. If m>=D/4, the selected segments of a cycle contain a matching of size at least floor(m/2)>=m/2-1/2>=D/10 (D>=160). This is alternative A.

If m<D/4, at most 2*m<D/2 strict centers have a nonunit incident segment. The number of strict centers with exterior turn theta>8*pi/D is strictly less than D/4, because their turns sum to 2*pi. Thus more than D/4 strict centers have both incident edges exact unit AND 0<theta<=8*pi/D. The same cyclic greedy selection gives at least D/20 mutually site-disjoint consecutive original boundary triples, each with two exact unit sides. For their outer endpoints p_-,p_+ write z=|p_+-p_-|^2. The angle at the middle is pi-theta, so

    z=2+2*cos(theta),       0<4-z=2*(1-cos(theta))<=theta^2
                                      <=64*pi^2/D^2.

If q clears z, then q*(4-z) is a strictly positive integer. Hence q>=D^2/(64*pi^2). Irrational z also excludes every positive integer clearing denominator. The third side is near TWO, not near one, and the displayed triples are not the almost-unit triangles of the native n/19 or n/14 results. In particular D>=160 ensures theta<=pi/20, so z>1.

We have proved the following unconditional necessary dichotomy for hypothetical original triangle-free global optimizers:

(A) >=D/10 vertex-disjoint nonunit ORIGINAL boundary edges; or
(B) >=D/20 mutually site-disjoint original boundary triples with two exact unit sides and a near-two outer distance whose squared value excludes every rational denominator q<D^2/(64*pi^2).

Compared with PAIRED-GAP-BOUNDARY-ARITHMETIC.md, this is a different dichotomy: the arithmetic quantity is an actual site distance, the witnesses use three nearby consecutive boundary sites, and the quadratic constant is four times stronger. The nonunit matching bound is smaller.

## 3. Exact conditional consequence and remaining obstruction

Let there be fewer than D/20 exceptional original boundary sites. Suppose every triple of nonexceptional boundary sites with diameter <=8*pi admits a common clearing denominator q<D/(32*pi^3) for its three squared distances (q may vary with the triple). The triples of section 1 are disjoint, so at least one avoids the exceptional sites. This contradicts its local denominator obstruction. Thus, for D>=160, every original global optimizer satisfying this local arithmetic hypothesis contains an exact unit equilateral triangle.

For example the hypothesis holds when all nonexceptional original boundary squared distances at range <=8*pi are rational with individual reduced denominator <=Q and Q^3<D/(32*pi^3). This restriction concerns only short original boundary distances, not all site distances, lattice labels, or the interior. It is not derived from global optimality.

Neither the earlier n/19 bulk matching nor the exact local boundary constraints here establish that arithmetic restriction. A nonunit boundary matching can have arbitrarily small positive length excess, and near-two boundary distances can legitimately have large denominators. No unconditional exact triangle, new minimizer, or diameter-shortening deformation is claimed. Next: connect the local high-denominator boundary triples to original core-label obstructions or a coordinated fixed-cardinality boundary exchange.
