# Uniform rigidity for independent vacancies in small distance-two clusters

Written mathematics plus an exact finite rank certificate, 2026-12-12 UTC. Extends SEPARATED-VACANCY-STRESS.md. No Lean kernel acceptance is claimed.

Let Lambda be the unit triangular lattice in coordinates (i,j) with basis e1,e2 at 60 degrees. Let V be a finite independent vacancy set (no two vacant nearest neighbors). Connect vacancies at lattice graph distance 2. Suppose every connected component of this graph has at most four vacancies. Then there is an absolute M0>0 such that a finitely supported displacement u of occupied sites with sup |u|<M0 preserving one-separation is identically zero. The constant does not depend on the number of vacancies or support size.

## Finite reconstruction

For each distance-two component C, let H_C be the union of graph-radius-2 balls centered at its vacancies, minus C. Every H_C site is occupied: any other vacancy within distance 2 of C would be in C. A lattice ball of radius 2 has 19 sites, so H_C has at most 72 vertices. Include all nearest-neighbor edges with both endpoints in H_C. This framework is infinitesimally rigid for each of the possible C of sizes 1 through 4, as certified below.

Enumerate all translation classes of connected independent C: start from {0}; at each step adjoin a distance-two neighbor of a previous vacancy, rejecting any pair of graph distance less than 2; translate so the lexicographically first vacancy is 0 and sort. Connectivity ensures every class is obtained (take a rooted spanning tree and order vertices with parents first); no rotations or reflections are quotiented out. The counts by size are 1, 6, 46, 391. For each class the checker forms the integer matrix of doubled projections on occupied edges. If d=(a,b) is the edge direction, the two coefficient entries are (2a+b,a+2b) in the lattice basis, with opposite signs at the endpoints. Gaussian elimination modulo 1000003 produces rank 2|H_C|-3 in all 444 cases. This lower-bounds the real rank because a nonzero modular minor is a nonzero integer minor; the upper bound follows from the three independent planar infinitesimal rigid motions. Thus the real kernel consists exactly of translations and rotations. The companion checker is a finite reproducible certificate, not an assertion about arbitrary optimizer geometry.

Extend u to each vacancy h by averaging the six occupied neighbor velocities. For every missing edge incident to a vacancy in C, its extended projection vanishes on the kernel of the occupied patch projection matrix: on that kernel the average is the rigid-motion velocity at h, since the neighbors average to h. By finite-dimensional linear algebra the sum of squares of these missing projections is bounded by K_C times the squared occupied projection sum of H_C, for a finite constant K_C. Take K=max(1,max_C K_C) over the 444 verified classes. This is a single universal finite constant; no numerical estimate of K is needed for the qualitative theorem.

Each occupied edge is in at most 19 such patches, since its first endpoint must be within distance 2 of at least one vacancy in the component, and that endpoint has only 19 sites in its radius-2 ball. The extended field v has finite support. In the notation of SEPARATED-VACANCY-STRESS.md, its full projected energy S(v) satisfies
    S(v) <= (1+19K) S_occ
because each missing edge has exactly one vacant endpoint.

## Rigidity and a localization bound

For independent vacancies, the earlier exact positive equilibrium stress w(pq)=1+# vacant common nearest neighbors has 1<=w<=3. Finite support gives sum_occ w s=0, where s=d dot (u(q)-u(p)). One-separation implies 2s+|u(q)-u(p)|^2>=0. Consequently S_occ <=6M E(v), for M=sup|u| and E(v) the full lattice vector-difference energy. The full triangular lattice Fourier inequality E(v)<=24 S(v) is established in the preceding note. Hence
    E(v) <= 144 M (1+19K) E(v).
Take M0=1/[144(1+19K)]. For M<M0, E(v)=0, and connectedness of the full lattice plus finite support imply v=0.

A second conclusion permits arbitrary independent V. Let b be the number of vacancies in components of size at least five. For these vacancies use the trivial bound of 24M^2 on the sum of the six missing squared projections. Then
    S(v) <= (1+19K) S_occ + 24 b M^2.
For M<=M0/2 this yields E(v)<=1152 b M^2. The exact stress identity sum_occ w(|d+z|^2-1)=sum_occ w|z|^2 gives
    sum_occ (|d+z|^2-1) <= 3456 b M^2.
In particular the permitted strain is charged to vacancies in clusters of size at least five, not to all distance-two pairs as in the preceding theorem.

## Original-site consequence and limitations

Suppose finite original one-separated S has injective labels J in one triangular lattice at displacement <M0. Let N(S) be all lattice sites within strictly less than 1 of S. Replacing N(S) by S gives a one-separated finite perturbation of the full lattice, with vacancies V=N(S) minus J. If any displacement is nonzero, V must either contain adjacent vacancies or have a distance-two connected component of at least five vacancies. This is a stronger necessary spatial defect alternative than the preceding distance-three result. In the independent case with M<=M0/2 and 1.05+2M<sqrt(3), the strain bound applies to all original almost-unit edges since their labels must be nearest neighbors.

No implication from general global optimality to these label or vacancy hypotheses has been established. The known arithmetic nonunit matching has no positive uniform gap floor. The result does not rule out such a matching in an arbitrary optimizer, and is not the unrestricted root theorem. The finite framework ranks have exact arithmetic evidence but the stress/Fourier reasoning and its combination have no new Lean replay.
