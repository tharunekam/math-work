# Label-sensitive ideal and triangle capacity for ternary singleton masks

Classification: RESEARCH_ONLY. This specializes the earlier rational-center and angular triangle budgets to affine ternary singleton strips, exploiting the exact nondividing conic residue. It strengthens the generation-180 overlap-weighted physical packing bound. No literature priority or root result is claimed.

## Hypotheses and exact local statement

Use Eisenstein coordinates z=(x,y), norm N(z)=x²−xy+y², in the plane with basis 1,ω, ω²+ω+1=0. Select distinct rational primes p≡1 mod 3 with roots r,s of X²+X+1 mod p. Let P be their product. For each p the actual point mask lies in the union of two affine singleton strips x+r y=u_p or x+s y=v_p. Both are allowed (core). The two disjoint finite colors A,B lie in a disk of radius R. Define C(a) as the set of selected primes at which a is a core.

Fix an actual pin a, positive attained label L=N(a−b), and one of the compatible binary signatures from the generation-180 proof. For each p not dividing L the pin cannot be a core and the target must lie on the strictly opposite arm. The nonzero product equation for the two residue-coordinate differences determines its entire residue pair uniquely. Thus any two targets in this signature agree modulo p in both original coordinates, since r≠s. For p|L, at least the chosen restricted projection is constant. Put Q=∏_{p selected,p∤L}p, J=P Q and T=P Q².

**Pair and triangle divisibility.** For any two different targets b,c in the same pinned label and compatible signature, J|N(b−c). For every three distinct targets b,c,d in that class, T|det(c−b,d−b).

Proof of the pair statement: at every p, one split projection of the difference is zero; at nondividing p both are zero, so its norm is divisible by p². For the triangle, at every p the two differences lie in the kernel of the chosen nonzero linear projection, so their determinant vanishes mod p. At p∤L, write c−b=p u, d−b=p v and z=b−a. The norm expansion is
N(z+p u)−N(z)=p[(2z_x−z_y)u_x+(2z_y−z_x)u_y+p N(u)].
Both equal-circle equations give the same homogeneous linear kernel for u,v mod p. The gradient is not zero there: its dot product with z is 2N(z)=2L, nonzero mod the odd p. Thus det(u,v)=0 mod p, giving p³|det(c−b,d−b). Distinct primes multiply. The determinant of any three different points on a positive circle is nonzero. This proof uses neither a UFD factorization of L nor independence of core memberships.

## Explicit exact capacity

Let M₀=floor((1+2R/√P)²), or its truncation to the opposite color size. Within each compatible signature on this actual circle, write k for the number of targets. For k≥2, cyclic gaps and the pair statement give k√J≤2π√L. If J>4L, k≤1. If J>3L, k≤2; if J>2L, k≤3; if J>L, k≤5. These follow by choosing a smallest angular gap ≤2π/k, whose chord length is ≤2√L sin(π/k); for k≥3,4,6 the sine is at most √3/2, √2/2, 1/2 respectively. The rational comparison 49 k² J≤1936 L for k≥2 is necessary (π<22/7).

For k≥3, every triple has |det|≤3L, since the area of a triangle inscribed in a circle of radius √L is at most 3√3 L/4 and the coordinate determinant is 4/√3 times area. Thus T>3L implies k≤2. The triple statement also yields a cubic capacity. Let α_i be the consecutive positive angular gaps, summing to 2π. For three consecutive cyclic points, the side lengths are bounded by √L α_i, √L α_{i+1}, √L(α_i+α_{i+1}), because chords are at most their arcs. The circumradius formula implies
|det|=abc/(√3√L)≤L(α_i+α_{i+1})³/(4√3).
Since |det|≥T, summing α_i+α_{i+1} over the k triples gives k³T≤16π³ L/√3<290 L. This also works for k=3, with cyclic triples repeated. The rational constant follows from π<22/7 and √3>12/7. All capacity tests used in the experiment are integer inequalities. Define M(L) by the minimum of M₀ and the above caps, allowing k=1,2 without a cubic test. No replacement of an attained label by an envelope is made.

## Weighted palette lower bound

Each b on the circle is counted in exactly 2^{|C(a)∩C(b)|} compatible signatures; their number is at most 2^{|C(a)|}. Hence
  Σ_{b:N(a−b)=L} 2^{−|C(a)\C(b)|} ≤ M(L).
Divide by M(L) and sum over actual pin labels:
  K ≥ Σ_{b∈B} 2^{−|C(a)\C(b)|}/M(N(a−b)).
This is uniform in the choice of pin, so may be averaged and maximized over either color. In particular let N=|B| be the larger size, and suppose a fraction δ of all ordered mixed edges (a from A) has P Q(L)²>3L and |C(a)\C(b)|≤t. Then K≥δ N/2^{t+1}. If δ has a fixed positive lower bound and t≤(log₂ log N)/2+O(1) with constants independent of H, this rules out the required ε/H construction at m=floor(N/H) within that regime, in fact with an N/√log N lower bound. Alternatively P Q(L)>4L yields cap one. These are conditional necessary obstructions only. Large core losses and labels with small Q remain outside them.

## Actual finite research

core-fiber-audit.js replays all 36 generation-180 final primitive matched configurations in both pin directions, computes rational sums exactly and checks all realized same-signature pairs/triples. 64,512 complete mixed edges, 124,552 attained fibers, 123,932 strict label caps over M₀, 10,875 strict triple caps over the pair/chord cap, 5,190 pair and 1,345 triple divisibility checks; all 36 integer palette lower bounds improved over the prior M₀-weighted bound, five improved over chord-only. For example 64+64 centered first-pool mask has actual K=506, certified 4→60→61. These comparisons are against the specified previous packing certificates, not every other arithmetic obstruction. A strict cap on a singleton actual fiber does not assert a realized large fiber.

separated-core-search.js enumerates exact affine ternary CRT disk universes with five, six and seven primes in separated blocks [7,13,19], [109,127], [1009,1033]. Exact BigInt CRT and Gauss-reduced integral lattice bases for all 3^k disjoint exact tag classes. For a class with core product D its lattice basis determinant is P D. The search coefficient bounds follow from |x|,|y|≤sqrt(4R²/3) and Cramer's rule, not an arbitrary coefficient truncation. The 12 scopes use R²=P or 3P, zero or reproducibly shifted offsets, with 16–128 points per color. Thus R/P is small compared with the full rational CRT period; the radii are not below the ideal period √P. Identical starting masks and seed and 3500 proposal budgets for exclusive, ternary-union and low-core-overlap objective searches, including two-point moves and color swaps. All proposals preserve selected-prime activity and nonuniversality. The complete mixed spectrum is recomputed, not estimated from support words. The worker chose the finite pools, radii, objectives and seed.

48 actual configurations including starts: 215,040 complete edges per exact replay; all primitive, all selected primes active with nondividing edges. Ten of twelve union controls strictly improve, two are worse. The best relative improvement is 180→151 at 16+16 in the shifted five-prime case; shifted six-prime 64+64 gives 3064→2690, and shifted seven-prime 128+128 gives 14218→13543. The full prime product can be large while weighted prime mass in these fixed finite pools remains bounded. No asymptotic saving, global optimum, or comparison superior to compact lattice controls is asserted.

separated-core-replay.js independently enumerates all 2^k binary ideal classes using products of norm-p Eisenstein generators and basis (α,ωα), with exact Cramer coefficient intervals. This avoids the search's 3^k tag-class basis reduction. It agrees with all 12 candidate universe counts (6851 union points across scopes, 6438 exclusive). Separately verifies all selected coordinates and 215,040 mixed edges, 1,443,840 selected-prime checks, 1089 realized same-signature pairs and 192 triples including exact circumradius determinant identities. The standalone Python witness additionally verifies a 16+16 five-prime case with K=79, both coprime labels 39567 and 384475, and 136/256 dividing edges at every prime. This is same-worker separate algorithm/language verification, not external review.

CoreFiber.lean supplies elementary norm-step, linear-kernel, nonzero conic uniqueness and determinant scaling interfaces plus the finite witness, not a complete formalization of the analytic circle theorem. Research checker only. The exact balanced root remains open. Preserve fixed-positive-proportion ε/H.
