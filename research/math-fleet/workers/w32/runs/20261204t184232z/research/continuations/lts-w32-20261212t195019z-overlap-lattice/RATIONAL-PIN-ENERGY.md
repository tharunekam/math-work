# Rational-pin primitive-direction energy and overlapping unit-translate classes

Research only. Exact root Erdos661.erdos_661 remains open. Generation 152 acquired the expired exact operations task at 7041cb32aab13651b8b2ba8b3d439489c4532b7e, renewed at f5825eeefec5df53a92d96cc837b40e4d3dad74c; starting worker head bbd073463fdd8e34411c6186f77e905d959afbb6. The older worker STATE and CLAIM were read at their actual worker-directory locations. The new experiment checkpoint is 630f5f8c122140254648ee5b51f53a6ce4fd990a.

## 1. Uniform reverse-pin energy with the reduced coordinate denominator

Let A be any finite subset of Z^2, n=|A|>=2, Euclidean diameter D, and b an arbitrary real pin (outside A if desired). Write K_b for the number of its actually attained squared distances to A, and E_b for the number of ordered pairs a,a' in A with equal such labels, including the n diagonal pairs. Cauchy--Schwarz gives n^2 <= K_b E_b.

For any nonzero ordered difference a'-a=k v, k>0 integral and v a signed primitive integer vector, equality of labels gives exactly

    2 b dot v = 2 a dot v + k N(v),     N(v)=v_x^2+v_y^2.

In particular 2 b dot v is an integer, independent of the step multiplier k. This is stronger than applying a denominator congruence merely to the nonprimitive full secant. If b does not have two rational coordinates, any two actual primitive directions must be parallel: otherwise Cramer's rule for the two integer right sides forces b rational. In one unoriented direction each a has at most one nonzero equal-distance partner (solve the displayed equation for the signed step). Hence E_b<=2n and K_b>=n/2.

For b=t/q with positive minimal common denominator q and gcd(t_x,t_y,q)=1, set q0=q/gcd(q,2). Every actual primitive v belongs to the rank-two sublattice

    L = { v in Z^2 : t dot v == 0 mod q0 }.

The linear residue map is surjective by Bezout, so its kernel has index q0. Alternatively, for any w,v in L, multiplying det(w,v) by each coordinate of t expresses a combination of the two dot products; Bezout gives q0 | det(w,v). No split-prime, squarefree, isotropy, primality or closeness assumption is required.

Choose a shortest nonzero vector w of L and write lambda=|w|. Count all v in L with |v|<=T not parallel to w. Their determinants with w are nonzero multiples of q0 of absolute value at most lambda T, so there are at most 2 lambda T/q0 determinant levels. On a fixed level all v lie on a line parallel to w, and distinct v have separation at least lambda, so at most 1+2T/lambda points. If T<lambda there are no nonzero vectors; otherwise the product bound is

    #{v in L: |v|<=T, det(w,v) !=0} <= 6 T^2/q0.

This elementary argument does not use a lattice basis reduction theorem or assume that w is primitive in Z^2. The parallel actual directions together contribute at most n ordered pairs by the unique-partner argument, whether or not w is ambient primitive.

For a fixed signed primitive direction v, each a has at most one partner a'=a+k v. Also there are at most D/|v| possible positive k. For each k, the equality confines a to a line with normal v. Because v is primitive, consecutive integer points on that line are spaced by |v|, so its A intersection has size at most 1+D/|v|. Thus its actual ordered contribution is at most

    min(n, 2 D^2/|v|^2).

Split at T0=D/sqrt(n). The nonparallel directions of length <=T0 contribute at most 6 T0^2 n/q0=6 D^2/q0. In each shell (2^j T0,2^(j+1) T0], the preceding count times the direction bound is at most 48 D^2/q0. There are J=ceil(log_2 sqrt(n)) such shells sufficient to cover (T0,D]. Adding the diagonal and parallel contributions proves

    E_b <= 2n + (6+48J) D^2/q0,
    K_b >= n^2 / (2n+(6+48J)D^2/q0).

This is a bound on actual ordered equal-label pairs and actual attained palettes, not a count of necessary congruences treated as attained distances. The cutoff T0 is essential for a log n rather than log D factor, even for sparse enormous-height masks.

For a hypothetical balanced root witness, suppose one color lies (after similarity) in Z^2 and D^2<=C n. Write K for the complete mixed palette. For large n, K<=n/4 and all opposite pins must be rational by the irrational case. Since K>=K_b, rearranging the inequality gives

    q0 (n^2/K-2n) <= (6+48J)D^2,
    q <= 4(6+48J)D^2 K/n^2.

Therefore K=o(n/sqrt(log n)) would force the *maximum* reduced common coordinate denominator over all opposite pins to be o(sqrt(log n)), uniformly. A single pin with q >= c sqrt(log n) already rules out the required little-o along such a subsequence of dense masks. This holds with unrestricted overlapping or repeated denominator classes, not just clean reciprocal forms. It does not exclude arbitrary sparse masks in a refined lattice, nor the small-denominator regime.

## 2. Isotropic sharpening and actual denominator-class sum

Suppose q odd, N(t) divisible by q, and gcd(t_x,t_y,q)=1. Then each t coordinate is a unit mod every prime of q (otherwise both vanish mod that prime). For v in L the identity

    t_x^2 N(v)=(t dot v)(t_x v_x-t_y v_y)+N(t) v_y^2

implies q | N(v). All distinct lattice vectors are thus separated by sqrt(q). Packing disjoint disks of radius sqrt(q)/2 proves # { v in L : 0<|v|<=T } <=9 T^2/q for T>=sqrt(q), with no such vectors below sqrt(q). Apply the same cutoff/shell argument to *all* primitive directions, without the exceptional parallel contribution. Hence

    E_b <= n + (9+72J) D^2/q.

If q>D^2, every pin label to A is distinct. Much more generally q/log(n) -> infinity with D^2=O(n) implies K_b >= (1-o(1))n. This excludes the moderate-height isotropic tile constructions even when q is far below D^2.

For full A={0,...,M-1}^2, n=M^2, take one target b=c+t/q of reduced odd denominator q from each of g distinct classes, c integral, N(t)=q^2. Its squared label at a is

    N(a-c)+1-2 t dot(a-c)/q,

whose exact reduced denominator is q/gcd(q,t dot(a-c)). If q<=M, each full q-by-q block contains q*phi(q) points where t dot(a-c) is a unit mod q. Thus at least floor(M/q)^2 q phi(q) >= (n/4) phi(q)/q of the actual pins attain labels of exact denominator q. Applying the energy estimate to this subset, with the full E_b as an upper bound on its restricted energy, yields disjoint actual subpalettes for distinct q. With D^2<=2n,

    K >= (n/16) sum_{q in selected classes, q<=M}
               (phi(q)/q)^2 / (1+2(9+72J)/q).

The actual full-denominator subset is necessary for this addition; using the entire individual palette sum would double-count shared labels. In particular if q_j=p0*p_j with fixed odd p0 and distinct odd primes p_j!=p0, the phi ratios are uniformly positive. A root witness using the full grid would first force all q_j=o(sqrt(log n)) by section 1; for large n these are <=M and <=J. The displayed sum then forces sum_j q_j=o(sqrt(log n)), an additional necessary class-budget condition. It is not sufficient for compression.

## 3. Genuine positive overlapping-denominator transport

Fix distinct odd split primes p0,p_1,...,p_g, Gaussian integers alpha_i of norms p_i with one orientation per prime. Set w0=alpha0/bar(alpha0), r_j=alpha_j/bar(alpha_j), w_j=r_j*w0, q_j=p0*p_j, t_j=(alpha0*alpha_j)^2, so w_j=t_j/q_j, N(w_j)=1. Let A be the M-by-M integer square grid. Partition its centers into nonempty classes C_j, and let B be union of C_j+w_j. Distinct reduced denominators ensure the classes and A are disjoint, and |A|=|B|=n. All center-matched labels equal 1.

For any pair of distinct classes i,j, let

    v=bar(alpha_i*alpha_j) h, h in Z[i],
    u_i=r_i v=alpha_i bar(alpha_j) h,
    u_j=r_j v=alpha_j bar(alpha_i) h.

If u_i in A-C_i and u_j in A-C_j, the exact attained labels agree:

    N(u_i-w_i) = N(v-w0) = N(u_j-w_j).

This is an actual rotation equality across different overlapping denominator classes. The two mixed edges need not use the same pin; the experiment below separately counts actual same-pin sharing. If dot(alpha0^2,v) is nonzero mod p0, their common label has exact denominator p0 rather than being the trivial integer label.

For interleaved classes g=k^2, k|M, each residue-pair class modulo k has a center within k-1 coordinate steps of the middle of the grid. Each A-C_j then contains the centered square of radius floor((M-1)/2)-(k-1) in each coordinate, when positive. In particular, once this radius is >=sqrt(p_i p_j), both h=1 and h=i give actual transport witnesses. Since multiplication by bar(alpha_i alpha_j) is invertible mod p0 and the dot form with alpha0^2 is nonzero there, at least one of these two choices gives a nonintegral common label at every pair of classes. This constructs actual pair-dependent overlaps and does not assert that all such pairs have different shared labels or any large simultaneous multiplicity.

Normalize by the Gaussian similarity bar(G) with G=product_{j=0}^g alpha_j and Q=N(G). The resulting coordinates are integral: A'=bar(G)A, B'_j=bar(G)C_j+(bar(G)/bar(alpha0 alpha_j))*(alpha0 alpha_j). Squared labels scale by Q. The center-matched label Q is attained; for each prime p|Q choose a class q_j divisible by p and an actual horizontal unit displacement from a center (M>=2). Its scaled squared label is not divisible by p, since the numerator modulo p is -2 t_jx and t_jx is a unit. Consequently the spectrum gcd is exactly one and every prime is genuinely active. The physical radius is at most sqrt(Q)*(sqrt(2)(M-1)+1), below Q if Q exceeds the square of that parenthesis. This is subperiod after common-factor removal, not an inflated inactive period.

There are growing examples with widely separated blocks and arbitrary total weighted split-prime mass: choose a finite block with desired mass using divergence of sum_{p=1 mod 4} log(p)/p, then choose a sufficiently distant dyadic block [Y,2Y] with at least three additional split primes and enough further primes to make g a square (the prime number theorem in arithmetic progressions suffices). Take M a multiple of k= sqrt(g) of size about 4 p_max. The transport radius requirement holds and Q/M^2 tends to infinity by at least three primes in the far block. Varying the initial block mass and the separation gives the desired growing family. The finite tests alone are not a proof of that mass assertion. This positive construction still has K >= (1-o(1))n in this parameter regime by section 2, since q_max is comparable to p_max and n is quadratic in p_max. Thus the new overlaps do not furnish the epsilon/H certificate or solve the root.

## 4. Exact experiment and review

The committed overlap-tiles.js enumerates every mixed edge in eight parameter choices and two center allocations, tiled and interleaved, with the same support classes, quotas and radius envelope. It checks each rational squared-label formula against the directly constructed integral Cartesian coordinates. Results: 4,932,096 complete mixed edges, 4,932,096 Cartesian norm checks, 388 actual transported h witnesses (not necessarily distinct labels), 60 primitive-direction certificates at representative targets. All sixteen complete spectra have gcd one and physical radius below Q. Tiles reduce the complete palette in all eight choices; no claim of individual-radius matching or improvement over the ordinary grid. Example M=32, n=1024, g=4: 8709 tile versus 14997 interleave; 34 shared actual labels across classes (29 of exact denominator p0), 562 pins have at least one actual cross-class collision, 861 (pin,label) cross-class incidences, of which 632 have exact denominator p0. The interleaved variant has 90 shared actual labels but a larger total K. This distinction between actual class overlap and complete palette is important.

Review of proof: signed primitive directions avoid double counting; collinear directions are treated together, so only n ordered off-diagonal pairs, not 2n, enter the exceptional contribution. Determinant counting uses the full congruence lattice and only actual primitive directions are charged. Even q is reduced to q0 before the determinant argument; isotropic improvement explicitly assumes odd q and reduced coordinates. Energy includes diagonals, uses an upper bound for actual equal-label pairs, and transfers to subsets via Cauchy--Schwarz. No implication from a congruence count to a realized distance equality is used. The unitary rotation transports actual displacements only after explicit membership checks. The control is center-allocation matched, not an optimal competitor. All parameter choices are discretionary. This review and the two arithmetic paths are same-worker, not a separate external reviewer.

No full exact root proof, official checker acceptance, signed receipt, or upstream PR. Prior 868-declaration candidate failed due to the reserved Lean token 'by' in two binders, then a corrected aggregate passed; exact log receipts are archived alongside this file. New elementary interfaces cover the direction algebra, determinant divisibility, isotropic divisibility, rational center equations and rotation identity. They are research-only until actual hosted checker readback. The full energy and construction proofs are ordinary mathematical arguments, not fully formalized.
