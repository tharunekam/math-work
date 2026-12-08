# Squarefree orientation cancellation covers and comparable-block coset bound (research only)

The prime-square repair can be weakened back to a squarefree full CRT period without assuming a false valuation identity. In addition to an averaging theorem, comparable primes in each of arbitrarily many separated blocks give a uniform actual palette obstruction.

## 1. Exact exponent-one setup

Let P_j be disjoint finite sets of primes p=1 mod 4, with m_j elements. Let q=product p. In each block omit exactly one prime p and replace its rational full factor p by a Gaussian prime gamma over p, chosen with either conjugate orientation (positive odd real part and signed even imaginary part). Each word is

    a = product_{not omitted} p * product_{omitted} gamma
      = q / product_{omitted} conjugate(gamma).
    N(a) = q^2 / product_{omitted} p.

A is any mask of these words, B any mask of their i-multiples. Word injectivity follows from Gaussian unique factorization and distinctness of the chosen representatives. For odd positive integer scale u the sets uA and B are disjoint by coordinate parity. Assume u is coprime to the allocated primes when we discuss primitive-spectrum coverage. All pins are nonzero.

Fix pin a. If p is fully included in a and b, p^2 divides N(ua-b). If p is fully included in a and omitted in b with orientation pi, then the conjugate prime of pi does not divide ua-b. Both ua and b are divisible by pi, and

    p^2 | N(ua-b) iff pi^2 | (ua-b)
                       iff u*(a/pi) = b/pi mod pi.           (1)

The last condition is equality in the field Z[i]/(pi), isomorphic to F_p; a/pi and b/pi are units there. We call (1) an erasure at an omitted slot of b outside the omitted support of the pin. There is no assumption that erasures do not occur. These exact Gaussian congruences show precisely why the exponent-one version of the earlier local assertion fails.

If b has no erasures at a, its complete omitted support is recovered from the squared-distance label: outside the omitted prime of a in each block, p^2 fails to divide the label precisely at the omitted prime of b, if that prime differs from a's. If no such prime occurs, b omitted the same prime as a. Two unerased opposite points with equal squared-distance label have the same support and hence equal origin norm. A circle centered at nonzero ua intersects a fixed origin circle in at most two points. Thus if G_u(a) opposite points are unerased, the actual global cross-distance palette satisfies

    2 K(u) >= G_u(a).

This is about realized labels, not an upper-envelope count; labels shared with erased points do not invalidate the bound on the unerased subset.

## 2. Scale averaging and necessary collision cover

Let U be any L distinct positive odd integers whose residues are distinct modulo every allocated prime. For each pin a and opposite word b, at most k of the scales can be bad, where k is the number of blocks. Indeed (1) determines at most one scale modulo p for each of the at most k outside omissions. Hence

    sum_{u in U} max(0, n_B-2 K(u)) <= k n_B.

In particular some scale gives K(u) >= (1-k/L)n_B/2. For 0<=eta<1/2, at most k/(1-2eta) scales have K(u)<=eta n_B. These statements allow arbitrary support masks A and B; they do not rule out all individual exceptional scales.

There is also a fixed-scale obstruction in terms of actual row occupancies. For each p and orientation pi define A_{p,pi}(r) as the number of a in A that fully include p with residue (a/pi) mod pi equal to r. Define B_{p,pi}(r) as the number of b in B omitting p with orientation pi and residue (b/pi) mod pi equal to r. Put

    C_u = sum_{p,pi,r} A_{p,pi}(r) B_{p,pi}(u*r).

This counts erasures with multiplicity, exactly by (1). Let E_u be the number of mixed pairs with at least one erasure, so E_u<=C_u. For m=|A|>0,n=|B|, the pinned bound gives E_u>=m max(0,n-2K(u)). Therefore

    K(u) >= (n-C_u/m)/2.

In particular a small palette requires a near-complete erasure cover of actual mixed pairs, not simply high prime-divisibility coverage. If all the A residue histograms have maximum at most C m/p, then C_u <= C m n sum_j 1/min P_j, using one B omission per block. A separated growing-block family with this sum bounded by a sufficiently small constant has a uniform linear palette lower bound. Equidistribution is not assumed in the theorem itself.

## 3. Comparable-block bound without an equidistribution hypothesis

Suppose each P_j lies in [X_j,2X_j]. Let W=product_j (2m_j), the size of the full A word set. Suppose A is any subset of that set of density delta=|A|/W>0. B remains arbitrary. We prove the uniform bound

    K(u) >= n/2 * max(0, 1 - (9/(2 delta)) sum_j 1/m_j).       (2)

This holds for every positive odd integer u, not merely most scales. The erasure equation (1) does not need u invertible modulo p; u=0 mod p cannot solve it, so that case only helps.

Fix b, block j, and the orientation pi over b's omitted p. Hold all A word choices outside j fixed. Write D_A for the product of conjugated omitted Gaussian factors of those outside choices; define D_B similarly for b. For a to be eligible for erasure at p, a omits a different p' in this block, with Gaussian factor gamma. All denominators D_A,D_B,conjugate(gamma) are units modulo pi. Since

    a/pi = conjugate(pi)*(q/p)/(conjugate(gamma)*D_A),
    b/pi = i*(q/p)/D_B,

and q/p is a unit modulo pi, (1) is equivalent to

    u*conjugate(pi)*D_B = i*conjugate(gamma)*D_A mod pi.        (3)

The Gaussian divisions displayed are exact before reduction; the denominators in (3) are invertible. Thus at most one residue class of conjugate(gamma) modulo pi can cause erasure.

Every candidate conjugate(gamma) has modulus <=sqrt(2X_j)<=sqrt(2p). A single coset of pi Z[i] in that disk has at most 9 elements: divide by pi and rotate, obtaining a translate of the integer square lattice in a disk of radius sqrt(2). Each coordinate ranges over an interval of length 2sqrt(2)<3, so there are at most three integers in each coordinate. The candidate map from (p',orientation) to conjugate(gamma) is injective, and at most nine choices in the block cause an erasure, independently of the number or magnitudes of the other blocks.

There are W/(2m_j) possible outside choices. Even with a sparse subset A the number of erasing pins for fixed b and block j is <=9W/(2m_j). Summing over b and blocks, C_u <= n W sum_j 9/(2m_j). Inserting m=delta W in the cover bound proves (2). For a general comparability ratio Lambda_j=max P_j/min P_j, replace 9 by (1+floor(2 sqrt(Lambda_j)))^2. For very sparse masks (delta tending to zero) the theorem may be trivial; this is an actual bound conditional on template occupancy, not a general obstruction to all sparse physical masks.

A finer version uses the actual number of occupied outside fibers in A instead of W/(2m_j), with each fiber capped at 9. This can be meaningful even at small global density when occupancy along each block is high.

### Multiple omissions per block

If words omit exactly t_j>=1 primes in each block with either orientation, the same local erasure equation and count extend. For a uniformly chosen full A word, sample the t_j omitted primes in ordered fashion without replacement, including independent orientations. Fix all choices except the last in block j. If any previously omitted prime equals p, there is no eligible erasure. Otherwise, cancellation determines one coset for the last conjugated factor, with <=9 candidates among 2(m_j-t_j+1) choices. This gives an unconditional erasure probability <=9/[2(m_j-t_j+1)] per omitted B prime p. Summing over the t_j B omissions bounds the probability of at least one erasure by beta=sum_j 9 t_j/[2(m_j-t_j+1)].

For multiple omissions, erasure-free distance labels determine only the outside projection of the support, not generally the whole support. To apply the circle-fiber bound, restrict to opposite points whose support is disjoint from the pin's support in every block. For uniform full A support the probability of this for each b is rho=product_j binom(m_j-t_j,t_j)/binom(m_j,t_j). Therefore some pin has at least max(0,rho-beta)n opposite points satisfying both conditions, yielding K>=max(0,rho-beta)n/2. This is uniform in u; no claim that dense omission supports satisfy rho>beta. The t=1 bound (2) does not need the disjoint-support restriction.

## 4. A genuine squarefree-period family with growing weighted mass

For each k choose k widely separated intervals [X_j,2X_j] containing all primes 1 mod 4 in those intervals. The classical prime number theorem for a fixed arithmetic progression gives theta(x;4,1)~x/2 (e.g. Ze'ev Rudnick, Primes in Arithmetic Progressions: Fixed Modulus, section 2, https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf ). Hence for arbitrarily large X, the block has arbitrarily many primes and sum log(p)/p >= (theta(2X;4,1)-theta(X;4,1))/(2X) >= 1/5. Increase X_j sufficiently so that log(p)/p<=1/10 and sum_j 9/(2m_j)<=1/k, and choose arbitrarily large separations between the intervals. Such choices can be made for every k; no uniform PNT onset is asserted.

Use all words in both colors, n=product_j 2m_j. For every mixed pair, all allocated primes except possibly those omitted by both words divide the norm: if at least one includes rational p and the other omits p with one orientation, their difference is divisible by that Gaussian prime. Thus each block contributes covered weighted mass at least 1/10, giving total >=k/10. Each p is omitted by both words with opposite orientations in some mixed pair; with u coprime to q, neither Gaussian prime divides the difference, so p does not divide the common gcd of the integer palette. Scaling all coordinates by the reciprocal square root of that gcd makes the squared spectrum primitive without losing any allocated p divisibility.

Raw physical radius for u=1 is <=q/(product_j min P_j)^{1/2}, so its ratio to the full squarefree CRT period q tends to zero. For u in the averaging range up to 4k, choose min P_1>4k to preserve coprimality; the ratio still tends to zero. By (2) the actual palette for all such scales, including u=1, is >=(1-1/k)n/2. This combines genuine squarefree sparsity, arbitrarily separated comparable-prime blocks, growing covered weighted mass, arbitrary point-dependent orientations and primitive spectra, but cannot yield the root's little-o improvement. It rules out full/positive-density word masks with the stated occupancy, not all multiblock masks or all planar configurations.

## 5. Exact review and evidence

The independent squarefree replay generated coordinates using q divided by the omitted rational product, then dot-product distances using the prescribed exact norm. It reproduced all 28 scale configurations (509,768 mixed pairs), all palette cardinalities, raw gcds, minima/maxima of unerased points and total erasures. The original run additionally checked 996,144 actual local cancellation equivalences and 2,041,440 both-full prime-square conditions. It counted 13,387 bad edges and 13,476 erasures with multiplicity across the scales, and verified every pair's scale budget. The comparable-block experiment uses two separated 12-prime blocks, all 576 words at u=1,3 and a deterministic three-quarter mask of 432 words at u=5; all 850,176 mixed pairs are enumerated. Each conditional outside fiber has at most one observed erasing candidate, versus the rigorous cap nine. At u=1 and u=3 the proven coarse lower is 72; the actual palettes are much larger. The sparse example's coarse bound is zero, as explicitly recorded. These finite ranges and masks are choices made for diagnostics, not claims of optimality or finite weighted-mass growth.

Mathematical self-review: (1) uses exact pi and conjugate valuations; the cancellation is not falsely excluded. In (3), q/p and every other denominator are units, since the omitted prime is unique within the block and blocks are disjoint. The i factor is the second color's unit, and multiplication by odd u ensures disjointness. Coset packing bounds actual erasing choices, not arbitrary norms. The circle argument needs nonzero pins, which hold for these words. The row sum counts multiplicity, not union; inequality is in the correct direction. The multiple-omission projection is only decoded on disjoint supports. No result relies on extrapolating finite search. Independent human review and Lean kernel verification remain outstanding. The separate field/algebraic interfaces do not formalize the whole analytic/combinatorial theorem.

Research-only. Root remains publicly open. Corrected aggregate 47938362703 still has no jobs or artifacts; superseded 47905007106 queued, not relaunched. No local lean/lake/elan, and local git fetch failed DNS resolution for github.com. No root proof or site filing.
