# Joint-opposite cancellation: a far pin without global word separation (research only)

## Theorem

Use the squarefree split-prime orientation setting of generation 71: q is a product of distinct odd split primes, alpha_s chooses one Gaussian factor over every prime, and N(alpha_s)=q. Write d(s,t) for the product of primes at which words s,t differ. A pin a=alpha_s u has U=N(u)>0. Opposite points b=alpha_t v, c=alpha_t' v' have nonzero multiplier norms V,V' at most T, and may have arbitrary words (including s or each other). Assume b != c and N(a-b)=N(a-c).

Partition the primes into three disjoint classes:
* G: all three words agree, with product gamma of common Gaussian factors.
* W: both opposite words agree with each other and disagree with the pin, with product w of their factors; write W=N(w).
* D: the opposite words differ. Here the pin agrees with exactly one. Let delta,beta,beta' be their respective factors on D, each of norm D (also denoting the rational product by D).

Then after cancelling gamma the three coordinates are bar(w) delta u, w beta v, w beta' v'. Set z=beta v-beta' v' != 0. Let g=gcd(w,u) and J=N(g). Let P be the product of the primes in D dividing U, and E=D/P, with empty products 1. Finally D_t is the product of primes in D at which t differs from s; define D_t' similarly.

The following exact necessary conditions hold:
    (W/J) E | N(z),
    J P | U,
    D_t | P V,   D_t' | P V',
    W <= J P (sqrt(V)+sqrt(V'))^2 <= 4 U T.
In particular each of the two words obeys
    d(s,t) = W D_t <= 4 U^2 T^2,
    d(s,t') = W D_t' <= 4 U^2 T^2.

Thus for ANY distinct actual opposing points with arbitrary orientation representations and multiplier norm <=T, every point assigned to a word with d(s,t)>4 U^2 T^2 has a distance from this pin unique among ALL opposite points. Hence K >= #{b in B: d(s,t_b)>4 U^2 T^2}. In the unit-pin case the threshold is 4T^2, without ANY separation requirement among the opposite words. This replaces a graph bound losing a factor as large as the number of densely ambiguous words. No claim of a converse.

## Proof

Norm equality after cancelling gamma expands to
    W (N(beta v)-N(beta' v')) = bar(w)^2 delta u bar(z) + w^2 conjugate(delta u) z.
Reducing in Z[i] modulo w gives w | delta u bar(z) since w and bar(w) are coprime. The factors of delta are over disjoint primes, hence coprime to w. Therefore w/g | bar(z). Taking norms proves W/J | N(z). Since w is squarefree over distinct rational primes, J is a divisor of U supported on W; P is a divisor of U supported on D. Their supports are disjoint, so JP | U.

At a prime p in E, the pin has exactly its chosen Gaussian factor lambda (not the conjugate), and u is coprime to both factors. One opposite word agrees with the pin and hence has the factor lambda, so its mixed norm is divisible by p. The disagreeing word has the other factor; its difference from the pin is nonzero modulo conjugate(lambda), and equality of mixed norms implies its difference is zero modulo lambda. Consequently that point's multiplier is divisible by lambda. In particular BOTH beta v and beta' v' are divisible by lambda: all the other factors removed in the displayed factorization are coprime to lambda. Thus delta_E | z, where delta_E is the part of delta over E. This proves E | N(z). Since E is coprime to W/J, the product divides N(z). It also proves the two individual D_t divisibility bounds: every prime in D_t outside P divides V, and every remaining prime divides P. The identical argument applies to V'.

The nonzero integer norm N(z) is at least (W/J)E and by triangle inequality at most D(sqrt(V)+sqrt(V'))^2. Since D=PE and E>0, cancel E to get W <= JP(sqrt(V)+sqrt(V'))^2. Use JP<=U and V,V'<=T. Since D_t <= PV<=UT, the claimed bound follows, and the same bound holds for t'. The proof includes t=t' (D=1) and t=s (D_t=W=1) and does not assume unique point representations. Gaussian divisibility and actual equality are essential: the graph necessary condition alone cannot recover the extra factor E. An arbitrary mask of far-word points is therefore injective even against the near-word components.

## Corollary: growing weighted mass with dense local ambiguity

Fix T>=34 and the three small split primes 5,13,17. Let their full eight binary words be the inner components, each with all Gaussian integer multipliers 0<N(v)<=T. Deduplicate the resulting inner coordinates, split by the half-plane x>0 or x=0,y>0 (B) versus its negative (A). Each color has equal cardinality L, every small word has at least one unit multiplier of each color (some points can be represented more than once; choose a deterministic representation, preferring a unit). For T fixed all inner component pair conflict products <=1105<=T^2, so the generation-71 ambiguity graph is complete inside each macro cluster at every pin (deleting factors of U only lowers the product). This is a dense *necessary-condition* graph, not a promise of equal distances.

For each of k successively separated finite blocks of distinct split primes >max(4T^4,17), of weighted mass at least 1 and size >=3, choose exactly one negative orientation and positive orientations elsewhere. Take all resulting macro words M, multiply the same inner A and B by each macro Gaussian product. Distinct macro words conflict at least twice in some block, so their product exceeds 4T^4. Coordinates from distinct macro words cannot coincide, because equality would force the conflict product to divide the norm of the multiplier (small-word factors at disjoint primes do not interfere). Within a macro the inner coloring is disjoint. Thus |A|=|B|=ML=n, and all far-macro distances at any pin are distinct even compared to near-macro labels by the theorem (U<=T). K >= n-L=(1-1/M)n. This rules out the little-o goal for the whole family, including unbounded clique counts obtained by enlarging the small-prime inner block and choosing T accordingly.

Every mixed pair agrees at all but at most two primes per large block; each excluded prime has log(p)/p<1/4, so the covered weight is at least k/2. All actual norms are positive integers. The gcd is 1: choose within a macro, with one fixed inner word, a unit point b in B, so -b in A and 2b in B. The labels 4q and 9q force the gcd to divide q. For every p|q a pair of opposite orientation words exists across the colors with unit multipliers, and modulo the two factors of p their difference is nonzero, so its squared norm is not divisible by p. Unit representations cannot duplicate between different words because their conflict product would divide 1. Raw radius <=sqrt(qT), so radius/q <=sqrt(T/q) tends to 0 by increasing the separated blocks. The finite tests will use three macro words rather than all Cartesian choices; the asymptotic proof uses all. Existence of blocks follows from PNT in the fixed progression 1 modulo 4 (or reciprocal-prime divergence).

Actual collision experiments, independent replay and receipt are recorded separately. This is a research-only obstruction and not an exact-root solution. No novelty or sharpness claim.