# Rational centres for bounded non-Fermat support, with one unrestricted prime

Let 0<x=a/b<1 be reduced and m a positive squarefree label with R_m=φ(m)/m>x, T_m=1/(R_m−x), e_m=m/T_m. Write F_i=2^(2^i)+1. Call an odd prime ordinary here if it is not a Fermat prime; its magnitude and every prime factor of p−1 are unrestricted. The prime 2 is treated separately. On eligible labels P⁺(m)≤T_m, use the registered V_s(m)=(log m/log T_m)^s/[e_m(log T_m)^2] for fixed s≥0.

1. At EVERY rational centre, the total eligible V_s mass of labels with at most one ordinary odd prime is finite. Among all sufficiently large such labels there is no genuine last offset 0<p−Q_(m/p)<1. Any prime odd part of φ(m), however large or variable, is included in this result, as is any arbitrary odd part supplied by a single factor p−1. Neither a density hypothesis nor a prior bound on the odd part, first offset or terminal height is used.
2. A rational x admits positive labels tending to x from above with at most K ordinary odd factors if and only if it has a representation by an infinite cofinite subset of the Fermat factors and a finite set of at most K ordinary odd primes, with an optional factor 2. All factors assigned to the infinite support must be prime. If present, that support is unique. Its consecutive finite truncations are eligible and have last offset exactly one. This is a conditional description of the support, not an assumption about the unknown infinitude of Fermat primes or composites.
3. For numerous rational centres one has a quantitative exclusion at ALL fixed ranks. Write D for the product of the ordinary odd primes of m, times 2 if 2 divides m. If the odd part of b is nonsquarefree, noncyclic, or contains a Fermat prime, then uniformly on R_m>x,

       R_m−x ≫_(a,b) D^(−3),       log(2T_m) ≪_(a,b) 4^ω(D).             (1)

   Here cyclic for a squarefree positive integer c means gcd(c,φ(c))=1. The same bounds hold if both 5 and 641 fail to divide a, or if both 9 and 274177 fail to divide a. These conditions include every numerator a<45: a<45 cannot be divisible by both 5 and 9, and the alternate witness primes are larger. For example (1) applies at x=2/3, 4/5, and 1/b for every b≥2. In particular at these centres odd(φ(m))≫_x(log T_m)^(log 3/log 4) pointwise, and its number of prime factors with multiplicities tends to infinity. The fixed-number-of-non-Fermat sector at 3/4 and the D^(−3) method there are due to the earlier W28 paper nonfermat-rank-gap.md; the wider rational criteria and the all-centre one-free-prime conclusion are separate.

## Infinite-support classification

For a set U of Fermat indices let Z_U=∏_(i∈U)(1+2^(−2^i)). Expanding the absolutely convergent product gives Z_U=Σ 2^(−n), over the nonnegative n all of whose set binary digits are indexed by U. When U and its complement are both infinite, the binary fractional digits have infinitely many ones at n=2^i, i∈U, and zero runs of length 2^j at n=2^j,...,2^(j+1)−1 for omitted j. They are not eventually periodic and Z_U is irrational. There is no ambiguity of a terminating expansion. If U is finite Z_U is dyadic rational, while cofinite U gives Z_U=2/∏_(i∉U)(1+2^(−2^i)) by the geometric product identity.

Suppose R_(m_n)>x tends to rational x with the ordinary-prime count bounded. Pass to a diagonal subsequence of prime indicators. The finitely many persistent ordinary factors form a fixed finite D₀ including the stabilized factor 2, and the product contribution of the other ordinary factors tends to one because their number is bounded and their minimum tends to infinity. The Fermat indicators converge to some U of genuine prime indices, and their products converge to Z_U by the uniform absolutely convergent tail. Thus x=R_(D₀)/Z_U. Finite U is impossible: eventually every factor of the finite limiting support is present, and any extras can only decrease the ratio to at most x. Irrational Z_U is likewise impossible. Therefore U is cofinite. Two resulting cofinite representations may cancel their common infinite tail, a strictly positive product. Equality of the remaining finite squarefree Euler ratios forces equal supports by the largest-differing-prime argument. Conversely consecutive truncations of a cofinite prime representation converge strictly from above.

If such a limit exists, every sufficiently close positive label in any fixed-rank class contains all of D₀ and has the same Fermat choices as the limit on every prescribed fixed finite interval of indices. Otherwise a contradicting subsequence has a different limiting support by this same compactness argument. If no cofinite representation exists there are consequently no arbitrarily late positive labels in that class.

## One ordinary odd prime, including all genuinely deep last successors

Assume now that unbounded times occur with at most one ordinary odd prime. The cofinite representation exists. Fix J₀ beyond its finite set E of omitted indices. All sufficiently late labels contain D₀ and match the limiting choices through J₀. Let j>J₀ be the first missing Fermat factor in the cofinite tail, N=2^(2^j), and B the product of D₀ and all required Fermat factors at indices <j. Then

    B=D₀(N−1)/∏_(i∈E)F_i,    R_B=x/(1−1/N),    T_B=(N−1)/x,    Q_B=N.

In particular e_B is a fixed positive constant and B is comparable to N. The index j tends to infinity for unbounded terminal times. The full positive label may contain later Fermat factors and at most one additional ordinary odd prime p. If D₀ already has one such factor, there is no extra p. The stabilized 2 cannot be extra.

With no p, the ratio of all later Fermat factors, even on taking every index ≥j+1, is at least 1−1/N². Hence R_m≥x(1+1/N), T_m≤N/x, and eligibility excludes even the first later F_(j+1)=N²+1 for large N. Thus m=B. Its last prime F_(j−1) has offset one since Q_(B/F_(j−1))=sqrt N. The weight is O_(x,s)((log N)^(−2)).

With an extra p, positivity forces p>N since R_(Bp)=R_B(1−1/p) must exceed x. Since p differs from the first missing F_j, h=p−N is odd and ≥3. Using all later Fermat factors as the Euler-product lower bound yields the exact estimate

    R_m ≥ x(1+1/N)(1−1/p) = x[1+(h−1)/(Np)],
    T_m ≤ Np/[x(h−1)].

Eligibility gives h−1≤N/x, so p=O_x(N). Then T_m=O_x(N²/(h−1)), excluding all indices ≥j+2. If F_(j+1) is present, eligibility also bounds h by a constant depending only on x. It is the last prime, and its offset is N²+1−Q_(Bp)=N²−p(N−1)/h, greater than N²/2 for large N since h≥3. There are O_x(1) labels in this case per j, each costing O_(x,s)((log N)^(−2)): T_m≥T_B, log m=O_x(log N), and e_m≥1/b. If F_(j+1) is absent, m=Bp with last offset h≥3 and e_m=e_B h. Its weight is O_(x,s)(1/[h(log N)²]); summing over all integers 3≤h≤1+N/x costs O_(x,s)(1/log N). Since log N=2^j log 2, the total over j converges. Bounded starting times contain only finitely many eligible labels. This proves the first two assertions without having to decide whether a cofinite family of Fermat primes exists.

## Quantitative binary gap tests

For an actual label in (1), R_m=R_D/Z_U for a finite U. Put z=R_D/x in lowest terms of denominator H≤aD. Take a power n=2^j≥128 with 2^n≥8H, choosing the smallest such power, and let P be the head product over U below j. The finite P and the cofinite completion P/(1−2^(−n)) have denominators dividing 2^(n−1) and 2^n−1 respectively. The finite value cannot equal z since R_m>x and P≤Z_U. For the cofinite completion the corresponding ratio is

    (R_D/2) ∏_(i<j, i∉U)(1+2^(−2^i)).

Its odd reduced denominator divides D, is squarefree, and contains no Fermat prime. Moreover any odd prime dividing it divides D and not φ(D), whence no other denominator prime can be 1 mod that prime. This proves impossibility of equality under the denominator criteria. This cofinite comparison is an algebraic reference, so later composite Fermat values do not invalidate it.

For the numerator alternatives, j≥7 and U contains neither 5 nor 6 since F₅ and F₆ are composite. Use 641|F₅ with 5|640, and the prime 274177|F₆ with 9|274176. These classical factor identities, including primality, can also be verified by trial division to the square root and modular exponentiation; the F₆ witness was used and checked in nonfermat-rank-gap.md. In a supposed equality with a/b, each displayed prime q either divides a, or must divide D to cancel its factor in the odd numerator. In the second case its shifted factor q−1 divides φ(D). Every Fermat-prime power in q−1 then divides a, since no such prime divides D or another odd denominator in the expression. The stated disjunctions prevent equality.

Both references consequently differ from z by at least 1/(H2^n). If j∉U the finite head differs from Z_U by at most 3·2^(−2n); if j∈U the cofinite completion differs by at most the same amount. This follows from ∏_(i≥j+1)(1+2^(−2^i))=(1−2^(−2n))^(−1). Thus |z−Z_U|≥1/(2H2^n). Since 2^n≤max(2^128,(8H)²), this proves the first bound in (1).

For the second bound use a rank envelope on positive prefixes keeping all the Fermat factors fixed. Let M_i be the supremum of log(2T) for positive inputs with i factors in D, or 0 for an empty class. M_0 is bounded by (1)'s first estimate. If the full time is at most twice a proper prefix time, it is already bounded by twice their maximum. Otherwise, on sorting the D factors, the next prime has p_(i+1)≤2(r−i) T_i because the remaining ratio loss is bounded by (r−i)/p_(i+1) and is ≥1/(2T_i). It follows that log D≤Σ_(i<r)M_i+log(r!). The cubic D bound yields M_r≤3Σ_(i<r)M_i+O_x(r log(2r)); summing this recurrence gives M_r=O_x(4^r). At least r−1 factors of D are odd ordinary primes, each supplying at least one odd factor ≥3 in φ(m). This proves the pointwise odd-part conclusion. It does not decide the mass at unbounded ordinary-prime rank.
