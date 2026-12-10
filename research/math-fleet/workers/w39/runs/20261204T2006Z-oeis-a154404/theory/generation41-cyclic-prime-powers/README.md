# Weighted local-lemma criterion for cyclic prime-power supports

Generation 41 continuation of generation41-cyclic-local-lemma and generation41-triangular-powers. Written mathematical deduction, not Lean verified or independently analytically reviewed. It treats repeated support-prime exponents in cyclic groups, including exponents growing with the size of the primes; no claim of pointwise positivity.

## Proposition

Retain the even modulus M, residue R, nonzero-residue odd-prime coordinates p, core periods dividing 30, and groups with nonempty supports S from generation41-cyclic-local-lemma. For each prime l occurring in a support fix a positive integer E_l and an integer k_l>=1 such that l>=2^k_l and l>=16*r_max, where r_max is the largest support size. For each p in group S require that its exact Fibonacci matrix period divides 30*prod_(l in S) l^E_l and contains all l in S. Require sum_(l in S) k_l>=16 for each group. Put

    B_S = 7 * sum_(1<=j_l<=E_l for l in S) 1/(sum_(l in S) k_l*j_l).

Let the group intersection graph have edges between supports with nonempty intersection. Suppose there are real numbers 0<x_S<1 with

    B_S <= x_S * prod_(T adjacent to S)(1-x_T).

Then infinitely many positive integers in R mod M have a Hou–Zeng representation. In particular the easily checked sufficient symmetric condition is B_S<=1/(4(D+1)) for every group if the maximum intersection degree is D.

## Proof

Fix a core unit as in the preceding packet, and choose independent uniform unit residues modulo l^E_l for each l. Every p in group S has an exact exponent vector j=(j_l), all entries positive. For this vector define q=prod l^j_l, V=prod (l^j_l-l^(j_l-1)), and t=sum k_l*j_l. Unit reduction to this vector of powers is uniform. Since every l^j_l divides P_p and the even multiplier m is prime to these primes, distinct unit tuples modulo those powers give distinct indices modulo P_p. The even one-hit lemma applies. For h_j coordinates of this exact vector, the probability that one hits is <=h_j/V.

The capacity argument in the preceding squarefree packet remains valid verbatim for q with repeated powers. Indeed p=1 mod 2q and p=1 or 4 mod 5, their distinct-prime product divides G(30q)=L_(15q), and V/q=prod(1-1/l)>=15/16. Moreover q>=2^t and t>=16. The same lower product comparison gives h_j/V<7/t. It does not depend on primality of q or on any factorization of the Lucas number. Sum over the exact exponent vectors to obtain Pr(A_S)<=sum h_j/V<B_S. Events A_S depend only on the independent variables in S, regardless of exponent.

For the asymmetric local lemma, the conditional-probability induction in the preceding packet works with individual x_S. Given a set J of conditioning absences for event A_S, separate neighbors N and nonneighbors K. Independence bounds the numerator by Pr(A_S); induction and the chain rule bound the denominator by prod_(T in N)(1-x_T). The resulting quotient is <=x_S because the assumed bound includes all neighbors. As before every conditioning absence event is positive by induction, and the probability of eliminating all events is >=prod_S(1-x_S)>0. For the symmetric condition set x_S=1/(2(D+1)) and use Bernoulli exactly as in the preceding packet.

Choose a zero-hit tuple, extend the unit to the full period lcm, handle zero-residue coordinates by the rank argument, choose the even zero-support Catalan, and apply Dirichlet as before. All earlier lemmas and their attributions remain in force.

## Uniform examples with arbitrarily large exponents

If all primes are at least 2^k and E_l<=E, the budget of a group of size r is bounded by (7/k)*Z(r,E), where

    Z(r,E)=sum_(j_1,...,j_r in {1,...,E}) 1/(j_1+...+j_r).

For r=1, Z=H_E. For r>=2, group by max j_i=t. There are t^r-(t-1)^r<=r*t^(r-1) vectors, each summand <=1/t. Thus Z(r,E)<=r*sum_(t=1)^E t^(r-2)<=r*E^(r-1). A sufficient uniform threshold for supports of sizes 2 through r_max is k>=28*(D+1)*r_max*E^(r_max-1), together with the size and t conditions above.

For edge groups of a simple cycle (r=2, D=2), the exact sufficient threshold is k>=ceil(84*Z(2,E)), k>=16. At E=1,2,3,4,5 these are respectively 42,119,209,305,405. The E=2 sum is exactly 17/12. A simple linear upper bound is Z(2,E)<=3E/2-H_E. For max coordinate t, the shell sum is 2*sum_(i=1)^t 1/(t+i)-1/(2t). The elementary chord inequality 1/(t+i)<=1/t-i/(2t^2), obtained by multiplying by t+i, bounds this shell by 3/2-1/t. Sum the shells. Consequently k>=126E suffices for every E>=1, and E may grow without bound as the smallest support prime grows. There is no bound on the cycle length or number of groups. This gives a coupled repeated-power class that neither the separated power theorem nor triangular elimination alone establishes.

## Verification and limits

Both exact Python arithmetic implementations passed: tuple enumeration versus convolution for 28 general checks, and shell accumulation versus sum multiplicity for 100 edge-exponent bounds. These are regressions for the symbolic proof, not its justification. The one-hit, matrix-gcd, rank, and Catalan support facts are inherited from prior W39 packets. No external novelty claim. The thresholds remain conservative and are very large; arbitrary fixed small-prime cycles, general period families, pointwise positivity and the original universal target are unresolved.
