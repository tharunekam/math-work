# Small-prime squarefree cycles and arbitrary even period cores

W39 generation 42, second packet. The earlier primitive-cycle criterion in c248da3915cad0e03c6ad99dbd7d9c085aed7b1a was limited to a core dividing 30 and split primes. This packet establishes an all-small-prime squarefree class with dependency cycles of unrestricted length, and separately admits arbitrary even period cores (including nonsplit prime coordinates) subject to quantitative core and dependency conditions. These are fixed-progression admissibility statements only.

## 1. Non-strict quarter criterion

In the preceding packet's path/cycle argument, P(A_i)<=1/4 is sufficient in place of P(A_i)<1/4. At the first vertex of a path the conditional probability is <=1/4<1/2; at each next vertex the denominator exceeds 1/2 strictly. The path conditional bound stays strictly below 1/2. On a cycle of length at least four the two endpoint absence factors are therefore strictly greater than 1/2, giving a denominator >1/4 for the closing event, whose conditional probability is consequently <1. Triangles have union probability <=3/4. Disjoint support components combine as before. No optimality of the threshold is claimed; the word "sharp" in the preceding title should be read only as an improved sufficient bound.

## 2. A genuinely small-prime squarefree class

**Proposition.** Let M be a positive even modulus, R any residue. For each nonzero-residue odd prime p|M suppose its exact Fibonacci pair period P_p divides 6*q_S and contains q_S, where q_S is the product of a nonempty finite set S of primes l>=5. Group coordinates by their distinct sets S. (Periods dividing 6 are also allowed but there are no odd primes of such periods, since G(6)=4.) Suppose the intersection graph of the nonempty groups has maximum degree two. Then infinitely many positive integers congruent to R modulo M have a registered Hou-Zeng representation. There is no restriction on support sizes, cycle lengths, or number of groups, and no prime-size cutoff beyond l>=5. Periods of zero-residue coordinates and powers in M are unrestricted. All support exponents in this proposition are one.

Proof. Hold the unit modulo 6 fixed, with m=6 for odd R and m=2 for even R. Choose independent uniform units modulo each support prime. All P_p divide a number of 2-adic valuation one, so p is split and p!=5 (P_5=20); the inherited one-hit lemma gives at most one hit per coordinate on the V=phi(q_S) unit tuples. The product of its h distinct p divides J(3,q_S), as proved in the preceding primitive packet; that proof permits q divisible by 5. The upper bound is 2*alpha^(3V).

If 5 does not divide q, the split candidate product lower bound is >(4qh/3)^h/2. For h>=V/4 this exceeds (qV/3)^(V/4)/2. For a singleton support l>=37, qV/3>=444 and V>=36. For a support of size >=2 not containing 5, q>=77, V>=60, and qV/3>=1540. In either case, with the corresponding (V0,B)=(36,444) or (60,1540), the exact integer inequality

    B*1000^12*V0^8 > 1619^12*(V0+1)^8

holds. The lower bound exceeds alpha^(3V)*(1+1/V0)^(2V)/2 >= 2*alpha^(3V), a contradiction, since V>=V0 and (1+1/V0)^V0>=2. Thus h/V<1/4.

When 5 divides q and the support has at least two members, the necessary p=1 mod 2q gives the simpler lower product >(2qh/3)^h. Except q=35 and q=55, we have q>=65 and V>=48; for h>=V/4 the product is greater than (qV/6)^(V/4) >= 520^(V/4). The same inequality above with (V0,B)=(48,520) contradicts the upper bound (even without the factor 1/2). Thus h/V<1/4 here too.

For the remaining q, the complete exact factorizations of J(3,q) are checked in both scripts. They give these upper counts on coordinates:

    q:   5  7  11  13  17  19  23  29  31  35  55
    h:   2  2   2   3   3   3   4   4   3   4   5

The q=55 quotient includes an old prime 11, so using all five factors as an upper count is conservative. For every q except 5 and 7, h/V<=1/4. For the two exceptional singleton groups use the bad event "at least two hits" instead of "at least one hit". There are at most two coordinates in each such group, each hits at most one unit assignment, and consequently at most one assignment gives two hits. Its bad probability is <=1/V<=1/4. Section 1 simultaneously avoids the bad events in all groups. This leaves at most one hit in each of the two exceptional groups and zero elsewhere, hence at most two odd-prime hits in total.

Extend the constructed unit to the full period lcm as before. The zero-residue coordinates have no hits because F_m is a power of two, and the Fibonacci parity is opposite R. The earlier two-coordinate Catalan support theorem gives an even Catalan nonzero at exactly the (at most two) hit coordinates and zero at all other odd primes of M. Dirichlet applied to the resulting reduced odd residue class supplies infinitely many represented members. This handles small-prime cycles that the large-prime threshold in the preceding packet could not reach.

## 3. Primitive matrix-gcd quotient for all even cores

Let D=2d, d any positive integer, q>1 odd. Write G(N)=gcd(F_N,F_(N+1)-1). By the previously proved exact identity, G(D e)=L_(de) if d is odd and F_(de) if d is even, for every odd e. Binet expresses this as alpha^(de)-alpha^(-de) times a constant factor, 1 for odd d and 1/sqrt(5) for even d. That constant cancels in the Moebius product since sum_(e|q) mu(q/e)=0. Therefore

    product_(e|q) G(D e)^mu(q/e) = B^V Phi_q(A/B) = J(d,q),

where A=alpha^d, B=alpha^(-d), V=phi(q). For even d conjugation swaps A,B (for odd d it swaps their negatives); reciprocity and even degree give an integer in both cases. The same denominator-product estimate from the preceding packet yields 0<J(d,q)<2*alpha^(dV).

If q is coprime to D, every odd p with q|P_p|Dq divides J(d,q), because it divides G(Dq) but no G(De) for a proper e|q. Thus the primitive prime-product bound is valid also for 4|D, allowing nonsplit primes.

## 4. All-core weighted criterion

Let D be any positive multiple of 6. Require each nonzero-residue odd-prime coordinate to have period dividing D, or period dividing D*product_(l in S) l^E_l and containing every l in its nonempty support S of primes l>=7 coprime to D. Suppose some unit u0 modulo D gives at most two core hits under m=6 for odd R or m=2 for even R. As before, use independent uniform unit lifts modulo l^E_l, preserving u0.

For an exact exponent vector j put q=product l^j_l, V=phi(q), t=sum k_l*j_l with l>=2^k_l. Assume t>=16. A coordinate outside the core is neither p=2 nor p=5. The even-index Binet equation X-X^(-1)=c has at most two roots over the splitting field. Distinct even indices modulo the exact matrix period give distinct X, since both eigenvalues at even powers are reciprocal. So each coordinate hits at most two unit assignments. The necessary split/nonsplit congruences imply p=+1 or -1 modulo 2q, respectively, because q is odd. The increasing union of candidate sequences 2q-1,2q+1,4q-1,4q+1,... has ith term >q*i (q>1). Thus h distinct primes have product >q^h*h!>(qh/3)^h.

Put C=max(3,ceil((14d+20)/33)). If h>=C*V/t, then V>=q^(9/10) (as before) and t<=2^(t/4) for integers t>=16 give

    qh/3 >= (C/3)*q^(19/10)/t >= 2^(33t/20).

Here the integer induction for t<=2^(t/4) uses equality at 16 and (17/16)^4<2. The lower prime product exceeds 2^(33*C*V/20) >= 2^(7*d*V/10+V) >= 2^(1+7*d*V/10), contradicting the primitive upper bound. Thus h/V<C/t, and the group event of any nonzero-coordinate hit has probability strictly less than

    B_S = 2*C*sum_(1<=j_l<=E_l) 1/(sum k_l*j_l).

The earlier asymmetric local lemma applies, or, when the group intersection graph has degree at most two, the non-strict quarter criterion B_S<=1/4 applies. No support-size restriction is needed. These conditions yield zero hits in all noncore groups and at most two in the core, so the Catalan support and Dirichlet transfer completes the proof. This all-core estimate is deliberately conservative; it does not claim to subsume every sharper odd-core bound.

The finite core condition can be checked uniformly in R: enumerate all odd primes dividing G(D), and all units u modulo D. For each m in (6,2), sum over these primes the largest mass of a nonzero Fibonacci residue among u. If the sum is <3, then for every R of the corresponding parity some unit gives at most two core hits (omitting any zero-residue coordinate does not increase the upper bound). The exact prime factorization and histograms are independently verified for 16 cores. Both parities are eligible for

    D=6,12,18,24,30,36,48,60,72,84,96,120,180.

The even-target condition also holds for D=144,240,360. The computed bound is not <3 for the odd-target cases of these last three; no impossibility is asserted. This is a uniform sufficient core list, not a classification.

## 5. Nonsplit squarefree cycles at D=12

For D=12, the core has no odd primes (G(12)=8). Take two-element squarefree supports with distinct primes l,l'>=719 and degree-two intersection graph. Put q=l*l', V=(l-1)(l'-1), V0=515524=(719-1)^2, B=floor(719^2*V0/24)=11104408440. If h>=V/8, the prime product bound from section 4 is >(qV/24)^(V/8)>=B^(V/8). The exact integer inequality

    B*1000^48*V0^8 > 1619^48*(V0+1)^8

makes this greater than alpha^(6V)*(1+1/V0)^V >= 2*alpha^(6V), impossible. Therefore 2h/V<1/4 and all groups can be avoided. This proves progression admissibility for squarefree two-support cycles with periods dividing 12*q and containing q, including nonsplit primes, at the sufficient lower threshold 719. Unlike D=6, it permits period divisibility by four. For repeated powers with D=12, C=4 and section 4 supplies the general sufficient weighted budget 8*sum(1/t). Arbitrary small nonsplit cycles are not established.

## Verification and limitations

Both exact programs passed. They evaluate 66 primitive quotients using linear recurrence/Moebius inversion versus homogeneous cyclotomic polynomials and fast powering in Z[alpha]; their sorted-value digests match. All 11 small quotient factorizations and 16 core factorizations are independently verified (trial division through each square root versus independently discovered factors and a sieve). Core residue histograms agree between linear integer Fibonacci and modular fast doubling. The symbolic deductions are not proved by finite tests. No independent analytical peer review or Lean check of these new results, no assertion of optimality or external novelty, and no full-target proof or counterexample. Earlier W39 mathematical authorship and references are retained.
