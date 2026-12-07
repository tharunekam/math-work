# Shared-coordinate information and the private-prime restriction on common height

Suppose that the ordinary CDF of R=product_p (1−1/p)^{B_p}, with independent Bernoulli bits of means 1/p, has a finite strictly positive derivative at x in (0,1). Let I be a fixed bounded interval of positive length, h tend to zero, Y=1/h, H=log Y, and condition on R in J=x+hI. Independently sample two copies of this conditional law, with squarefree prefixes M,N through Y. Write Q for their joint prefix law and P for the two independent ordinary prefixes. Put G=gcd(M,N) and S=R_M/R_N with R_m=phi(m)/m. For a statistic W, D(W) means the relative entropy of its law under Q with respect to its law under P. Let

    Gamma=max_{p dividing exactly one of M,N} min(log p/H,1−log p/H),

with maximum zero when the set is empty. Then, in natural logarithms,

    D(S)+2 E_Q log G = 2H+O_x,I(H/log H),                                     (1)
    D(S)+D(G)+I_Q(S;G) = 2H+O_x,I(1),                                         (2)
    E_Q[(2 log G/H + Gamma − 2)_+] = O_x,I(1/log H).                           (3)

In particular log G/H<=1+o_P(1). On the sector with a private prime p at exponent in [a,b] inside (0,1), the right-hand bound is 1−min(a,1−b)/2+o_P(1): this means that a violation by any fixed positive margin has unconditional posterior probability tending to zero. It holds conditionally when the sector's probability has a positive lower limit. In the existing Poisson range c=30/43 the quantitative normalized bounds include

    liminf D(S)/H >= (1−c)^2 = 169/1849,
    limsup E_Q log G/H <= 1−(1−c)^2/2 = 3529/3698.                             (4)

The common height here is genuine shared prime mass, including small primes whose selected labels may have positive posterior probability. S is the exact signed rational quotient. Checking only its distance from 1 loses the prime labels used in (3).

## Two-copy entropy and the unknown common pattern

The finite-prefix estimates used here can be obtained directly. The true hit probability is (d|I|+o(1))h. For p>Y, exact single-bit deletion sends J into x+[-C h,C h] with C independent of p. The normalized prior odds formula and finite upper density give Pr(B_p=1|hit)<=C'/p. The posterior mean of the omitted ratio loss is at most C' sum_{p>Y}p^(-2)=O(h/H) by the prime number theorem. Each posterior prefix therefore lies in a fixed enlargement J' with margin h except with probability O(1/H). Conversely, given a prior prefix in J', the independent omitted loss is at most h with probability 1−O(1/H), so that P(R_M in J')=O(h) follows from finite upper density. The binary entropy bound for the pair falling in J'^2 now gives D(Q||P)>=2H−O(1); data processing on the true conditioning event gives <=2H+O(1). The same data processing gives for any event B of the prefixes with Q(B)=delta>0

    D(Q(.|B)||P) <= 2H+C+log(1/delta).                                         (5)

In the prior the expected prime count in one prefix is O(log H). Its upper tail above integer n is at most (e C log H/n)^n by the Bernoulli exponential moment. Summing beyond a sufficiently large multiple of H/log H, and dividing by the hit probability, gives E_Q omega(M)=O(H/log H). Write q_p for the one-copy posterior inclusion probability. The two-copy common indicator at p has probability q_p^2. Subadditivity of Shannon entropy and h_bin(q^2)<=2q yield

    H_Q(G) <= sum_p h_bin(q_p^2) <= 2 sum_p q_p = O(H/log H).                   (6)

Indeed −q² log(q²)<= (2/e)q and −(1−q²)log(1−q²)<=q². No posterior independence between different primes is used.

The finite rational S determines all the signed private indicators xi_p=1_{p|M}−1_{p|N}. In a nontrivial multiplicative relation among the Euler factors inspect the largest prime with a nonzero exponent. Conditional on that signed vector under P, the shared bits are independent on the coordinates where xi_p=0, with odds (p−1)^(-2), and are zero elsewhere. Thus for every admissible g,

    P(G=g|S=s) = C_s/phi(g)^2,        C_s=product_{xi_p=0}(1+(p−1)^(-2))^(-1).

An absolute positive constant bounds C_s from below. The pair (S,G) determines both ordered prefixes. The entropy chain rule, also under any new law Q' supported by Q, gives exactly

    D(Q'||P) = D(Q'_S||P_S)+2 E_Q' log phi(G)−E_Q' log C_S−H_Q'(G|S).          (7)

On every actual conditioned realization R_G>=R_M>=R>=x/2 once h is small. Thus log(G/phi(G))=O_x(1) uniformly, even after further restrictions. Equations (6),(7) prove (1). Under P, the unconditional G bits are independent Bernoulli(1/p²), with P(G=g)=C_0/product_{p|g}(p²−1) and C_0=product_{p<=Y}(1−1/p²). The logarithm of P(G|S)/P(G) on actual support equals log(C_S/C_0)+sum_{p|G}log((p+1)/(p−1)), which is O_x(1) in absolute value since (p+1)/(p−1)<=(1−1/p)^(-2). The joint divergence with respect to P_S times P_G is consequently D(Q||P)+O_x(1). Expanding that divergence proves (2).

## A prior cost for a private prime in the quotient

For a dyad [U,2U] clipped to [2,Y], let A_U denote the event that the signed quotient has some private prime in this dyad and |log S|<=C h. It is measurable from S. Uniformly,

    P(A_U) <= C' (1/U+hU).                                                       (8)

For either sign the odds for xi_p=sign relative to xi_p=0 are (p−1)/((p−1)^2+1)<=2/p. Clearing the signed coordinate, summing odds, and dropping its zero restriction upper-bounds P(A_U) by the expected sum of these odds over p satisfying |log S +/- log(1−1/p)|<=Ch. For every realization of the cleared quotient (under the one common unconditioned law), the derivative of log(1−1/t) on the dyad is 1/[t(t−1)], comparable to U^(-2). The allowed integers lie in an interval of length O(hU²). Multiplying their number by O(1/U) and summing the two signs yields (8). This estimate uses no short-interval prime asymptotic.

The posterior event L={|log S|<=Ch} has probability 1−O(1/H) for a fixed sufficiently large C, by the two one-copy enlargement estimates. On L, divide the configurations contributing positively to (3) by the dyad of a private prime attaining Gamma (resolve all ties deterministically; give empty support its own label). There are O(1+H) disjoint bins including the complement. On a nonempty private bin of posterior mass delta choose gamma_U=min(log U/H,1−log U/H); on the bin |H Gamma−H gamma_U|<=log 2. Equation (8) implies D(Q_{S|bin}||P_S)>=−log P(A_U)>=H gamma_U−O(1). On the empty-support bin use zero. On L^c keep only the positive part of 2 log G/H−2 in a separate bin and use the trivial nonnegative divergence; its discarded extra Gamma costs O(1/H) in normalized expectation since Gamma<=1/2.

For each of these bins use (5) and (7). After multiplying by its posterior mass, sum over bins. The total contributions of delta log(1/delta) are O(log H) by the number of bins. The sum of delta H(G|S,bin) is at most H_Q(G), since conditioning (including membership of a complementary bin) decreases Shannon entropy on average. All O(1) terms contribute O(1). This proves the stronger unnormalized bound O(H/log H) for the integral of (2 log G+H Gamma−2H)_+, hence (3). In particular (3) implies 2 E log G/H <=2−E Gamma+O(1/log H).

## Averaging the guaranteed private primes

For c<a<t<1, the earlier W28 conditional-prime theorem e342fdcc071b376ce7fb7de46fe0d52f93bb8415 gives the Poisson law of intensity du/u on [a,t], jointly for two independent conditioned copies by product convergence. It is originally expressed in −log R; the transformed endpoints of x+hI differ by O(h²) from their linearizations. At a positive derivative the symmetric difference has mass o(h), giving the same conditional law. Two independent diffuse finite Poisson processes have no common exponent. Under weak convergence of the pair on a compact interval with null endpoints the probability of any exactly shared exponent therefore tends to zero (one can first forbid two locations within epsilon and then decrease epsilon). It follows that

    Q(some private exponent in [a,t]) -> 1−(a/t)^2.

As every exponent here is above 1/2, on this event Gamma>=1−t. Integrating this tail in t from a to 1 and using Fatou gives liminf E Gamma >= integral_a^1 [1−(a/t)^2]dt = (1−a)^2. Take a down to c and use (1),(3) to obtain (4). The full-compass restriction (3) requires no Poisson result below c.

## Provenance and open case

The earlier private determinant and template-packing results in c31f62ced3e4aa44f7e64c66a13255ee7d7060a1 concern two independent localized prefixes and bound their private rather than common height. The earlier exact product entropy c97484f593443aac95f6a9e3f4a3a734c5e36a4a observes unsigned prime multiplicities. The signed quotient instead hides the common coordinates. The 466-file W28 inventory f8811a5fe39f210387ee98c94659d3e0986c9dab was searched for quotient, overlapping labels, common height, entropy and prime pivots before this calculation. The numerical replay enumerates all 65,536 ordered pairs on eight primes and the 6,561 distinct rational quotients. It checks the conditional prior probabilities and both exact finite entropy decompositions; it is independent of the limiting assertion. A conditional law may still have many unlike rare prime labels, private height at least H and common height below these caps. No bound here contradicts such a law or establishes the original exclusion of positive finite differentiation.
