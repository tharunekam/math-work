# Repeated-41 binary/41 forest valuation split

Research only, sess-20261208-1829-6e85b1. The registered H2 asks for a uniform upper bound on the binary exponent; this note proves a new necessary lower bound and does not solve H2. Inputs are the canonical unitary balance, the ten known ordinary primes and unique supplier property from [the H2 handoff](../handoff.md). Refined rows additionally use the indicated forced primes from its interval refinements; the base row does not rely on those refinements.

Put a=v2(n), e=v41(n), and let X be the ordinary primes. The exact balance is

    (2^a+1)(41^e+1) product_{p in X}(p+1) = 2^(a+1) 41^e product_{p in X} p.

Every ordinary prime has exactly one supplier, either one exceptional factor or an ordinary prime's successor. An ordinary parent is strictly larger than its ordinary child (the quotient of its successor by the odd child is even). Following parents must terminate at an exceptional root. Consequently X is partitioned into two disjoint forests S,T, rooted at the odd prime factors of 2^a+1 and (41^e+1)/2 respectively. All root factors occur once; 41 does not divide either exceptional factor by the hypotheses and 41^e+1 mod 41, and v2(41^e+1)=1 since 41=1 mod 4. The binary factor supplies 5, and 5 supplies 3, so both belong to S.

For U=S or T write B_U=sum v2(p+1), V_U=sum v41(p+1), E_U=product (p+1)/p. Cancellation of every internal ordinary child gives

    2^B_S 41^V_S = (2^a+1) E_S,
    2^(B_T+1) 41^V_T = (41^e+1) E_T.

Global valuation gives B_S+B_T=a and V_S+V_T=e. Set D=V_S=e-V_T>=0 and b=B_T+1. The exact split yields

    t=2^b/41^D = (1+41^(-e)) E_T = 2/((1+2^(-a)) E_S).

Let K be any forced set of ordinary primes containing 3 and 5, and J=K intersect T. Every edge between two known primes p,q with q dividing p+1 forces the two vertices into the same forest. Therefore J is a union of connected components of the known-edge graph, excluding the component containing 5. Define E(J)=product_{p in J}(p+1)/p. Strict inequalities follow from the two exceptional Euler factors:

    E(J) < 2^b/41^D < 2/E(K minus J) <= 5/4.

Moreover a >= b-1 + sum_{p in K minus J} v2(p+1), with a=2 mod 4. This retains the known binary width on the complement, not just a global product bound. The interval is narrow because E(K) is close to 2.

The exact integer verifier independently enumerates component unions and all subsets satisfying the edge constraints, then compares the unique possible dyadic numerator by two methods. For each D it either uses the first power of two strictly above E(J)*41^D, or the bit length of 41^D (the only possible b since the ratio lies strictly between 1 and 5/4). To certify that later D cannot lower a, note b>=bit_length(41^D) and B_S>=v2(4)+v2(6)=3. Hence a>=round_to_2_mod_4(bit_length(41^D)+2), a nondecreasing bound. The scan stops only when this exceeds or equals the best witnessed relaxed a. All witnesses are relaxed arithmetic assignments, not unitary-perfect numbers.

| Additional forced primes | Minimum D in relaxation | Lower bound on a |
| --- | ---: | ---: |
| none | 674 | 3642 |
| 26407 | 674 | 3642 |
| 53791 | 674 | 3646 |
| 26407, 131071, 166783 | 3317 | 17834 |
| 26407, 131071, 262111, 524287 | 674 | 3650 |
| 53791, 41983 | 674 | 3654 |
| 53791, 107581 | 674 | 3646 |

In particular the ten-prime hypotheses alone imply at least 674 copies of 41 are supplied by the entire binary descendant forest, and a>=3642, improving the earlier 3046 lower bound. If the four deeper arms in the handoff cover the support, a>=3646; the 166783 arm is much more restrictive. No upper bound on a follows: large D remains possible in this relaxation. This result is a mathematical derivation with two exact arithmetic replays; neither the split application nor these finite bounds have a Lean kernel receipt. Next step: constrain how the binary forest can actually supply the required 41 valuations using the root source exclusions and the supplier chains. Existing H1 and H2 integration runs are separate.
