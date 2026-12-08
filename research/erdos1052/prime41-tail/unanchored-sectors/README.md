# Repeated-41: unanchored Aurifeuillean sector valuation obstruction

Research only, sess-20261208-2028-8c3e05. This uses the earlier [uniform no-5 sector theorem](../aurifeuillean-forests/README.md) and [binary/41 forest split](../forest-valuation-split/README.md), under the repeated-41 H2 hypotheses and the existing divisor class and lower bound. It does not prove the registered uniform upper bound.

Let a=2u, u odd, and K={3,5,7,13,127,163,1303,3301,3361,8191}. Put E(K)=product (p+1)/p over K. For each distinct prime r dividing u, r>=1523 and r=1 or 3 mod 8. Let m=(r-1)/2, t=2^m. The two coprime Aurifeuillean factors F_±=2t²±2t+1 of 4^r+1 give disjoint descendant forests U_± after the unique factor of 5 is removed. Write h=1 or 5 for the factor removed, V for the sum of v41(p+1), B for the sum of v2(p+1), and E_U for the ordinary Euler factors of the forest. The exact forest cancellation gives

    R = h * 2^(B-r) * 41^V = C * E_U,
    C = 1 ± 2^(-m) + 2^(-2m-1).

Suppose a sector is unanchored, i.e. its forest does not meet K. Then E_U E(K)<2 by the original Euler balance (both exceptional factors strictly exceed one). Since m>=761, C>1-2^-761 and C<1+2^-760; E_U>1. The exact rational comparison 2(1+2^-760)<(100006/100000) E(K) yields the very narrow interval

    1-2^-761 < R < 100006/100000.

## Exact arithmetic exclusion

For h=1 the prior uniform no-5 theorem already excludes V=0, including the case of the smaller factor. For h=5, V=0 is included in the new computation. In every other case z=h*41^V is odd and exceeds 1, so with p=2^floor(log2 z), the adjacent dyadic shifts z/p>1 and z/(2p)<1 are the only possible shifts in the interval, which lies strictly between 1/2 and 2. For all 50,000 exponents V=1..50,000 at h=1 and 50,001 exponents V=0..50,000 at h=5, the replay verifies

    100000(z-p) >= 6p,
    2^761(2p-z) >= 2p.

These exclude both adjacent shifts. Equivalently the same replay cross-multiplies the rational endpoints directly. Thus every unanchored sector contributes V>=50,001. The finite calculation uses exact integers; the two comparisons are algebraically equivalent, not independent implementations. This result does not assert a bound for valuations beyond the checked range.

## Counting unanchored sectors

For distinct prime divisors r,s of u the corresponding factors 4^r+1 and 4^s+1 share precisely 5. After stripping 5, all 2 omega(u) forests are pairwise disjoint by supplier uniqueness. No such forest can contain 5 or 3. The remaining known primes form four connected components under the known supplier edges:
{7,13,127,3301}, {163,1303}, {3361}, {8191}.
Every component lies wholly in a single descendant forest if any vertex is there. Therefore at most four selected sectors meet K; at least max(0,2 omega(u)-4) are unanchored.

Let D be the entire binary forest's 41-adic valuation. Add disjoint sector valuations and combine with the earlier bounds:

    D >= max(674, 5 omega(u), 50001 * max(0,2 omega(u)-4)).

The split identity gives 2^b/41^D>1 with b=1+B_T, and a=B_S+B_T>=b+2 because 3 and 5 belong to S and contribute three binary units. Hence a>=bit_length(41^D)+2, rounded up to 2 modulo 4. In particular if u has three distinct prime divisors then D>=100002 and a>=535770; if four then D>=200004 and a>=1071534.

This is a conditional necessary restriction on the factorization of the half-exponent. It is not a uniform upper bound and does not close H2. Neither the new application nor the new finite comparisons have been checked in Lean. The existing H1 stock and partial H2 integration jobs remain separate. Exact Python replay, stdout and receipt accompany this note.
