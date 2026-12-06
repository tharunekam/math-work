# Generation 9: a prime-product lower bound for a progression obstruction

Written theorem with an independently implemented exact arithmetic audit, not a Lean proof of the full conjecture.

**Theorem.** Let M be a fixed positive modulus and fix a compatible target parity (adjoin 2 to M if necessary). Write R_odd(M) for the product of the distinct odd primes dividing M. If R_odd(M) <= 2^93 on the odd-target branch, or R_odd(M) <= 2^162 on the even-target branch, every residue class of that parity has infinitely many represented members. Consequently any fixed progression with only finitely many represented integers has odd radical strictly greater than the corresponding bound. For odd M the even refinement suffices, so the threshold is 2^162. These are stronger product lower bounds than those obtained from the generation-7 distinct-count bounds alone (the products of the first 19 and 28 odd primes have binary logarithms about 87.85 and 146.65, respectively).

In fact a fixed positive relative proportion of the progression's members in each sufficiently high dyadic interval have at least c_M log log X distinct prime summands, by the existing second-moment argument. The constants depend on the fixed progression. No individual exception is ruled out by this density statement.

## Mixed parity condition

The [two-odd-coordinate support theorem](../../TWO-ODD-COORDINATES.md) and [singleton support theorem](../../SINGLE-COORDINATE.md) yield a necessary condition for a progression containing only finitely many represented members. For any positive Fibonacci index i, let H(i) count distinct odd prime divisors p of M with F_i = R mod p.

If F_i has opposite value parity to R, H(i) must be at least 3: otherwise an even Catalan can be supported on exactly the zero, one or two hit odd coordinates, and leave a coprime odd-prime residue. This is the argument in generation 7. If F_i has the same value parity as R, H(i) must be at least 1: when H(i)=0 the singleton construction at 2 gives an odd Catalan divisible by every odd prime factor of M. In either forbidden case Dirichlet's theorem gives infinitely many represented members. The parity of F_i is determined by i mod 3, and positive allowed indices can be taken in any full periodic class.

Take B=2520, and distribute nonnegative integer weights w_j of total W over the index classes modulo B, uniformly lifting to the common multiple of B and all pair periods modulo the prime factors of M. Let A be the proportion of total weight on indices of opposite Fibonacci value parity. The necessary weighted expectation of H is at least T=1+2A. This includes the earlier opposite-parity-only method when A=1.

## The exact cost inequality

For an odd prime p, let y_p bound the weighted probability of F_i=R mod p for any R. For a fixed rational lambda>0 define c(p)=floor(log2(p^100))/100, computed by integer bit length alone, so c(p)<=log2(p). The elementary inequality

    y_p <= lambda*c(p) + max(0,y_p-lambda*c(p))

gives an upper bound on E[H] for an odd radical <= 2^b:

    E[H] <= lambda*b + sum over all odd primes of max(0,y_p-lambda*c(p)).

It suffices to certify the sum of positive excesses, including primes of any size. No logarithmic approximation is used in the exact audit.

For P the least Fibonacci pair period and g=gcd(B,P), write m_r=sum_{j=r mod g} w_j. By CRT the probability of each index i mod P is g*m_(i mod g)/(P*W). For known p, direct modular iteration gives the maximum over Fibonacci-value buckets.

For p!=5, in the quadratic splitting field the two distinct roots alpha,beta of x^2-x-1 satisfy beta=-alpha^(-1); the order of alpha^2 is P/2 since the square of the Fibonacci transition has eigenvalues alpha^2,alpha^(-2), and P is even by determinant -1. Binet's formula, factored after multiplying by the two alpha-powers, implies two odd-index equal values have indices equal or opposite modulo P. Two even-index equal values have indices equal or summing to P/2 modulo P, the latter only for 4|P. Thus the sum of the maximal even projected pair mass and maximal odd projected pair mass, times g/(P*W), bounds y_p. Counting a projected self-pair twice is safe. This is the generation-7 bound U(P), now used for unrestricted index weights.

Let G_d=gcd(F_d,F_(d+1)-1). Divisibility by p is equivalent to the pair period dividing d. For d<=360, strip every power of every prime appearing in an earlier G, then trial divide by every prime <=200000. Remaining distinct prime divisors of the resulting cofactor n are all >200000 and number at most u with (200001)^u<=n. Include u copies of max(0,U(P)-lambda*c(200001)). This is conservative; no cofactor primality is assumed. The repeated-root prime 5 is found and evaluated exactly. There are 166 known odd primes and 241 overcounted remaining slots in the inventory.

For all P>360 the least possible odd prime with that period is >=P/2-1: in the split case P divides p-1, and in the nonsplit case Frobenius swaps alpha,beta so alpha^(p+1)=beta^(p+1)=-1 and P divides 2(p+1). The audit checks U(P)<=lambda*c(P/2-1) at every even P until the elementary bound 2B(max_even w+max_odd w)/(P W) is already below the increasing cost bound. This monotone condition covers every larger P, so the tail contributes zero. It is checked separately from the optimizer, which groups projected period types modulo 2B.

For b=93 on odd targets the exact T-E[H] margin is at least 6390095443746408013/659999999670000000000 >0. For b=162 on even targets the margin is at least 117043308370067913029594803/27183585008155075500000000000 >0. Thus the necessary condition fails at some allowed index. The support constructions and Dirichlet then prove the theorem. In the same-parity case the singleton-at-2 construction supplies t=2^k-1 along a fixed exponent progression, hence also logarithmically many t<=Y. In the opposite-parity case the already established support constructions give the same count. The [existing second-moment proof](../POSITIVE-PROPORTION.md) consequently applies unchanged after selecting that fixed Fibonacci residue: the value parity of the chosen Catalans is now fixed to the appropriate branch, rather than always even.

## Replay and limits

Run `python3 audit_product.py certificates.json.zlib.b64` with ordinary Python 3 (not -O). The compressed text contains the two integer weight vectors and rational dual coefficients. The audit uses fast doubling, an Eratosthenes sieve, direct modular state iteration, integer bit lengths and rational fractions; no optimizer or unproven primality is trusted. Its exact output is bound by the SHA-256 in RECEIPT.json. The optimizer used SciPy 1.17.0, NumPy 2.3.5 and SymPy 1.14.0. To reproduce the weight search run `python3 optimize_product.py 2520 360 200000 93 1` and `python3 optimize_product.py 2520 360 200000 162 0`. The certificate, not the solver status, is authoritative.

The mixed-parity distinct-count search with B=840 and B=2520 did not improve the generation-7 19/28 lower bounds; B=5040 odd also failed to supply a certificate, and the larger even run was interrupted. These are failed certificate searches, not proofs of optimality. A trial at 100 bits for odd targets did not supply a positive margin. This approach does not establish that no finite wheel exists, nor does it solve the universal prime-representation problem.

Preserve the prior [two-odd-coordinate argument](../../TWO-ODD-COORDINATES.md), [generation-7 weighted argument](../generation7/README.md), and their citations (Erdos–Graham–Ruzsa–Straus; Han Yu; Rob Burns; Lee) as the mathematical prerequisites.
