# Two-sided order certificates for genuine Fibonacci representations

For each supplied prime-root candidate m this replay constructs the original Fibonacci sequence, all possible odd shifts u=F_i+F_j², all absolute nonzero differences on both Fibonacci axes, and all common residuals across h=3,11,27. Verified proper divisors and failing strong probable-prime congruences cover all required composite residuals. The formula for the remaining zero displacement is m². Each displayed positive witness gives an original equality m²+h=p+F_i+F_j². The finite witness collection uses distinct p, i and j across all three inputs.

## Primality with a partially factored predecessor or successor

Order certificates are checked in dependency order, starting with exact trial division. For a predecessor certificate let F divide n−1, with its full displayed factorization proved. For each prime q dividing F a base has (n−1)-st power 1 while its power (n−1)/q differs from 1 modulo every prime divisor of n, by a gcd test. Hence F divides ℓ−1 for each prime ℓ dividing n. The condition F²>n proves primality.

For a successor certificate use a *single* trace T for all q. Suppose n is odd, gcd(n,T²−4)=1 and F divides n+1. In the quadratic algebra with z²=Tz−1 the element z has norm 1. Verify z^(n+1)=1. For each distinct prime q|F compute z^((n+1)/q)=a+bz and check gcd(n,a−1,b)=1. At every prime ℓ|n this last test gives a nonidentity element of the algebra over the field of ℓ elements. Thus the order of z contains the full q-part of n+1 for every certified q. Over that field the quadratic is separable and either splits or is irreducible. In the split case the norm-one elements form a group of order ℓ−1; in the field case their group has order ℓ+1. In either case F≤ℓ+1. The check (F−1)²>n forces every prime divisor greater than √n, proving n prime. A Jacobi symbol is used to find promising traces; the independent verifier needs only separability and the displayed identities.

The verifier performs general binary powering of arbitrary quadratic-algebra elements, separately from the searcher's specialized left-to-right recurrence. Exit zero on an emitted receipt means the finite positive and negative mathematical certificates replayed. Native Lean verification and upstream status are separately tracked.

To replay a two-sided JSON packet, run `node verify-two-sided.cjs packet.json` in this directory. The packet includes the original Proth root, rejection witnesses, all positive equations and their primality dependency graph.
