# Two original inputs reject every ordinary Fibonacci index below 44

The exact upstream parity rules and index lower bounds are used. For the 78-digit input below the least ordinary index is exactly 44. Its winning squared index is 50 and its prime summand has a complete independently replayed recursive certificate.

```
n = 153890785383790923831110635019927925892112655567638002234354832598218086206257
p = 153890785383790923831110635019927925892112655567638002234196418430247710346899
n = p + F_44 + F_50²
```

There are 3,444 earlier eligible positive odd residuals exceeding two. Of these 3,307 have a supplied proper divisor and 137 fail Fermat’s congruence with a specified base. The first square index whose square reaches n is 187, so this finite list covers all earlier possible representations. The winning p is odd, both indices exceed one and F_44 is odd.

For 47996238496254253721858347293221335345021379475185141587281257 all 2,772 earlier residuals are likewise proved composite (2,648 divisors and 124 Fermat failures). Index 44 and squared index 95 give residual 47996238496254253721857327101856663269864828930667779004863499. A second complete recursive certificate proves this residual prime. Its least ordinary index is therefore exactly 44 as well.

Both examples were found by appending prime congruences to the existing thirteen-prime class, targeting small ordinary indices. Base-two probable primality in the exploratory search only nominates examples. The complete lower certificate recreates every earlier residual with integer arithmetic. A supplied Fermat witness with a^(r−1) not congruent to 1 modulo r rules out the prime r, exactly.

## Independent primality proof

For an n−1 node, take the listed distinct certified primes q dividing n−1 and their product F. Check F²>n, a^(n−1)=1 mod n, and gcd(a^((n−1)/q)−1,n)=1 for every q. At every prime divisor r of n the multiplicative order of a is divisible by F. Hence r≥F+1>√n, proving n prime.

For an n+1 node, use u satisfying u²−a·u+1=0 modulo n, with gcd(a²−4,n)=1. Check u^(n+1)=1 and gcd(Norm(u^((n+1)/q)−1),n)=1 for every listed q. For each prime divisor r of n, the polynomial is separable. In the split algebra u belongs to a norm-one group of order r−1, and in the quadratic field the norm-one group has order r+1. The order of u is divisible by F, so r≥F−1. The node verifies (F−1)²>n. All arguments terminate in explicit trial division of the listed small primes. The [replay](verify-least44.mjs) checks all modular products, congruences, gcds, threshold inequalities and the exact witness identities. The stock PARI rerun and any pinned Lean verdict are tracked separately. The full pointwise conjecture is open.
