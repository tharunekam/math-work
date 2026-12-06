# A smaller Fermat-passing cofactor restricts every odd witness

Let k>1 be odd and suppose N=k⁴+1=2M satisfies the base-three Fermat congruence. Let d=ord_N(3)>1. Factor M=AB by putting the full prime power of q in A if e(q)=ord_q(3)<d and in B if e(q)=d. Either factor is allowed to be empty initially. For each prime in B we have q≡1 modulo d. Consequently B≡1 modulo d and d divides 2A−1, since d divides 2AB−1=k⁴. This forces A>1. Also 2A divides N, so ord_{2A}(3) divides d. In particular **2A itself passes the base-three Fermat test**. This argument allows arbitrarily many primes at the full order d.

If every proper local order e(q)<d is at most 200, the complete 200-order subset search applies to 2A. It found no nonempty Fermat-passing product. This proves the unrestricted necessary condition that every odd witness has an odd prime divisor q for which **200 < ord_q(3) < ord_N(3)**.

If every proper local order is at most 220, the corresponding search leaves exactly one value of 2A. Hence

    A = 2287514859509858328944118787173175611673
      = 102673 · 8233 · 131713 · 20545698698839917414079969.

The local orders of these four primes are 31, 49, 49 and 217, so ord_{2A}(3)=1519. Thus 1519 divides d and d divides 2A−1. The integer 2A−1 is not a fourth power, so B must be greater than one. Its prime powers all have local order d. There are exactly 64 possible d from these divisibility tests, with no bound on k, on d, or on the number of primes at d assumed in advance. The full factorization of 2A−1 is 5 · 7³ · 17 · 31 · 191 · 70841408467273 · 374109404230474403. The last two prime factors and every smaller input are verified by a recursive Lucas certificate using complete factorizations of p−1. The terminal primality certificates for the four factors of A are also supplied by the underlying order-700 tables. Run `node verify-proper-orders.js`. The 64 values are necessary candidates and the registered existential proposition remains open.
