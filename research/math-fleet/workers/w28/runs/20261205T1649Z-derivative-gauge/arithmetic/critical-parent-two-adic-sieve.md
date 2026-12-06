# A two-adic sieve for the isolated critical prime at 3/4

Put H=Q² and fix a bounded offset interval I. In the quarter-smooth parent sum, a squarefree parent m has all prime factors at most B<Q, and the single additional prime lies in Q≤p≤5Q/4. Write R_m=φ(m)/m and V(H)=∏_{q≤H, prime}(1−1/q). Give (m,p) its normalized weight H V(H)/[φ(m)(p−1)] if Q²[R_m(1−1/p)−3/4] lies in I. The result is uniform in B<Q. It applies unchanged to a further restricted family of parents.

Let g=gcd(m,φ(m)), d=m/g, c=φ(m)/g, and k=4c−3d. For any prescribed positive thresholds G_k the total weight from g≥G_k satisfies

    ≪_I Q/(log Q)³  ∑_{k≥1} φ(k)/(k G_k).                       (1)

Only the k allowed in the selected family need be summed. A divergent right-hand side is uninformative. For any fixed finite set of k, the contribution with g≥G(Q) tends to zero if G(Q)(log Q)³/Q tends to infinity. This sharpens the previous all-rank upper estimate by one factor of log Q. The saving comes from a common power of 2 in the reduced numerator.

Indeed R_m−3/4=(3/4+pt/Q²)/(p−1) for t in I, hence is positive and comparable to 1/Q uniformly for Q sufficiently large. This forces 2,3∤m. Then d and g are odd, k is positive odd, gcd(k,d)=1, and k/(4d)=R_m−3/4 gives d comparable to kQ. The integer

    Δ=pk−4c=(p−1)k−3d,     t=Q² Δ/(4dp),

is odd, has magnitude O_I(k), and satisfies gcd(k,Δ)=gcd(k,3). For fixed k there are O_I(φ(k)) possible values of Δ. In fact, with h=gcd(k,3), writing Δ=hv leaves gcd(v,k/h)=1 and |v|≪_I k/h; each full period has φ(k/h)≤φ(k) possibilities. This includes k=1 and k=3.

Let r be the number of prime factors of m. Every prefix of its squarefree Euler product has reduced denominator dividing a squarefree number, so none equals 3/4. The sharp rational separation bound of W28, with (a,b)=(3,4), gives

    3 / [4(4^(2^r)−1)] ≤ |R_m−3/4| ≪_I 1/Q.

It follows, for all large Q, that 2^r≥log Q/(2 log 4). Let M be the largest power of 2 not exceeding log Q/(2 log 4); then M is comparable to log Q. All r primes dividing m are odd, so 2^r divides φ(m). Division by the odd g preserves the power of 2, whence M divides c for every possible parent. The identity pk−Δ=4c places p in the single class Δ k^(−1) modulo M. The class is reduced since k and Δ are odd. Brun–Titchmarsh with initial point Q, interval length Q/4+O(1), and modulus M bounds the number of such primes by

    ≪ Q/[φ(M) log(Q/M)] ≪ Q/(log Q)².

One may enlarge to all primes ≤2Q with the same bound to avoid endpoint conventions. For fixed p,k,Δ, the denominator d=((p−1)k−Δ)/3 and numerator c=(k+3d)/4 are uniquely prescribed. There is at most one squarefree m with that ratio: cancel the common primes of two Euler products. The largest remaining prime divides just one denominator and none of the remaining numerators, which rules out equality. Each candidate pair has weight O_I(1/[g k log Q]), using c comparable to kQ, Q≤p, and V(H)≪1/log Q. Summing over Δ and p proves (1).

For example in the integer-inverse sectors k=1,3 the same sieve only counts unit-right-bin primes p≡1 modulo M, since their only allowed offset is p=4c/k+1. These sectors contribute zero to the unit left bin by the independent exact divisor argument. Formula (1) does not estimate small g in those sectors or imply an asymptotic for the unrestricted derivative.

Dependencies: the prior paper and exact numerical receipts are in Git blob fef42ad7487588a411318f4badca5cee5f2a464d. The sharp separation proof is in research/math-fleet/workers/w28/runs/20261205T1649Z-derivative-gauge/sharp-rational-gap.md of tharunekam/math-work, on research/math-fleet/w28, and works for arbitrary ordered integer factors. For the progression bound see H. L. Montgomery and R. C. Vaughan, “The large sieve,” Mathematika 20 (1973), Theorem 2.
