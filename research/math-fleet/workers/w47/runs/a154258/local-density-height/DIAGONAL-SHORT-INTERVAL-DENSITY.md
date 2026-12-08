# Frequencies of prime representations on a prescribed Fibonacci diagonal

Fix a locally admissible class a modulo even M and a diagonal lattice t≡t0 (mod L), s=2t+c from DIAGONAL-PRIME-CLUSTERS.md. Write H_t=F_(2t+c)+F_t², and fix 0<ε<5/12. Uniformly for X^(7/12+ε)≤Y≤X, select any nonempty set T of k lattice positions with H_t≤X/4. Define V(n) to count primes n−H_t for t∈T for integers n≡a (mod M) in [X,X+Y]. Let λ=k/log X. The constants below may depend on the fixed progression, diagonal and ε.

* The number of inputs occupied by this arbitrarily prescribed diagonal sample is bounded above and below by positive constants times Yλ. In particular any sample of order log X gives positive relative density in every such short interval.
* For k=o(log X), uniformly in the sample, the count of inputs with exactly one selected prime representation and the count with at least one are each asymptotic to Yk/(φ(M)log X). More quantitatively, for each fixed r≥2, both counts differ from the first moment by O_r(Y λ^(2−2/r)). An input may have additional representations outside T.
* On the same scale there are ≫Yλ occupied inputs *all* of whose eligible representations (including off the diagonal) have max(s,t)>c₁√k, for a sufficiently small positive constant c₁. In particular dense samples give the square-root logarithmic height lower bound simultaneously in every interval. 
* For the odd target parity one may use the actual lattice c=0, t≡2 (mod 6); for even targets use c=1, t≡3 (mod 6). These entire progressions are admissible. For the former, exceptional primes 2,3,5 have shift images {0},{0,1},{0,3,4}; for the latter 2,3,5,11 have images {1},{0,2},{2,3,4},{2,3,4,6,9}. Each image follows by complete Fibonacci periods 3,8,20,10; see diagonal-arithmetic-receipt.json.

## Short-interval prime inputs

At each position summation over n gives (1+o(1))Y/(φ(M)log X), uniformly in the shift: n−H lies between 3X/4 and 2X and belongs to the same reduced residue modulo M. Apply N. M. Timofeev, *Distribution in the mean of arithmetic functions in short intervals in progressions*, Math. USSR-Izv. 30 (1988), 315–335, Theorem 1, in particular the maximum over starting points and the fixed modulus. Partial summation removes the von Mangoldt weight and prime powers contribute O(√X log² X), which is negligible here. The first moment is consequently (1+o(1))Yk/(φ(M)log X). For two distinct shifts the uniform upper-bound sieve gives
\[
 \#\{n\in[X,X+Y]: n-H_i,\ n-H_j \text{ prime}\}
 \ll_\epsilon {Y\over(\log X)^2} W(|H_i-H_j|),\quad
 W(u)=\prod_{p|u}(1+1/p).
\]
To see uniformity use the dimension-two upper-bound sieve in an interval of length Y: modulo squarefree d the root classes have exact count product of ν(p), with ν(p)=1 if p divides the difference and 2 otherwise, and individual-class remainder at most 1. Take sieve level a fixed small power of Y. The standard dimension-two upper bound (the fundamental lemma with fixed sufficiently large level-to-sieving ratio) gives the local product times Y, plus a power-saving interval remainder since the sum through the level of 2^ω(d)≪D log D. The dimension upper bound is uniform since ν(p)≤2 and the prime 2 is dealt with separately. Each prime in question exceeds the sieving limit. At odd primes dividing the difference the correction factor (p−1)/(p−2) differs from 1+1/p by a product bounded absolutely. Finally log Y is comparable to log X. The same one-dimensional sieve gives O(Y/log X) per fixed shift in the height exclusion when that shift is small.

## Factorization and mean values

Put B_j=F_j+L_(j+c), with Lucas numbers L_j. For u>t of the same parity,
\[
 H_u-H_t=F_{u-t}B_{u+t}.
\]
Indeed in the trace proof in DIAGONAL-PRIME-CLUSTERS.md set K=1+√5α^c. The parity terms cancel, and α^(2u)−α^(2t)=α^(u+t)√5 F_(u−t). Taking the trace of √5Kα^(u+t) gives 5B_(u+t). Direct arbitrary-precision integer replay of 584,910 differences accompanies the derivation.

Both F_j (j≥1) and B_j (j≥1) obey the Fibonacci recurrence and are positive. For any fixed r≥1, each such sequence U has
\[
 \sum_{1\le j\le J} W(U_j)^r\ll_{r,U} J .
\]
Here is a proof including the incomplete-period issue for the translated sequence B. Remove the finitely many primes dividing gcd(U_0,U_1) at a uniform multiplicative cost. For every other prime p, consecutive values cannot both vanish. If p divides U_j and U_(j+h), the recurrence U_(j+h)=F_h U_(j+1)+F_(h−1)U_j gives p|F_h. Thus the indices with d|U_j, for a squarefree good d, occupy at most one residue class modulo the Fibonacci rank z(d), by strong divisibility. Write W(U)^r as a sum over squarefree divisors with coefficient w(d)=product((1+1/p)^r−1). The product of primes of rank at most T divides the product of F_1 through F_floor(T), so its logarithm is O(T²). Splitting primes at T³ and applying Mertens gives product_(z(p)≤T)(1+1/p)≪log(2T). Consequently sum_(z(d)≤T) w(d)≪_r(log(2T))^r and sum_d w(d)/z(d) converges by dyadic splitting. Among indices ≤J the count for d is at most J/z(d)+1. The extra 1 only involves d made from primes dividing U_1⋯U_J, whose logarithm is O_U(J²); their entire w(d)-sum is O_(r,U)((log(2J))^r) by the same product bound, hence O_(r,U)(J). This proves the mean value.

All available indices are O_c(log X); call that bound J. The map (u,t)↦(u−t,u+t) for u>t is injective. Thus the sum of W(|H_u−H_t|)^r over all available pairs is O_r(J²) using the product of the two one-dimensional means. Restriction to k arbitrary positions and Hölder now give O_r(k^(2−2/r) J^(2/r)) for the first power. The pair sieve bounds the second factorial moment by O_r(Y λ^(2−2/r)).

## Extraction and height

We have λ≪1. Cauchy–Schwarz with r=2 bounds the number of occupied inputs below by a constant times Yλ. The first moment bounds it from above. The nonnegative difference between that first moment and either occupied count or singleton count is at most the ordered second factorial moment (termwise), proving the uniform asymptotic with any r>2 when λ→0. For the height refinement, there are at most c₁²k pairs with both indices ≤c₁√k. Every associated shift is X^o(1); its contributing primes in the interval number O(Y/log X). Discarding all such inputs costs O(c₁²Yλ). Choosing c₁ small proves the simultaneous assertion. All quantifiers here concern the original integer problem with eligible indices. No statement that every input has a witness follows from these estimates.
