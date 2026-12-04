# An exact finite verification window in 192 divisor classes

Let W=360360=2³·3²·5·7·11·13. For a positive upper bound X and each divisor g of W define

    D_X(g) = max { τ(m) : 1 ≤ m ≤ X and gcd(m,W)=g },

with maximum zero for an empty class. When W divides n and 1≤k<n≤X, gcd(n−k,W)=gcd(k,W). Consequently **every failing shift** belongs to the computable set

    K_X = { k≥1 : k+2 < D_X(gcd(k,W)) }.

For a particular n in the stated range it suffices to test k∈K_X with k<n. Every other budget follows from the exact maximum for its gcd class. This is independent of the earlier scans of candidate endpoints and applies to all positive multiples of W up to X.

| X | Maximum τ up to X | Number of shifts in K_X | Largest element of K_X |
|---|---:|---:|---:|
| 10²⁴ | 1,290,240 | 83,000 | 1,081,080 |
| 2·10²⁴ | 1,474,560 | 93,764 | 1,441,440 |

The last column is also the *exact largest possible actual failing offset* among positive multiples of W up to the indicated X. At the first bound take m=985496152350226952635200 and n=m+1081080=985496152350226953716280. The factorization of m has exponents (6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1) on the first 16 primes, from 2 through 53, and τ(m)=1,290,240. Both m and k=3W are multiples of W and n≤10²⁴. At the second bound take m'=2m and n'=m'+1441440=1970992304700453906711840. Then k'=4W, τ(m')=1,474,560, and n'≤2·10²⁴. These specific endpoints exhibit failures far along the shift range. There may be other failing shifts at those endpoints. No assertion is made that every individual shift in K_X can be realized.

## Why the maximum can be enumerated exactly

Write e_p=v_p(W) for each of its six primes and v_p(g)=r_p≤e_p. If r_p<e_p then the exponent of p in m is exactly r_p. Remove all these fixed powers, multiplying the divisor count by their factors r_p+1 and excluding those primes from the remaining search. When r_p=e_p, the exponent must instead be at least e_p. The required primes are now precisely the initial segment of the allowed primes through 13. Their required lower exponents, in increasing order of prime, are nonincreasing, since the full prescribed sequence is 3,2,1,1,1,1.

For any residual exponent multiset, place its positive exponents in nonincreasing order on the smallest available primes. Moving an exponent to a smaller unused prime, or swapping exponents e<f on primes p<q, never increases the represented number, since p^f q^e≤p^e q^f. The divisor count is preserved. If there are j required primes up to a particular prime p, the original multiset contained at least j exponents at least e_p. The reordered j-th exponent therefore still meets that lower bound. Thus every feasible m has a representative in the same gcd class, of the same divisor count and at most its size, of this canonical form.

Conversely every enumerated canonical form meeting those lower bounds and the bound X is feasible. Depth-first enumeration of all positive nonincreasing exponent lists now returns the exact maximum and a least attaining integer for each class. The search tree is finite: a new exponent cannot exceed the preceding exponent, and the represented product at least doubles at each new prime. The program constructs enough allowed primes that their full product already exceeds X, ensuring that its table cannot stop a possible branch. Across the two large bounds it visits 4,229,033 and 4,540,542 nodes respectively.

The reference replay uses only Python's standard library. From the repository path containing these files run `python3 exact_window.py 1000000000000000000000000 2000000000000000000000000`. It first compares all class maxima and least attaining integers with a direct sieve through 100,000, including three empty classes. The full JSON lists all 192 maxima, least attaining integers, and node counts for each production bound. The result is exact ordinary computation. A Lean certificate for the complete 192-class enumeration has not been produced. These bounds reduce the work for candidate verification and do not decide whether any such candidate exists. A global proof would still have to find and certify one good endpoint or exclude the unbounded domain.
