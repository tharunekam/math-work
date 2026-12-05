# Sharper gcd extraction: independence at the matching threshold

This sharpens INDEPENDENT.md: its squared difference-product condition is unnecessary. The result below has the smaller matching threshold, is constructive without prime factorization, and uses only Euclidean gcd and unique factorization.

Let a_i be m distinct nonnegative shifts, r_i=n-a_i>=2, and D_i=product_{j!=i}|a_i-a_j|. Empty products are 1. Assume r_i>D_i for each i. Define

    u_i = r_i / gcd(r_i,D_i).

Because r_j is congruent to a_i-a_j modulo r_i, reducing the products modulo r_i shows

    gcd(r_i,D_i) = gcd(r_i,product_{j!=i}r_j).

Thus every u_i is an integer >1. If a prime p divides u_i then, writing v_i=v_p(r_i), unique factorization gives v_i>sum_{j!=i}v_j. Consequently the u_i are pairwise coprime; each prime of u_i occurs in r_i to strictly greater valuation than the TOTAL valuation in all other r_j. This is stronger than just a strict maximal valuation.

Choose a prime p_i dividing u_i. The p_i are distinct. If product_i r_i^(z_i)=1 with integer z_i not all zero, choose k maximizing |z_k|. Taking the p_k valuation gives

    |z_k| v_{p_k}(r_k)
      = |sum_{j!=k} z_j v_{p_k}(r_j)|
      <= |z_k| sum_{j!=k} v_{p_k}(r_j)
      < |z_k| v_{p_k}(r_k),

a contradiction. Hence all m residuals are multiplicatively independent. This also gives an explicit gcd-only certificate of nonzero rank and pairwise coprime nontrivial divisors, without factoring any large residual. It says nothing about the primality of the residuals themselves.

For the two parity-compatible Fibonacci grids in INDEPENDENT.md, take h>=1, m=h^2 and A=2^(9h). The previously proved distinctness and shift bound give D_i<=A^(m-1), with strict inequality for m>1. If n>=A^m=2^(9h^3) all positive odd residuals satisfy r_i>D_i. Therefore **every** n>=2^(9h^3) has h^2 multiplicatively independent admissible odd residuals and h^2 pairwise coprime nontrivial divisors of them. In particular h=floor(cuberoot(log_2(n)/9)) gives an unbounded pointwise rank bound, not a progression statement. The exact threshold is T=1+max_i(a_i+D_i), with the parity of the input enforced separately.

From the existing exact 32-grid audit, the two h=6 threshold bit lengths are 1194 (even inputs) and 1173 (odd inputs). Hence for every n>=2^1194, the family already contains 36 multiplicatively independent eligible positive odd residuals, with pairwise coprime nontrivial divisors. The stronger rank bound thus starts at the threshold previously stated only for distinct-prime matching.

Independent direct factorization and gcd replay at the smaller h=2 thresholds:
- even n=94659858; shifts leave [94659247,94659223,94657273,94657249]. The gcd-extracted factors equal these four residuals. Valuation rank 4.
- odd n=36425943; shifts leave [36425565,36425541,36424345,36424321]. The gcd-extracted factors are [2428371,12141847,7284869,36424321]. Their pairwise gcds are all 1, and the valuation matrix has rank 4.

The pinned isolated checker https://github.com/tharunekam/math-work/actions/runs/47531772219 was requested for Dominance.lean (source commit f360f732d1c3bf380d93a0ee02ec2340d0051d6b, workflow commit 834f3247b4782f7c7cc5460f357fd060bd439ef9); it is queued, and concerns the earlier factor-bucket helper, not kernel certification of this sharpened theorem. The current result is an elementary mathematical derivation plus exact arithmetic replay, and the root remains open.
