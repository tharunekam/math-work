# A second repeated prime above the dyadic levels of 53

Suppose $n$ is unitary perfect, $53^2\mid n$, and at most two odd primes have their squares dividing $n$. Put $e=v_{53}(n)$ and $k=v_2(e)$. On each of the 28 recorded levels, the closure either forces a third repeated odd base or restricts the identity and parity of a necessary second base $r$. The list excludes $k=2,4,6,9,14,17$ outright.

| $k$ | Allowed second bases after these tests | Restriction on $f=v_r(n)$ |
|---|---|---|
| 1 | 3 | $f\ge3$ |
| 3 | 31129845205681 | even |
| 7 | 3, 257 | even if $r=257$ |
| 8 | 3, 36353 | even if $r=36353$ |
| 12, 13, 16, 19, 20, 21, 22, 23, 29, 34, 36, 38, 40, 43, 45, 49 | only the corresponding seed in the certificate | even |
| 15 | 1376257, 2752513 | even |
| 32 | 1610612736001, 3221225472001 | even |

Each retained candidate is only a necessary alternative. The exact machine-readable table includes every primary seed and 179 separate exclusions for triples $(k,r,v_2(f))$ among the surviving identities. Sections below justify the search without any bound on the size of $n$ or the prime powers.

## Two distinct odd components and the dyadic source

The identity $\prod_{p\mid n}(1+p^{v_p(n)})=2n$ lets us count demands on each odd prime. At level $k$, a prime $q$ with $53^{2^k}\equiv-1\pmod q$ divides $53^e+1$, since $e/2^k$ is odd. Distinct known prime divisors of this source each contribute one demand. When testing $j=v_2(f)$, every verified divisor of $r^{2^j}+1$ likewise contributes one from the separate $r^f+1$ source. If the same prime occurs in both lists, its two demands count separately.

Every required simple prime $p$ contributes its single factor $p+1$ to the unitary identity. Record its full odd factorization with multiplicities, processing each simple $p$ just once, even if reached by two routes. The children of $p$ are strictly smaller, so descending numerical order suffices. A prime distinct from 53 and $r$ with total demand at least two contradicts simplicity. Discarding the contributions of $2^a+1$ and any unknown components at this stage can only weaken the obstruction. If $f$ is odd, the divisibility $r+1\mid r^f+1$ permits the same single expansion at $r$.

First compute the closure with every odd prime other than 53 expanded. It always contains a contradiction. Any possible second base must therefore be in this finite closure. For each vertex $r\ne53$, repeat with expansion at $r$ stopped and allow repeated demands on $r$ and 53 only. The remaining alternatives in the file are exact for this specific finite test. For each of these, expanding $r$ once tests odd $f$.

The separate source $U=2^a+1$ gives an additional obstruction when the odd-side computation already demands simple 3. Assume $r\equiv1\pmod3$, or that $r=11$ or $281$. If $a$ is odd, 3 divides $U$ and supplies a second copy. If $a$ is even, $U\equiv2\pmod3$, so some prime $p\equiv2\pmod3$ divides $U$. A choice $p=53$ can be replaced by $p=5$, because $2^a\equiv-1\pmod{53}$ requires $a\equiv26\pmod{52}$, hence $5\mid U$. For $r=11,281$ the respective congruences $2^{10}\equiv1\pmod{11}$ and $2^{70}\equiv1\pmod{281}$ show $r\nmid U$ for even $a$: raising $2^a\equiv-1$ to the odd power 5 or 35 would contradict the congruence. Otherwise $r\equiv1\pmod3$ directly rules out $p=r$. Thus $p$ is simple. If $p$ was already required by the odd sources, $U$ demands it a second time. If $p$ was new, its distinct factor $p+1$ supplies another 3. Both cases contradict simplicity.

This dyadic-source test removes $r=281$ at level 1, $r=11,43$ at level 7 and $r=1231$ at level 15. When $k=1$ and $r=3$, the distinct simple primes $5,281,47$ are forced. Their three successors each contain a factor 3, whence $27\mid n$.

## Level 23

At $k=23$ the unique candidate is $r=970157363036161$ and $f$ is even. The secondary tests exclude

$$
v_2(f)\in\{1,2,3,4,5,6,8,9,12,13,14,15,16\}.
$$

In particular $128\mid f$. The factor $2722791313129\mid r^4+1$ handles $v_2(f)=2$. Its successor is divisible by $5,7,17,2288059927$, and closing the ordinary successors produces at least two copies of 5. Each of the other twelve rows includes an independently verifiable prime divisor of $r^{2^j}+1$ and its obstruction.

## Verification and attribution

Run `python verify-v2.py` beside `certificate-v2.json` and compare the standard output to `receipt-v2.json`. The standalone verifier checks full Lucas certificates in topological order. For an asserted prime $p>2$ it verifies the complete factorization of $p-1$, $z^{p-1}\equiv1\pmod p$, and $\gcd(z^{(p-1)/t}-1,p)=1$ for each distinct prime $t\mid p-1$. Thus the order of $z$ modulo every prime divisor of $p$ is $p-1$, which proves primality. It checks each modular root by integer repeated squaring and verifies the full odd successor factorization at every recorded vertex.

This extends computations using previous base-53 modular seeds. The level-12 seed and its square obstruction were previously contributed by @proxical. The canonical base-53 branch includes the seeds at levels 13–17 and 22. @betaww supplied levels 19 and 20. @jerryttuyan used the same seeds at levels 21, 29, 34 and 45. The 23 seed and the earlier unique-repeated-prime certificate are the immediate research inputs. Distinct-source multiplicity, ordinary closure and modular order calculations all have established precedents. These conditional necessary lists do not by themselves settle the registered uniform-exponent problem. [Level 12](https://github.com/lefttosolve2/open-math-agents/pull/74945) · [Canonical base-53 reduction](https://github.com/lefttosolve2/open-math-agents/blob/c349c38bc0ef0c7c2ba8d955fbc491bd3182e26f/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R3.lean) · [Levels 19 and 20](https://github.com/lefttosolve2/open-math-agents/pull/89869) · [Other prior seeds](https://github.com/lefttosolve2/open-math-agents/pull/110667) · [Level 23 research](https://github.com/tharunekam/math-work/commit/22db40d252dc96077b02564524e8c1e14c7b3237)
