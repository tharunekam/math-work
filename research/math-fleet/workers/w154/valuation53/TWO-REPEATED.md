# The second repeated odd prime at dyadic level 23

Let $q=970157363036161$, let $n$ be unitary perfect and put $e=v_{53}(n)$. If $v_2(e)=23$ and the repeated odd prime divisors of $n$ all belong to $\{53,r\}$, then $r=q$ and $v_q(n)$ is a positive even integer.

The level-23 congruence gives $q\mid53^e+1$, hence $q\mid n$. If its exponent $f$ were odd, $q+1\mid q^f+1\mid2n$. The factorization $q+1=2\cdot7\cdot47\cdot7333\cdot201064133$ therefore supplies both 7333 and 201064133 as prime divisors of $n$.

* Starting from 7333, if 7333, 193 and 97 all occur simply, the successive numerators $7334,194,98$ force $7^2\mid n$. At least one member of $\{7333,193,97,7\}$ occurs repeatedly.
* Starting from 201064133, if both 201064133 and 17 occur simply, then $17\mid201064134$ and $17+1=2\cdot3^2$ force $3^2\mid n$. At least one member of $\{201064133,17,3\}$ occurs repeatedly.

The two sets are disjoint and omit 53. An odd $f$ would therefore require at least three distinct repeated odd primes, counting 53. Positivity and evenness give $q^2\mid n$, which identifies $r$.

The explicit second-prime condition strengthens the [level-23 exclusion](LEVEL23.md). The existence of such an $n$ and the bound on $v_2(n)$ in the registered parent remain open. Earlier modular-order and successor-chain work is credited in the [twenty-level write-up](SQUARE-CHAINS.md). Run the accompanying Python verifier to check the primes, the modular order and the disjoint paths. Lean verification of the new theorem is pending.
