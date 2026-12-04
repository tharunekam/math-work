# Independent coverage audit of the fixed-index enumeration

I reviewed the complete 5,913-byte Python source with SHA-256 3dfec1cd38c4aef42854579cdf8c106dc6bfd4baa6124cec3eb4a88fcf3b5a2f. I found no missing search branch. This audit applies to positive fixed support counts and odd integers $k>1$, with Python assertions enabled. [Reviewed program](../root-k3/complete.py)

## State invariants

An admissible $n$ obeys $n\equiv1\pmod k$, has every prime divisor $p>k$, and satisfies $\gcd(n,\sigma(n))=1$. Its unique odd exponent is $1\bmod4$ and lies at a prime $q\equiv1\bmod4$ that is a square modulo $k$. These statements are proved from the equation in the companion note. Thus the residue, Euler-exponent and gcd filters discard no solution. The terminal requirement of a distinguished prime is necessary. [Derivations](structural-results.md)

At a node, $a$ is the product of settled full prime powers, $S=\sigma(a)$, and the unresolved primes $p$ have unknown powers $x_p=p^{e_p}$ satisfying their recorded lower bounds. All declared primes are distinct, and subsequently discovered primes must exceed the last prime declared. Let $h$ be the number of primes still to discover and define

$$K=kS,\quad L=(k+1)a,\quad V=\prod_{p\in U}p,\quad W=\prod_{p\in U}(p-1),\quad g=KV-LW.$$

Every proper subproduct $t$ of full prime powers has $k\sigma(t)<(k+1)t$. In fact, write $n=tb$ with $\gcd(t,b)=1$ and $b>1$. If $k\sigma(t)\ge(k+1)t$, then

$$k\sigma(n)-(k+1)n=b[k\sigma(t)-(k+1)t]+k\sigma(t)[\sigma(b)-b]\ge k,$$

contradicting the required value $k-1$. This proves the strict deficiency prune at every nonterminal node. Both $a$ and $V$ divide $n$, while $S$ divides $\sigma(n)$, justifying the two gcd prunes.

If $U$ is empty, $g=K-L<0$ at every surviving nonterminal node. If $U$ is nonempty then $KV$ is divisible by at most one power of 2, whereas $LW$ is divisible by at least $2^{1+|U|}$. Indeed, at most one settled exponent is odd, and if present its divisor sum has 2-adic valuation 1. This also proves $g\ne0$ for surviving states without first presuming an actual completion.

## Every transition covers the required next choice

**Negative $g$.** For $h=0$, replacing each finite unresolved ratio $\sigma(p^e)/p^e$ by $p/(p-1)$ gives an upper bound $KV/W<L$, whereas a solution needs a ratio exceeding $L$. For $h>0$, let $q$ be the smallest undiscovered prime. The same saturation argument gives

$$KV>LW(1-1/q)^h\ge LW(1-h/q).$$

The strict inequality uses the positive excess of a solution over $L$. Therefore $q(-g)<hLW$. The inclusive upper bound $\lfloor(hLW-1)/(-g)\rfloor$ is exact for this necessary strict inequality. The segmented sieve tries every prime from one above the last declared prime through that bound.

**One undiscovered prime and no unresolved prime.** Here $n=a q^e$, and reducing the equation modulo $q$ gives $q\mid K-k+1$, since $\sigma(q^e)\equiv1\bmod q$. This positive integer equals 1 at the empty base, legitimately yielding no candidates. Every certified prime factor above the last declared prime receives its own unresolved state. The power still ranges over all exponents compatible with the equation.

**Positive $g$.** The unresolved set is nonempty. Let $X=\min_{p\in U}x_p$, $Z=\prod_{p\in U} x_p$, and $P=\prod_{p\in U}(1-1/(p x_p))$. The true local ratio over the settled and unresolved primes, multiplied by $ka$, equals $KVP/W$. If $h>0$, strict partial deficiency gives $KVP<LW$, hence

$$g<KV(1-P)\le \frac{K}{X}\sum_{p\in U}V/p.$$

The last inequality is the finite bound $1-\prod(1-u_i)\le\sum u_i$. This proves the strict positive-power cutoff with the integer numerator reduced by one. If $h=0$, the full equation gives $KVP=LW+(k-1)W/Z$. Hence

$$Xg\le K\sum_{p\in U}V/p+(k-1)W X/Z\le K\sum_{p\in U}V/p+(k-1)W.$$

The code uses the corresponding inclusive floor. For each unresolved prime it generates every integral power from exponent 1 up to that cutoff, retaining the earlier lower bound and Euler parity. Positive powers of distinct primes cannot tie. Selecting the least remaining known power and increasing all other currently unresolved lower bounds to at least $X+1$ therefore preserves the solution and fixes its branch uniquely. A prime discovered later appropriately begins with its own lower bound $p$, since this comparison involved only already known primes.

**One unresolved prime and no undiscovered primes.** For $x=p^e$ the exact equation becomes

$$[Kp-L(p-1)]x=K+(k-1)(p-1).$$

Its coefficient is exactly $g$. The negative case has already been closed. Integer division, the stored lower bound, repeated exact division by $p$, and the Euler check therefore test the sole possible completion. Since the lower bound is at least $p$, the recovered exponent is positive.

**Termination and verification.** A prime discovery or power settlement decreases $2h+|U|$ by one, and each branch iterates over a finite set of primes or powers. The sieve marks multiples of every prime up to the square root and does not mark a prime itself. All intervals that reach it start at least at $k+1\ge4$. At factorization nodes, the code checks that the factors multiply to the entire input and independently proves their primality. For $p<10^8$ it exhausts possible divisors through $\lfloor\sqrt p\rfloor$. Above that threshold it recursively certifies the factorization of $p-1$, then verifies Lucas's criterion with a single common witness for all prime factors of $p-1$. A prime has a primitive root, so the witness loop cannot reject a prime early. A successful witness forces order $p-1$ modulo every prime divisor of $p$, which forces $p$ to be prime. The recursive arguments decrease. Assertions must run normally for the certificate checks. The terminal code verifies both the exact divisor-sum equation and the assigned factorization and divisor-sum product.

## Independent replays

I ran the pinned program using Python with assertions enabled. Results reproduced exactly apart from wall time.

| $k$ | Exact distinct primes | Visited nodes | Largest prime sieve endpoint | Largest minimum-power cutoff | Solutions |
| ---: | ---: | ---: | ---: | ---: | --- |
| 3 | 3 | 222 | 255 | 9,764 | None |
| 3 | 4 | 115,050 | 65,535 | 247,631,758 | None |

The four-prime replay used the last-prime factorization branch once. These are complete exclusions for exactly three and exactly four primes at $k=3$, with no exponent or size restriction. Together with the analytic two-prime classification, any $k=3$ example other than 325 has at least five distinct prime divisors. This audit records no five-prime result.

## Static review of the optimized version

I compared the baseline above with the 8,013-byte optimized source, SHA-256 23ce3d9c56466eaadf1688e616f9736f9bb6a5bb90c3279c738b9a1abac15975. The optimized search adds two final-prime intervals and a least-prime shard option. The changes preserve coverage. This review used the existing code and derivation without an additional enumeration. [Optimized program](../counterexample/complete.py) · [Accompanying proof](../counterexample/COMPLETENESS.md)

For one remaining unknown prime and no known unresolved prime, write $\delta=L-K>0$ and $x=q^f$. The exact equation is $K\sigma(q^f)/q^f=L+(k-1)/x$. The lower bound $1+1/q$ on its local ratio gives $K\le\delta q+(k-1)/q^{f-1}$ and hence $K-k+1\le\delta q$. The strict upper bound $q/(q-1)$ gives $\delta q<L$. The code intersects that inclusive-integer interval with primes above the last declared prime, requires $q$ to divide $K-k+1$, and verifies primality. The preliminary primality test can discard a composite before the independent trial-division or Lucas certificate. A prime passes the underlying compositeness tests.

For one unknown prime and a nonempty unresolved set with $D=LW-KV>0$, define $Q=\lfloor(LW-1)/D\rfloor$, so $q\le Q$. Using $P,Z$ from the baseline proof, put

$$Y=\left\lceil\frac{K\sum(V/p)(Q+1)+(k-1)W}{D}\right\rceil.$$

The code first exhausts states whose least known unresolved power is at most $Y$, with the same floor rule as the baseline. Otherwise $X=\min x_p>Y$, $Z>Y$ and $1-P<\sum(1/p)/Y$. From the full equation and $\sigma(q^f)/q^f\ge1+1/q$,

$$Dq\ge KV-KV(1-P)(q+1)-(k-1)W/(Zq^{f-1})>KV-D.$$

Together with $Dq<LW=KV+D$, this gives the open interval used in the remaining branch; it contains at most two consecutive integers. The program retains the strict floor $Y+1$ for all previously known powers and correctly assigns $q$ its own initial floor. The two branches are disjoint. Choosing a power with a fresh prime still missing decreases $2h+|U|$ just as in the baseline. For the optional least-prime shard, the empty-state negative-gap formula gives $p_{\min}<r(k+1)$; the program checks exactly this necessary bound before introducing the certified specified minimum prime.

Each earlier run remains attributable to the source that actually generated it. A result file lacking a source digest does not by itself establish which implementation version produced that file.
