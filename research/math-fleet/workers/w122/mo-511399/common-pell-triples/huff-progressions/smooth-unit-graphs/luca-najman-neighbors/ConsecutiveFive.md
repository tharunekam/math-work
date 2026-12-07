# Five supported inputs on consecutive coefficient pairs

Let $a$ be a positive integer, $b=a+1$, and let $c$ be a positive integer distinct from $a,b$. We call a positive integer $x$ supported when every prime factor of both $a(1+bx)$ and $b(1+ax)$ is at most 97. We seek distinct supported integers for which $(1+ax)(1+bx)(1+cx)$ is a square.

* For $c\le10^{14}$, the only chart with five supported inputs is $(1,2,53)$. Its five positive inputs are $1,8,12,25,840$. The coefficient may occupy any position in the unordered triple.
* At unrestricted $c$, suppose the regular input $(c-a-b)/(ab)$ is a supported positive integer. Five supported inputs again force $(1,2,53)$. With at least four supported inputs there are exactly the five charts in the table.

| Coefficients | All supported inputs |
|---|---|
| $(1,2,53)$ | 1, 8, 12, 25, 840 |
| $(1,2,149)$ | 1, 3, 73, 924 |
| $(1,2,211)$ | 4, 5, 104, 840 |
| $(1,2,73187)$ | 42, 127, 850, 36592 |
| $(4,5,269)$ | 1, 2, 13, 1656 |

The complete positive list on $(1,2,53)$ has five inputs. Consequently, in either of the two consecutive-pair regimes above, any genuine six-input chart has at least two distinct inputs for which $a(1+bx)$ or $b(1+ax)$ has a prime divisor at least 101. [Unrestricted fiber verification](../fifteen-prime-anchor/UnanchoredFiveAndSix.md).

## All eligible pairs and heights

Since $b=a+1$, the two supported numbers are consecutive. Write them as $z=a(1+bx)$ and $z+1=b(1+ax)$. Florian Luca and Filip Najman proved that the largest odd $X$ with every prime factor of $X^2-1$ below 100 is $19,182,937,474,703,818,751$. Their verification removes dependence on the generalized Riemann hypothesis. Apply their bound to $X=2z+1$. [Luca and Najman, Mathematics of Computation 80 (2011), Corollary 5](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf). [Authors’ table of odd solutions](https://web.math.pmf.unizg.hr/~fnajman/oddsort.txt).

We regenerated the consecutive pairs independently from this maximum. For each nontrivial squarefree product $D$ of the first 25 primes, take the convergents to $\sqrt D$ up to the bound on the numerator. Every positive solution of $X^2-DY^2=1$ is a power of the fundamental positive unit. The fundamental solution is a convergent. Its first occurrence can therefore be obtained before the numerator exceeds the bound, whenever any required power exists. The source loop checks all such powers by exact division. Every relevant $z$ occurs because $z(z+1)=Dk^2$ gives $(2z+1)^2-D(2k)^2=1$. The case $D=1$ gives no positive consecutive pair. Starting from 33,554,431 kernels, the calculation used 728,833,169 convergents, reached 50,472 fundamental units within the bound and tested 77,863 unit powers. There are 13,374 distinct odd solutions after the smoothness test, in agreement with the published table. The included one-column list records the regenerated $z=(X-1)/2$.

For each $z$, try every positive divisor $a$ of $z$, require $a+1\mid z+1$, and recover $x=(z/a-1)/(a+1)$ when this is a positive integer. Conversely these tests recover every supported chart input. The result comprises 1,372,781 divisors, 37,706 input rows and 1,423 different consecutive coefficient pairs. Of these pairs, 525 have at least four rows, 453 have at least five, and 402 have at least six. The fixed pair $(1,2)$ alone has 6,643 rows, reaching $x=4,795,734,368,675,954,687$.

## All third coefficients in the specified interval

Write $(1+ax)(1+bx)=d s^2$ with $d$ squarefree. A third coefficient works at $x$ precisely when $1+cx=d y^2$. Since the original two factors are 1 modulo $x$, $s$ is a unit modulo $x$ and $ds^2\equiv1\pmod x$. All possible $y$ lie in the classes $s u\pmod x$ with $u^2\equiv1\pmod x$. The verifier takes both signs at each odd prime power and all solutions at powers of 2, and combines them by the Chinese remainder theorem. It factors the heights exactly. Recursive Lucas primality certificates verify the resulting primes, including all the primes needed for the predecessor factorizations. Deterministic primality screening only assists factor discovery. The prime certificates cover 13,492 direct factors and 16,223 distinct primes in the recursive verification.

For each residue class, enumerate $y>0$ until $dy^2>1+Bx$ for the upper bound $B$. This gives exact integer coefficients $(dy^2-1)/x$. On each coefficient pair, four rows are set aside and tested directly as needed. A five-input solution must occur on at least one enumerated row. The program counts the enumerated hits on each coefficient and tests the other four rows by exact division and integer square roots. Coefficient windows are disjoint and exhaustive. For $B=10^{12}$ this visits 31,854,916 admissible coefficient events and 31,852,346 distinct coefficients counted across the separate pairs. The adjacent interval $10^{12}<c\le10^{14}$ adds 286,550,584 admissible events and 286,550,290 distinct coefficients. None produced five supported inputs.

For the unrestricted regular-input branch, each of the 37,706 possible regular inputs supplies $c=a+b+abx$. Testing all other rows of that pair by exact integer arithmetic required 67,146,410 comparisons, with 308,649 square-root tests after divisibility. There are 47 charts with at least three supported inputs, five with at least four and one with five.

## Other small coefficient pairs

For every coprime $1\\le a<b\\le64$ we also tested the unrestricted regular-input branch with the additional requirement that $z=a(1+bx)/(b-a)$ be an integer, and $z,z+1$ be 97-smooth. Here $x=(z(b-a)-a)/(ab)$ is determined by each table row. The 1,259 coefficient pairs have 495,788 candidate input rows in total. The regular-input test required 497,653,632 comparisons, with 3,787,641 passing divisibility. Exactly 92 charts had three or more supported inputs. The five charts in the first table, along with $(1,4,5221)$ at $2,35,1304,1727$ and $(1,10,1891)$ at $8,44,188,21869$, are precisely those with at least four. Again only $(1,2,53)$ has five.

## Replay

Run `node verify-consecutive-97.mjs --all` to regenerate the source and both coefficient searches. Use `--source` or `--projection` to run them separately. The full arithmetic was exercised in V8. The native Node entrypoint awaits a separate replay.
