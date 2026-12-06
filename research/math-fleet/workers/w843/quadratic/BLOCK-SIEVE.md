# A polynomial upper bound for the canonical covering length

For every integer $x\ge 2$, the argument below gives

$$
Y(x)\le 2^{70}x^{69}.
$$

Here $Y(x)$ is the largest length of an interval $[1,H]$ covered by one chosen residue class for each prime at most $x$. The estimate is unconditional. It is weaker than the conjectured near-linear bound in Erdős 687(iii). The full Lean source is now `BlockPolynomial.lean`, built from the signed-family, support, dyadic partition and rounding lemmas in this directory. Its end-to-end kernel verdict is pending.

## Prime blocks

Let $M$ be the least power of two at least $\lceil\log_2 x\rceil$ and put $B=2^M$. Thus $x\le B\le (2x)^2$. Keep the prime 2 separate. For each positive integer $a=M/2^{j+1}$, put the primes $p\le x$ with $2^a<p\le 2^{2a}$ in block $j$. These disjoint blocks include every odd prime at most $x$.

For $i\ge1$, the product of the primes in ($2^i,2^{i+1}]$ divides the central binomial coefficient with parameters $2^i,2^i$. The coefficient is at most $2^{2\cdot2^i}$, so the shell has at most $2\cdot2^i/i$ primes. Its reciprocal mass is at most $2/i$. The $a$ shells of a block therefore have combined reciprocal mass $S_j\le2$.

## A lower count for survivors

For a site lying in $m$ of the residue classes of a block, let $Q={\bf1}_{m=0}$. Let $U$ be its even-order Bonferroni sum up to $r_j=14+2j$, and let $L$ be the following odd-order sum. The elementary identities for alternating binomial sums give $0\le Q\le U$, $L\le Q$ and $U-L=\binom m{r_j+1}$. Telescoping one factor at a time gives

$$
\prod_j Q_j\ \ge\ \prod_j U_j
-\sum_j (U_j-L_j)\prod_{i\ne j} U_i .
$$

Indeed, each telescoping difference is $U_j-Q_j\ge0$ times a product of $U_i$'s and $Q_i$'s. Replacing those $Q_i$'s by $U_i$'s and bounding $U_j-Q_j\le U_j-L_j$ proves the inequality. Multiply it by the exact indicator that the site avoids the residue at 2.

Average the polynomial on the right over a complete primorial period. Distinct prime residues are independent by CRT, so products from disjoint blocks have factorized averages. Denote the averages of $U_j,L_j,Q_j$ by $u_j,l_j,q_j$. Since $-\log(1-1/p)\le 1/(p-1)\le2/p$, one has $q_j\ge e^{-4}>1/81$. The elementary symmetric sum of degree $s=r_j+1$ in the prime reciprocals gives

$$
u_j-l_j\le S_j^s/s!\le 2^s/s!\le 2^{4-s}.
$$

The first inequality counts the $s!$ permutations of each squarefree product in $S_j^s$. The last inequality holds at $s=4$ and persists upon each increment, because $2/(s+1)\le1/2$. Thus
$$
\sum_j (u_j-l_j)/u_j \le 81\sum_{j\ge0}2^{-11-2j}<1/2.
$$
The finite Euler-product expansion also avoids the factorial estimate. It gives $2^s(u_j-l_j)\le \prod_{p\in P_j}(1+2/p)\le e^4<81$. Together with $u_j\ge1/81$, the total relative error is at most $6561(4/3)/2^{15}<1/2$. This is the estimate in the Lean block-moment source.

Consequently the mean lower polynomial, including the prime 2, is at least half the ordinary full-period survival density. That density is at least $1/x$, by comparison with the telescoping product of $1-1/n$ over **all** $2\le n\le x$.

## Rounding on the actual finite interval

Expanding the lower polynomial yields squarefree prime subsets with coefficients in ${-1,1}$. The product of the $U_j$'s uses at most $r_j$ primes from every block. A correction term uses $r_j+1$ primes in exactly its distinguished block, and at most $r_i$ in every other block. These families are disjoint, including after the optional insertion of prime 2.

Every subset product is at most
$$
2B^{\sum_{j\ge0}(15+2j)2^{-j}}=2B^{34},
$$
because the largest prime in block $j$ is at most $B^{2^{-j}}$. The finite exponent sum through $j<m$ is exactly $34\cdot 2^m-4m-34$ when every exponent is multiplied by $2^m$. Its positive remainder gives the same uniform bound without an infinite series. Different squarefree subsets have different integer products, so the number of monomials is at most $2B^{34}$. For each such product $D$, the simultaneous hits specify one residue modulo $D$. In an interval of $H$ consecutive integers, its count differs from $H/D$ by at most one. This includes the empty subset, whose count is exactly $H$.

The number of uncovered sites is at least $H/(2x)-2B^{34}$. At $H=4xB^{34}+1$ this is positive for every original residue assignment, so $Y(x)<H$. Substitution of $B\le(2x)^2$ gives the stated integral bound.

## Stronger order with the same method

Using the tilt $\prod(1+3/p)\le e^6<729$ gives $3^s e_s\le729$. With even order $r_j=10+2j$ and $q_j\ge1/81$, the relative loss is at most $(1/3)(1/9)^j$. Its sum is at most $3/8$. The modulus exponent becomes $\sum (11+2j)/2^j=26$, giving $Y(x)\le 2^{54}x^{53}$. `BlockImproved.lean` now composes this bound from the original canonical covering length, the common sparse support and three-weight moments. Both complete Lean sources await their end-to-end kernel runs. The secondary integer replay uses the exact formal dyadic cutoff choice, checks all 1,003 finite inputs and tests the stronger $3/8$ relative error budget.

## Capping the largest block

In the block with index zero the support contains at most eleven primes, and each prime is at most the actual cutoff $x$. Its modulus contribution is therefore at most $x^{11}$. The other blocks use only $26-11=15$ powers of $B$. The count of all possible squarefree moduli is at most $2x^{11}B^{15}$. Since $B\le (2x)^2$, the canonical sieve bound becomes $Y(x)\le 2^{32}x^{42}$. The file `BlockCapped.lean` includes the full composition for every integer $x\ge2$. Its ordinary Lean kernel verdict is pending.

## Factorial moments and quarter density

For positive weights of total mass $S$, inserting one weight $v$ gives $e_{k+1}^{\mathrm{new}}=e_{k+1}+v e_k$. The inequality $(S+v)^{k+1}\ge S^{k+1}+(k+1)S^kv$ then proves $k!e_k\le S^k$ by induction. At odd primes $v=1/p\le1/3$, the inequality $(1-v)(1+3v/2)\ge1$ gives ordinary block density at least $e^{-3}>1/27$. At orders $s=7+2j$ the relative error is at most $27\cdot 2^s/s!\le(24/35)18^{-j}$. Indeed the first values agree and the next factorial gains a factor of at least 72 while the numerator increases by four. The sum is at most $432/595<3/4$.

Keeping a quarter of the full density suffices. The largest block contributes at most $x^7$, the remaining blocks contribute at most $B^{11}$, and the ordinary CRT error is at most $2x^7B^{11}$. Therefore $Y(x)\le 2^{25}x^{30}$ for $x\ge 2$. The complete source is `BlockThirty.lean`. Its kernel run is pending. The integer replay checks the factorial inequality at every rank of every tested block.

## Arithmetic checks

The accompanying exact-integer replay reconstructs each block's Euler polynomial over its prime-product denominator. It tests the even and odd envelopes, the factorial estimate, the final density, the number and maximum product of possible monomials, and the rounding budget. It covers every cutoff 1–1000 plus 2003, 5003 and 10000. It also tests 2,744 triples of block hit counts, including counts beyond each truncation order.
