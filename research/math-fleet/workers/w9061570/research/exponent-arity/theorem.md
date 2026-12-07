# Independent check of the terminal-exponent restriction

The earlier worker proof in [the terminal-span analysis](../structure/terminal-span.md) already gives the sharper restriction $a_k<k$ and, for $k≥3$, $a_k≤k−2$. Its original Git blob is 784a53f554331e647b58405cad0f150b4a332e2d. The calculation below independently rechecks the weaker $a_k≤k$ with two different finite searches. Its contribution is the reduced support cutoff and the per-arity cross-check.

**Theorem.** Suppose the decimal factorization code of $n$ equals $n$, with prime factorization $n=p_1^{a_1}\cdots p_k^{a_k}$ in increasing prime order. Then $a_k\le k$.

Put $q=p_k$, and let $D(x)$ be ten raised to the number of decimal digits of $x>0$. Write $E_i=10p_i^{a_i-1}/D(a_i)$. Since $D(a)\le10a\le10p^{a-1}$, every $E_i$ is at least one. The first block plus one is at most $(p_1+1)D(a_1)$. Each subsequent block increases this upper bound by a factor of at most its place width. Strictly bounding the resulting decimal code and dividing by the fixed point gives

$$
\prod_i E_i < B(S)
=10^k(1+1/p_1)\prod_{i=2}^k D(p_i)/p_i
\le B_k=1.5\cdot10^{2k-1}.
$$

For a single block strictness follows directly from $a_1<D(a_1)$.

Assume $a_k\ge k+1$. For $q\ge11$ the sequence $10q^{a-1}/D(a)$ is nondecreasing in $a$. Hence $q^k<0.015D(k+1)100^k$. For $27\le k\le98$ the multiplier is $1.5<1.03^{27}$. For $k\ge99$ it is at most $0.15(k+1)<1.03^k$. The latter inequality holds at 99 and propagates because $(k+2)/(k+1)\le1.01$. This gives $q<103$, whereas the 27th prime is 103. Thus $k\le26$. For $k\le8$ the same bound gives $q<100$, and for $9\le k\le26$ it gives $q<100\cdot1.5^{1/9}<105$. Both programs enumerate primes through 150, including the cases $q<11$.

For each $k,q$, replacing $1+1/p_1$ by $3/2$ and taking the $k-2$ largest ratios $D(p)/p$ at primes below $q$ gives an upper bound on $B(S)$ upon inclusion of the terminal factor $D(q)/q$. The one-prime case is handled directly. For $q<11$ there are at most four prime factors and every exponent is below 100. This follows from $E_i\ge 2^{a_i-1}/a_i$, the inequality $2^{99}/100>B_{14}$, and monotonicity of that lower bound. For $15\le k\le26$, the exact rational comparison at the minimal terminal exponent eliminates every candidate. Their largest primes all exceed ten. It follows that $k\le14$ in the remaining check, so the same inequality gives $a_i<100$ for every exponent.

The reverse exponent search considered 27,703 ordered prime supports. Of these, 3,639 admitted a terminal exponent under their exact support budget. It found 13,438 complete exponent vectors and compared each factor product with the literal concatenation of its prime and exponent digits. There were zero equalities. The largest product was 281462862669182412140997096937324410.

The independent computation chooses the first prime before maximizing the support budget. It represents the bound with the integral weights $100p_i^{a_i-1}/D(a_i)$ and enumerates the exponents forward, updating the decimal code with integer arithmetic. For each of the 26 arities it reproduces the number of surviving supports, the number of exponent vectors and the maximum product.

Run the adjacent largest-exponent.mjs with Node. The receipt contains both full per-arity summaries. The general theorem still requires a Lean formalization.
