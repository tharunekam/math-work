# Counting distinct represented integers in an unsupported residue class

Fix a positive modulus $q$. Call $r\bmod q$ unsupported if every pair $s,t\ge2$ with at least one of $F_s,F_t$ odd satisfies $\gcd(r-F_s-F_t^2,q)>1$. Write $A_{q,r}(X)$ for the number of distinct positive integers $n\le X$ in this class having a representation $n=p+F_s+F_t^2$ with $p$ an odd prime and $(s,t)$ admissible.

Choose a positive period $T$ of the Fibonacci pair modulo $2q$. Write $P_q$ for the set of odd prime divisors of $q$. For $p\in P_q$, let $D_p$ count pairs $(i,j)\bmod T$ for which at least one of $F_i,F_j$ is odd and $p+F_i+F_j^2\equiv r\bmod q$. Put $D=\sum_{p\in P_q}D_p$. With $\phi=(1+\sqrt5)/2$, as $X\to\infty$,

$$
A_{q,r}(X)=\frac{D}{2T^2(\log\phi)^2}(\log X)^2+O_{q,T}(\log X).
$$

Fixing the least period makes the error constant depend only on $q$. The quotient $D/T^2$ is unchanged upon multiplying $T$ by a positive integer. If $D=0$ the class contains no represented integers. If $D>0$, all but $O_{q,T}(\log X)$ represented integers up to $X$ in this class have exactly one admissible triple. These are mathematical deductions under the unsupported-class hypothesis. Existence of such a class for A154258 is open.

## Counting triples

For any representation in this class, $\gcd(p,q)>1$, hence $p\mid q$. Fix $p\in P_q$ and one of its $D_p$ residue pairs. Put $L=(\log X)/\log\phi$. Binet's formula gives $\log F_s=s\log\phi+O(1)$ for $s\ge2$. Thus $F_s\le X$ allows $L/T+O(1)$ indices in the chosen class, and $F_t^2\le X$ allows $L/(2T)+O(1)$. Both estimates persist upon replacing $X$ by $(X-p)/2$ for sufficiently large $X$.

The larger rectangle contains every pair with $p+F_s+F_t^2\le X$. Every pair in the smaller rectangle satisfies that inequality. Multiplying the side counts and summing over the finitely many choices yields $DL^2/(2T^2)+O_{q,T}(L)$ triples. The index counts already impose $s,t\ge2$. If $D=0$, no residue pair can support a witness.

## Why collisions affect only the error term

The two labelled families $\{F_s:s\ge2\}$ and $\{F_t^2:t\ge2\}$ have a common multiplicative separation above a fixed threshold. There exist $K$ and $\eta>0$ such that any two different labels with both indices at least $K$ have larger value at least $1+\eta$ times the smaller. Within each family, consecutive values have limiting ratios $\phi$ and $\phi^2$. For a pair from different families, Binet's formula gives

$$
\frac{F_s}{F_t^2}=\sqrt5\,\phi^{s-2t}\bigl(1+O(\phi^{-2s}+\phi^{-2t})\bigr).
$$

The lattice translate $\{\log\sqrt5+k\log\phi:k\in\mathbb Z\}$ has positive distance from zero. Indeed, $\sqrt5\,\phi^k=1$ would give an absolute field norm of both $5$ and $1$ in $\mathbb Q(\sqrt5)$. The error in the logarithm of the displayed ratio tends uniformly to zero as $\min(s,t)\to\infty$, independently of $s-2t$. This proves the asserted gap and excludes cross-family equality above the threshold.

Write $H=\max(F_s,F_t^2)$, $h=\min(F_s,F_t^2)$, and $P=\max(P_q\cup\{0\})$. Choose $0<\varepsilon<\eta/3$. Increase $K$ until $P\le\varepsilon H$ whenever both indices exceed $K$, and ensure adjacent terms of each family above $K$ differ by more than $P$. Discard triples with either index at most $K$. There are $O_q(L)$ since the remaining index has $O(L)$ choices. Also discard triples with $h>\varepsilon H$. Binet's formula then puts $s-2t$ in a bounded interval, leaving $O_q(L)$ pairs and only finitely many possible primes per pair.

For each remaining triple, $H\le n\le(1+2\varepsilon)H$. Because $1+2\varepsilon<1+\eta$, these intervals are disjoint for distinct dominant labels. Among remaining triples $n$ therefore determines the dominant family and index. The smaller term belongs to the other family. The remainder $n-H=h+p$ belongs to $[h,h+P]$, and these intervals are disjoint as $h$ varies in that family above the threshold. Thus the smaller index and the prime are determined too. The remaining triples inject into the represented integers; every collision involves a discarded triple. Both the excess of the triple count over the distinct-integer count and the number of integers with multiple representations are $O_q(L)$.

## Relation to published results

Sun states the square-of-the-value conjecture as Conjecture 3.1(i), including the stronger odd-Fibonacci restriction. Remark 3.2 gives the index convention $s,t\ge2$. A154258 lists Sun's verification through $3\cdot10^7$. The $10^{14}$ check credited to D. McNeil in Remark 1.6 concerns Conjecture 1.5 and A154257 with two unsquared Fibonacci numbers. [Sun, *Mixed sums of primes and other terms*, pp. 3 and 8](https://arxiv.org/pdf/0901.3075) · [OEIS A154258](https://oeis.org/A154258) · [OEIS A154257](https://oeis.org/A154257)

Lee's Lemma 3 bounds the second moment of representations $m=p+F_s$ for $s\ge2$. It also bounds a count restricted to a prime residue class and an index class, by pointwise domination. Combined with the prime number theorem for fixed arithmetic progressions this gives the complementary positive-density result on supported classes. Ballot and Luca give a more general Romanoff-type theorem for sums of primes and nondegenerate integral linear recurrences with simple characteristic roots. [Lee, *On the sum of a prime and a Fibonacci number*, Lemma 3](https://arxiv.org/pdf/1011.0173) · [Ballot and Luca, *On the sumset of the primes and a linear recurrence*, Theorem 1](https://doi.org/10.4064/aa161-1-3)

Xu and Chen prove an infinite exceptional progression for sums $p+F_{u^2}+F_{v^2}$ with square indices. Their obstruction uses this index restriction. A154258 allows unrestricted indices and squares the value $F_t$. The sources reviewed here supply neither an in-domain counterexample nor an $o(X)$ exceptional-set estimate for the exact A154258 sum over all integers up to $X$. [Xu and Chen, *On the sum of a prime and two Fibonacci numbers*](https://arxiv.org/html/2506.03631v1)
