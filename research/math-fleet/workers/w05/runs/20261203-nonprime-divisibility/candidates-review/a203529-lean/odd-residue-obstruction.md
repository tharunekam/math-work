# Where the placement of the missing primes enters A203529

Let $p$ be an odd prime, $X=kp$, and $T$ a set of $t$ deleted integers from $[1,X]$. Form $C=[1,X]\setminus T$, with $n=X-t$ and $s=n\bmod p$. Write $T_r$ for the number of deletions in residue $r\bmod p$, $P_p$ for the number of distinct unordered pairs in $C$ whose sum is divisible by $p$, and $D_p=\sum_{j=0}^{n-1}\lfloor j/p\rfloor$. Since each full residue class has $k$ entries and $0$ is the only self-opposite class,
$$
 2P_p=p k^2-2kt+\sum_{r\bmod p}T_rT_{-r}-k+T_0.
$$
Using $2D_p=n^2/p-n+s(p-s)/p$ gives the exact identity
$$
 2(P_p-D_p)
 = n-k+T_0-\frac{s(p-s)}p-\frac{t^2}p+\sum_rT_rT_{-r}.
$$
When $p^2>2X$, this difference is exactly the full numerator valuation minus the full denominator valuation at $p$.

## A finite obstruction to parity and small-factor pairing

Take $p=211$, $k=100$, and $X=21100$. There are $t=2371$ primes at most $X$. Define an alternative deletion set of that same size by first taking $2,3,5,7,211$, then taking the smallest 2366 integers $x\ge8$ with $\gcd(x,210)=1$ and $1\le x\bmod 211\le105$. There are 2375 eligible integers at most $X$. Every composite multiple of $2,3,5$, or $7$ survives this deletion. Its one deleted multiple of $211$ is the actual prime $211$. Its nonzero deleted residues all lie in a single half of the opposite-residue pairs, giving $\sum_rT_rT_{-r}=1$.

The resulting parameters are $n=18729$, $s=161$. The exact identity yields $P_p=817851$ and $D_p=821876$, hence deficit $4025$. Since $211^2>42200$, higher powers provide no compensation. This counterexample applies only to proofs based on the stated surrogate conditions. The alternative set differs from the set of primes and does not refute A203529.

The same obstruction applies to any fixed finite sieve. Fix a product $W$ of finitely many primes. For large $p\nmid W$, take $k=\lfloor p^{1/3}\rfloor$ and $X=kp$. The interval consists of $k$ complete blocks modulo $p$. In each first-half subinterval of length $(p-1)/2$ there are at least $\varphi(W)\lfloor (p-1)/(2W)\rfloor$ integers coprime to $W$. Their combined positive density eventually exceeds $\pi(X)/X$, by the ordinary prime number theorem. One can therefore delete exactly $t=\pi(X)$ integers, including $p$ and the prime divisors of $W$, with all other deleted integers coprime to $W$ and in the first half of the nonzero residues modulo $p$. Every composite multiple of a prime divisor of $W$ remains. The signed-residue correlation still equals one. Here $p^2>2X$, while $t^2/(pX)\sim k/(\log X)^2\to\infty$, so the exact valuation gap is eventually negative.

## Exact arithmetic condition for the genuine primes

Now take $T$ to be all primes at most $X$. In the range above $T_0=1$. For a multiplicative character $\chi$ of the nonzero residues modulo $p$, put $S_\chi=\sum_{t'\le X,\ t'\text{ prime},\ t'\ne p}\chi(t')$. Character orthogonality gives
$$
 \sum_rT_rT_{-r}
 =1+\frac1{p-1}\sum_\chi \chi(-1)|S_\chi|^2.
$$
The principal character contributes $(t-1)^2/(p-1)$. Consequently
$$
 2(P_p-D_p)=n-k+1-\frac{s(p-s)}p+\frac{(t-p)^2}{p(p-1)}
 +\frac1{p-1}\left(
 \sum_{\substack{\chi\ne1\\\chi(-1)=1}}|S_\chi|^2
 -\sum_{\chi(-1)=-1}|S_\chi|^2\right).
$$
Even this family of cutoffs requires a bound on an actual signed prime-residue correlation. Ordinary prime density, oddness of the removed primes, and simplifications at higher powers do not supply it.

## A necessary consequence for binary Goldbach representations

Assume the registered divisibility conjecture. Fix $C>1$. For each sufficiently large odd prime $p$, take $k=\lceil C(\log p)^2\rceil$ and $X=kp$. This $X$ is itself a nonprime cutoff, and $2X<p^2$. Thus the conjecture forces $P_p-D_p\ge0$ at this specific cutoff. The exact pair-count identity and the ordinary prime number theorem imply
$$
 \sum_rT_rT_{-r}\ge t^2/p-n+k-1
                 =(C-1+o(1))X
$$
as $p\to\infty$, since $t\sim X/\log X$ and $\log X\sim\log p$.

The left side counts ordered pairs of primes at most $X$ whose sum is a multiple of $p$. Those with an even summand contribute at most $4k$, since each sum is one of at most $2k$ multiples and the even prime is $2$. Equal summands contribute at most one pair, $(p,p)$. The remaining pairs have even sum $2mp$ with $1\le m\le k$. Averaging over $m$ shows that some such multiple has at least $(C-1+o(1))p$ ordered representations as a sum of two distinct odd primes, both at most $X$.

For example, taking $C=2$ would force at least $p/2$ such representations at one of the first $\lceil2(\log p)^2\rceil$ even multiples of every sufficiently large prime $p$. This is a rigorous consequence of a full A203529 proof. No known status for this precise Goldbach assertion is claimed here. The calculation gives neither an unconditional bound for every middle prime nor a disproof.
