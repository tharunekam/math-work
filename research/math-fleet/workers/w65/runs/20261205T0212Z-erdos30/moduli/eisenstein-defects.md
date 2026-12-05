# A necessary Eisenstein norm for modular defects of Sidon rulers

Let $K\equiv2\pmod3$, $M=K(K-1)+1$, and let $A$ be a $K$-mark integer Sidon ruler of diameter $N<M$. Write $S$ for its positive differences and $m=(M-1)/2$. Every pair of marks has a distinct positive difference, so $|S|=m$. Partition $[1,M-1]$ into $\{t,M-t\}$ for $1\le t\le m$. Let $C$ and $H$ consist of representatives $t$ for which respectively both or neither of this pair lie in $S$. Write $r=|C|=|H|$, and put $c_0=|\{t\in C:3\mid t\}|$, $h_0=|\{t\in H:3\mid t\}|$.

## Exact arithmetic restriction

If $n_i$ is the number of marks congruent to $i\bmod3$ and $(u,v)=(n_0-n_2,n_1-n_2)$, then

$$
u^2-uv+v^2=K-1+3(c_0-h_0). \tag{1}
$$

Indeed, $3\mid M$. For a primitive cube root of unity $\omega$, expand $|\sum_{a\in A}\omega^a|^2$ in directed nonzero differences. The baseline in which every nonzero residue modulo $M$ occurs once contributes $K-1$. Each class in $C$ adds $\omega^t+\omega^{-t}$, and each class in $H$ subtracts it. This weight is $2$ for $3\mid t$ and $-1$ otherwise. The unweighted numbers of extra and missing classes agree, giving (1). Alternatively, the left side is the squared norm of $u+v\omega$.

Define $\rho(K)$ as the least $|j|$ for which $K-1+3j=u^2-uv+v^2$ for integers $u,v$. Every such ruler satisfies $r\ge\rho(K)$. This uses integrality of the three residue counts, beyond the real-valued Fourier nonnegativity condition.

There is an exact limitation on aggregating this test over nearby moduli. For any odd multiple $M'>N$ of three, form $C_{M'},H_{M'}$ using antipodal classes modulo $M'$, and let $z_{M'}$ be its number of doubled multiples of three minus its number of missing multiples of three. Counting representatives gives $|H_{M'}|-|C_{M'}|=(M'-M)/2$. The same character expansion gives

$$
u^2-uv+v^2=K-1+3z_{M'}+(M'-M)/2.
$$

Thus $z_{M'+6}=z_{M'}-1$ whenever both moduli exceed the diameter. Every such modulus measures the same integer norm; these tests cannot be added as independent restrictions.

## Nonvacuity and typical prime sizes

For **every** prime $K$ there is a $K$-mark integer Sidon ruler of diameter at most $K^2-K$. Start with Singer's cyclic difference set of $K+1$ marks in $\mathbb Z/(K^2+K+1)$. The mean of the sums of two adjacent cyclic gaps is $2(K^2+K+1)/(K+1)>2K$. Remove the common mark of two gaps with sum at least $2K+1$, and cut and rotate the surviving marks at this merged gap. The diameter is at most $K^2-K$. Equal positive integer differences would imply a forbidden repeated nonzero directed residue in the original difference set. [Singer's construction](https://doi.org/10.1090/S0002-9947-1938-1501951-4)

For each **fixed** integer $R\ge0$, the prime sizes $K\equiv2\bmod3$ with $\rho(K)>R$ have relative natural density one among those primes. Fix $j$ with $|j|\le R$. For an inert prime $p\equiv2\bmod3$, any positive integer norm $u^2-uv+v^2$ has even $p$-adic valuation. In fact, for $p=2$ this form vanishes modulo 2 only if $u,v$ are both even. For odd inert $p$ the polynomial $X^2+X+1$ has no root modulo $p$, because a root would be a nontrivial cube root of unity. Replacing $v$ by $-v$ gives the assertion for our form. Repeated division by $p^2$ finishes the proof.

For $p\nmid1-3j$, exactly $p-1$ of the $\varphi(p^2)=p(p-1)$ unit classes for $K\bmod p^2$ force $p\parallel K-1+3j$. Each such class precludes an Eisenstein norm. For a finite set $\mathcal P$ of these inert primes, CRT and the prime number theorem in fixed arithmetic progressions bound the relative upper density of eligible primes $K\equiv2\bmod3$ by $\prod_{p\in\mathcal P}(1-1/p)$. The reciprocals of inert primes diverge, by the same prime number theorem and partial summation. Let $\mathcal P$ grow. Each fixed shift $j$ therefore works for a density-zero set; the union over the finite range $|j|\le R$ still has density zero.

Consequently, for almost every such prime size in the stated fixed-threshold sense, **every** ruler with diameter below $M$ has more than $R$ doubled antipodal classes, and at least one such ruler exists. This conclusion does not quantify the size of the unused arc $M-N$.

## Explicit subsequence and size of the obstruction

For each $R\ge2$, take distinct inert primes $p_j>3R+1$ for $-R\le j\le R$ in a range $p_j=O(R\log R)$; the prime number theorem modulo 3 guarantees this for large $R$. Impose

$$
K\equiv2\pmod3,\qquad K\equiv1-3j+p_j\pmod{p_j^2}\quad(-R\le j\le R).
$$

The resulting residue class is a unit modulo $Q=3\prod_jp_j^2$ because $1-3j\ne0$ and $|1-3j|<p_j$. Take a prime in this progression. The valuation of $K-1+3j$ at $p_j$ is exactly one, so $\rho(K)>R$. The least-prime-in-a-progression bound $K\ll Q^L$ for an absolute $L$ gives $\log K=O(R\log R)$. Hence along an infinite increasing sequence of prime sizes every admissible ruler satisfies $r\gg\log K/\log\log K$. The Singer crop above ensures existence. [Linnik's bound and a published admissible exponent](https://arxiv.org/abs/0906.2749)

On the other hand $\rho(K)=O(K^{1/4})$ for **all** $K\equiv2\bmod3$. Put $n=K-1$, take the largest positive integer $x\le\sqrt n$ with $3\nmid x$, and let $y=\lfloor\sqrt{(n-x^2)/3}\rfloor$. Then

$$
0\le j=(n-x^2)/3-y^2=O(K^{1/4}),\qquad
n-3j=x^2+3y^2=(x+y)^2-(x+y)(2y)+(2y)^2.
$$

Here $n-x^2=O(\sqrt K)$ since $x>\sqrt n-2$. If $u=x+y,v=2y$, then $u+v\equiv x\not\equiv0\bmod3$. Change the signs of both $u,v$ if necessary to obtain $u+v\equiv K\bmod3$. The corresponding integers $n_2=(K-u-v)/3$, $n_0=n_2+u$, $n_1=n_2+v$ are nonnegative for all sufficiently large $K$. In the aggregate profile alone, choose $j$ missing classes divisible by three and $j$ doubled classes not divisible by three; there are $\asymp K^2$ classes of each type. This realizes (1) with those integer counts, without asserting a Sidon realization. The arithmetic condition therefore both forces unbounded defects and admits a quantitative relaxation barrier; it supplies no upper bound on $h(N)$ on its own.
