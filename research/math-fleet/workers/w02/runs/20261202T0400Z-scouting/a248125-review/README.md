# Independent audit of the A248125 witness constructions

The unrestricted existence proof covers every positive integer. The stronger conclusion that a witness can be chosen below the input holds for $67\le n\le10^7$ apart from 364 and 408, and for all $n\ge2^{2048}$. Both exceptional inputs were checked against every smaller positive witness. The interval $10{,}000{,}001\le n<2^{2048}$ remains unresolved. These are mathematical and computational results. No Lean checker or maintainer has certified these assertions as a solution of the whole entry. [OEIS conjecture](https://oeis.org/A248125)

## Unrestricted witnesses

Write $B(t)=\binom{2t}{t}$. For distinct primes $n<p<q\le2n$, both $p$ and $q$ divide $B(n)$ by a units-digit carry. At $m=pq-n$, the base-$q$ digits are $p-1,q-n$. The base-$p$ digits are $1,q-1-p,p-n$ whenever $p<q-1<2p$. Thus $2(p-1)\ge q$ and $2(q-1-p)\ge p$ each supply one carry, verifying the two divisibilities of $B(m)$. The product $m+n$ divides the sum.

For $n\ge396740$, Dusart's Proposition 6.8 applies to the real arguments $x=n+1$ and $17n/10$. Its threshold is $x>396738$ and it places a prime in the closed interval $[x,x+x/(25\log^2 x)]$. Since the logarithms exceed 2, these primes obey $n<p<1.1n$ and $1.7n\le q<1.72n$. In particular $2p-q>0.28n>2$ and $2q-3p>0.1n>2$. These inequalities imply all digit conditions above. [Dusart, Proposition 6.8](https://arxiv.org/pdf/1002.0442#page=8)

For $1\le n<396740$ the independent replay implements a linear prime sieve and checks the two central binomials using Legendre's factorial formula at both candidate primes. This tests the actual divisibilities through a different calculation. It certifies 396,726 prime pairs. Exact integer evaluation gives the same 13 direct witnesses as the authors' checker. All witness choices are covered by the digest in the receipt.

The supplementary bound $m+n\mid n B(n)^2/2$ for any witness also checks. In the super-Catalan factorial ratio $T=(2m)!(2n)!/[m!n!(m+n)!]$, the contribution at each prime power is $\lfloor2a\rfloor+\lfloor2b\rfloor-\lfloor a+b\rfloor$ for fractional parts $a,b\in[0,1)$. This is nonnegative. Furthermore, Legendre's base-two digit-sum formula gives $v_2(T)=s_2(m+n)\ge1$. The identity $nB(m)B(n)/(2(m+n))=(T/2)\binom{m+n-1}{m}$ and the evenness of $B(n)$ now prove the stated divisor bound.

## Smaller witnesses and the finite check

A prime $p$ supplies the certificate when $n=tp+r$, $t<p$, $2t\ge p$ and $0<2r<p$. Then $n<p^2<2n$. Any two distinct such primes give $n<pq<2n$, so $m=pq-n$ lies strictly between 0 and $n$. For either prime, the upper digit of $n$ carries, and the units digit of $m$ is $p-r>p/2$. This establishes each divisibility without assumptions about the other digits of $m$.

The independent checker sweeps the sorted endpoints of all eligible intervals per prime. Intervals for the same prime are disjoint, so coverage multiplicity counts distinct primes. This leaves 2,017 cases for $67\le n\le10^7$, the last at 20,212. For each, the program independently evaluates binomial coefficients using Python's integer `math.comb` and checks every smaller $m$ up to the first witness or exhaustion. Only 364 and 408 have no smaller witness. The other 9,997,917 indices follow directly from interval coverage.

## Effective large range

I checked the displayed inequality in Theorem 9 from the original authors' page 5. Its hypotheses are $k\in\mathbb Z_{>0}$, $y\le x^{3/5}/5$ and $y\le y'\le2y$. The coefficient is $50y/3$, the power of $x/y^{(k+3)/2}$ is $1/[4(2^k-1)]$, and the logarithmic factor is $(\log(16y))^{11/4}$. The author PDF consulted had SHA-256 `2fc57e71c90e5246a661464b82a3bd7e33514660e3cf1bb0d6bdadb2ff3fad63`. [Granville and Ramaré, Theorem 9](https://intra.dms.umontreal.ca/~andrew/PDF/ramare.pdf#page=5) · [Journal record](https://doi.org/10.1112/S0025579300011608)

Take $y=\sqrt n\ge2^{1024}$, $z=5y/4$, $x=hn$ and $k=2$ for $h=1,2$. Since $y^{1/5}\ge5$, all hypotheses hold directly for $y'=z$. Thus a separate estimate for arbitrary short intervals, a limiting interchange in $h$ or an ineffective equidistribution theorem is unnecessary. Substitution gives the two bounds $(50/3)h^{1/12}y^{23/24}(\log(16y))^{11/4}$.

For an independent numerical margin, the ratio to $y$ decreases for $\log(16y)>66$. At $y=2^{1024}$ use $(50/3)2^{1/12}<32$ and $\log(16y)=1028\log2<2048$. The ratio is strictly below $2^{5+121/4-1024/24}<2^{-7}<1/100$. Higher powers of primes contribute at most $\sqrt{2y}\log(2y)$ in absolute value, counting at most $\log(2y)/\log p$ powers per base. The ratio to $y$ decreases on this domain and at the endpoint is less than $2\cdot2048/2^{512}<1/100$. Consequently the absolute error in each prime exponential sum is less than $y/50$.

Dusart's unrestricted bound $|\vartheta(u)-u|\le0.2u/(\log u)^2$ applies at both $u=y$ and $u=z$, giving total log weight $W>y/5$. The trigonometric minorant $(s+s^2)/2$, $s=\sin(2\pi u)$, is at most the indicator of $0<\{u\}<1/2$, including at both endpoints. Its mean is $1/4$ and its two nonconstant terms have amplitudes $1/2$ and $1/4$. The resulting lower bound for good prime weight is greater than $y/20-3y/200=7y/200>\log z$, so at least two distinct primes occur. For each such prime, $p>y$ ensures $t<p$. Also $2n-p^2\ge7y^2/16\ge2p$, ensuring $2\lfloor n/p\rfloor\ge p$. The fractional-part test supplies $0<2r<p$. These primes give the desired smaller witness. [Dusart, Theorem 5.2](https://arxiv.org/pdf/1002.0442#page=4)

The endpoint makes the uncovered set finite but too large for the present sweep. The number of integers in the remaining interval is $2^{2048}-10{,}000{,}001$.

## Reproduce the independent finite audit

From this directory, with standard-library Python 3.8 or newer, run

```sh
python3 replay.py > replay-output.json
diff -u finite-receipt.json replay-output.json
```

The prime-pair digest hashes ASCII records `n p q` followed by a newline in increasing $n$. Direct unrestricted records use `n direct m`. The strict direct-case digest hashes `n m` for the least positive smaller witness or `n none`, again followed by a newline. The manifest also records the four exact source and program hashes audited.
