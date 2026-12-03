# Smaller witnesses for A248125

Set $B(t)=\binom{2t}{t}$. The conjecture asks for $0<m<n$ with $n+m\mid B(n)+B(m)$ whenever $n>66$, apart from $n=364,408$. The argument below proves this for $67\le n\le10^7$ and $n\ge 2^{2048}$. The exact integer interval still to cover is $10{,}000{,}001\le n\le 2^{2048}-1$. The [companion proof](existence.md) proves the separate unrestricted existence assertion for every positive $n$. These are written proofs with finite integer checks. [Original OEIS conjecture](https://oeis.org/A248125)

## A prime-pair certificate

Suppose $p<q$ are odd primes such that, for each $s\in\{p,q\}$, $n=ts+r$ with $t<s, 2t\ge s, 0<2r<s$. Then $n<s^2<2n$. Set $m=pq-n$. Since $n<pq<2n$, this gives $0<m<n$. In base $s$ the upper digit of $n$ carries when doubled, and the units digit of $m$ is $s-r>s/2$. By Kummer’s theorem $s\mid B(n)$ and $s\mid B(m)$. Therefore $n+m=pq\mid B(n)+B(m)$.

## Finite verification through ten million

The [finite checker](verify_strict.py) constructs disjoint intervals $ts+1\le n\le ts+(s-1)/2$ for each odd prime $s\le\lfloor\sqrt{2\cdot 10^7}\rfloor$ and every integer $(s+1)/2\le t<s$. An integer covered at least twice has a prime-pair certificate, since an individual prime cannot cover it twice. This accounts for every integer from 20,213 through ten million, and for most of the smaller ones. The program checks the 2,017 remaining cases $67\le n\le20{,}212$ by evaluating exact integer binomial coefficients. It finds a smaller witness in each case except 364 and 408, for which it tests the entire interval $1\le m<n$. Reproduce with standard-library Python:

```sh
python3 verify_strict.py
```

## An explicit upper endpoint for possible counterexamples

Let $n\ge 2^{2048}, y=\sqrt n, z=5y/4, L=\log y>700$. For primes $y<p\le z$, call $p$ suitable if $0<\{n/p\}<1/2$. Its upper base-$p$ digit $t=\lfloor n/p\rfloor$ satisfies $t<p$, and $2t\ge p$ because $2n-p^2\ge 7y^2/16\ge 2p$. Thus any two suitable primes suffice.

For $h=1,2$, put $e(u)=\exp(2\pi i u)$. Applying Granville–Ramaré’s Theorem 9 with $k=2, x=hn, y'=z$ gives
$$
\left|\sum_{y<d\le z}\Lambda(d)e(hn/d)\right|
\le \tfrac{50}{3}h^{1/12}y^{23/24}(\log(16y))^{11/4}.
$$
The theorem requires $y\le y'\le2y$ and $y\le x^{3/5}/5$. The latter follows from $y^{1/5}\ge5$ and $x\ge y^2$. The right side divided by $y$ is smaller than $1/100$. Indeed, $50\cdot 2^{1/12}/3<18$, and $e^{-L/24}(L+\log16)^{11/4}$ decreases for $L\ge700$ by logarithmic differentiation. At 700 its multiple by 18 is less than $18e^{-29}e^{77/4}<18e^{-9}<1/100$, using $700+\log16<e^7$. [Granville and Ramaré, *Explicit bounds on exponential sums and the scarcity of squarefree binomial coefficients*, Theorem 9, author manuscript p. 5](https://intra.dms.umontreal.ca/~andrew/PDF/ramare.pdf#page=5)

The total weight from higher prime powers $r^a\le z, a\ge2$, is at most $\sqrt{2y}\log(2y)<y/100$. Each base $r\le\sqrt{2y}$ contributes at most $\log(2y)$. The numerical inequality follows since $\sqrt 2(L+\log2)e^{-L/2}$ decreases for $L\ge700$ and is less than $1/100$ at 700. Thus each corresponding sum over primes with weights $\log p$ has magnitude at most $y/50$.

Let $W=\sum_{y<p\le z}\log p=\vartheta(z)-\vartheta(y)$. Dusart’s Theorem 5.2 gives $|\vartheta(u)-u|\le 0.2u/(\log u)^2$ for $u>3{,}594{,}641$. Both endpoints meet this condition. Consequently $W\ge y/4-0.2(9y/4)/L^2>y/5$. [Dusart, *Estimates of some functions over primes without R.H.*, Theorem 5.2](https://arxiv.org/pdf/1002.0442#page=4)

For any real $u$, write $s=\sin(2\pi u)$ and $F(u)=(s+s^2)/2$. On $0<\{u\}<1/2$ one has $F(u)\le1$; elsewhere $F(u)\le0$. Its trigonometric expansion is
$$
F(u)=\tfrac14+\tfrac12\sin(2\pi u)-\tfrac14\cos(4\pi u).
$$
The log-weight of the suitable primes is therefore at least
$$
\sum_{y<p\le z}(\log p)F(n/p)
\ge W/4-\tfrac34(y/50)>7y/200>\log z.
$$
One prime contributes at most $\log z$. This proves the existence of two distinct suitable primes, hence of a strict witness for every $n\ge 2^{2048}$.

The two-prime proof supplies no certificate in the remaining middle interval as a whole. The endpoints above specify precisely where additional work is needed.
