# Independent audit of the near-diagonal exclusion

**Verdict.** The reviewed argument proves that every solution of $k\sigma(n)=(k+1)n+k-1$ with $k\ge3$ odd and $n=p^4q^9r^2$ for primes $p<q<r$ satisfies $(q-p)^2>p$. It also proves $(q-p-2)^2>4p$ whenever $4\mid q-p$. Both inequalities hold for all parameters in that ordering. The remaining prime gaps and McCranie’s original conjecture stay open. [Reviewed manuscript](../mccranie-residual-review-20261203/near-diagonal-exclusion.md)

| Reviewed input | SHA-256 |
| --- | --- |
| Near-diagonal exclusion | b490f8ac973b0a5f9e7cf56a7630d224f4931a50cc1e17106794494ab0518663 |
| Middle four-two remainder | 5cdcdae0c1dd3ff59e72502ab0a4b93e1714c365fd1c4c35f2cb1914d56f4c62 |
| Middle-order delta | ec2984bca2f41e80aeab5e1f36202cccd75b23274d6cee289100380619f55ef4 |

I used the established $q\equiv1\bmod12$, $k<p<q$, $k<q/2$, $N=k+1$, $0<\ell=pq-N(p+q-1)<p-N$, $0<G<5p^2/4+2/q$, and the exact defect identities below. The earlier remainder estimate uses $r>q^2$. Oddness of $d,g$ also follows directly from their definitions, since $p,q,r,k$ are odd and $N$ is even. The proof here needs neither the finite residue certificate nor a search over primes. [Remainder reduction](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/middle-four-two-remainder.md) · [Defect identities](../mccranie-residual-review-20261203/middle-order-delta.md)

## Gap congruences

Write $s=q-p\ge2$, $T=2p+s-1$ and $J=T+2-4N$. Expansion gives $TJ-s^2+1=4\ell$ and $4(p-N)=2p-s-1+J$. Hence $TJ=4\ell+s^2-1>0$, and the strict upper bound for $\ell$ gives $(T-1)(J-1)<s(s-2)$. Here $T-1>0$ and $J$ is a positive integer. At $s=2$ this would give $J<1$. If $4\mid s$ then $J\equiv3\bmod4$, so $s(s-2)>2(T-1)$. The difference of the two sides is $(s-2)^2-4p$. This proves the second claim independently of size.

Now assume $s^2\le p$. Since $s(s-2)<T-1$, the same upper bound gives $J=1$, $4N=2p+s$ and $4\ell=2p+s-s^2>p$. With $N$ even, $2p+s\equiv0\bmod8$, first forcing $s\equiv2\bmod4$. Then $q\equiv1\bmod4$ forces $p\equiv3\bmod4$ and hence $s\equiv2\bmod8$. The first positive option $s=2$ has already failed. For $s=10$, $q\equiv1\bmod3$ forces $3\mid p$, impossible for a prime $p>k\ge3$. All surviving parameters therefore satisfy $s\ge18$, $p\ge324$ and $q/p=1+s/p\le1+1/s\le19/18$.

## Exact defect bounds

Since $N=(p+q)/4<q/2$ and $d>0$, $\ell r=N(p-1)(q-1)-d<Npq$. Together with $\ell>p/4$ this gives $r<4Nq<2q^2$. The quoted bound on $G$ gives $G<3p^2/2$, as $2/q<p^2/4$. Consequently $E=(p-1)G/p^4$ belongs to $(0,3/(2p))$, and $3/(2p)\le1/216$. From $dp^4=kqr+(p-1)G$, $k<q/2$, and $r<2q^2$,

$$
0<d<(q/p)^4+1/216\le (19/18)^4+1/216
=130807/104976<3.
$$

The positive odd integer $d$ equals one. This gives $r=p^4(1-E)/(kq)$ with $0<1-E<1$. For $F=1+p+\cdots+p^4$, the identity $gq^9=kF(r^2+r+1)+(k-1)(q-1)$ gives $gq^9>kp^4r^2$. Also $g\sigma(q^9)=Np^4r^2+(k-1)q$ gives $gq^9<Np^4r^2$, since $g\ge1$ and $\sigma(q^9)-q^9\ge q^2>(k-1)q$.

Substitution in the lower bound gives $g>p^{12}(1-E)^2/(kq^{11})>2(p/q)^{12}(1-E)^2$. Since $1-E>215/216$, the resulting lower bound exceeds one by exactly

$$
2(18/19)^{12}(215/216)^2-1
=78974630249039/2213314919066161.
$$

The upper bound yields $g<(p/k)(1+1/k)(p/q)^{11}(1-E)^2<(p/k)(1+1/k)$. Since $k\ge p/2-1$, $p\ge324$ implies both $k\ge3p/8$ and $k\ge16$. Hence $g< (8/3)(17/16)=17/6<3$. The interval $1<g<3$ contains no odd integer. This argument exhausts $s^2\le p$, including equality. I independently expanded the two identities and the gap difference, and computed the three rational estimates with exact arithmetic. This is a handwritten mathematical audit.
