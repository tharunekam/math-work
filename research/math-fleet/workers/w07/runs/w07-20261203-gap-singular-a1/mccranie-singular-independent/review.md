# Independent audit of the singular middle-order exclusion

**Verdict.** The [frozen manuscript](../mccranie-residual-review-20261203/middle-singular-exclusion.md) proves $q\nmid 2r+1$ for every putative solution $n=p^4q^9r^2$ with primes $p<q<r$ and odd $k\ge3$. This excludes an entire root class of the middle-order congruence. Primes $q$ giving a simple root remain possible. The unrestricted conjecture stays open.

| Author's input | Reviewed SHA-256 |
| --- | --- |
| Manuscript | b80373b2c33bf5285e22b5cb9a0a8cd99185b001ab6093273f63539cd49e7fe0 |
| Finite checker | a759f15e50bd3e3db4c89df27a803c657bf17e9a1e021d6b61d6f4c2563ba5c5 |
| Recorded checker output | 367dcc1c25ce86139d8bf720ddd9a87d15a0b2bc2fe0a1797b43d3117bc10437 |

## Sign split and negative case

I used the established $0<s=\ell<p-N$, $q<p^{5/4}$, $q\equiv1\bmod12$, $0<E<1/(3p)$, $0<\theta<2/(sq)$ and the defect identities cited in the source. The current proof concerns actual Euler solutions. In that setting $q\nmid kF$, since otherwise $kF(r^2+r+1)+(k-1)(q-1)\not\equiv0\bmod q$, contrary to its equality to $gq^9$. Thus $q\mid 2r+1$ is exactly the singular-root criterion for the quadratic in $r$. [Base reduction](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/middle-four-two-remainder.md) · [Defect bounds](https://github.com/tharunekam/math-work/blob/6fa2c2fba5cef9b5629b095751eac376e5019157/research/math-fleet/workers/w07/runs/w07-20261203-mccranie-remainders-a1/mccranie-residual-review-20261203/middle-order-delta.md) · [Remainder estimate](https://github.com/tharunekam/math-work/blob/6fa2c2fba5cef9b5629b095751eac376e5019157/research/math-fleet/workers/w07/runs/w07-20261203-mccranie-remainders-a1/mccranie-residual-review-20261203/middle-order-largest-prime-gap.md) · [Single-modulus test](https://github.com/tharunekam/math-work/blob/125bb2765471b05053d04db3cd18065f3c9a8e88/research/math-fleet/workers/w07/runs/w07-20261203-euclidean-finiteness-a1/mccranie-residual-review-20261203/middle-single-modulus.md)

Since $2N-p=[p(q-p+1)-2s]/(p+q-1)>0$, $u=p-N<p/2$. From $N(p-1)=uq-s$ and $sr+d=N(p-1)(q-1)$ follows $s(r-1)+d=q[u(q-1)-s]$. Hence $q\mid2r+1$ implies $q\mid 2d-3s$. The quotient $t$ is odd, and $t>-3/2$ since $0<s<p/2<q/2$ and $d>0$. Thus its only negative possibility is $-1$.

Then $s>q/3$ implies $r<3Np$, $x=q/p<3/2$ and $d<3\lambda vx+1/(3p)$ with $v=N/p<x/(1+x-1/p)$ and $\lambda=v-1/p$. For $p\ge100$, these give $v<1.5/2.49<0.603$, hence $d<3$ and $d=1$ by oddness. For $x\le1.1$ one gets $v<1.1/2.09<0.527$ and $d<3(0.527)^2(1.1)+1/300<1$. For $x>1.1$ the equality $d=1$ gives $r<p^4/(kq)$, while $\lambda>0.49$, $N/k<50/49$ and $gq^9<Np^4r^2$ imply $g<(50/49)(100/49)(10/11)^{11}<1$. These strict bounds exclude all $p\ge100$ in this sign.

## Uniform positive-$t$ estimates

In $\eta(1+B/(sp^4))=(1-1/p)(1-1/q)-E/(Npq)$, both correction terms in the source are $<1/(4p)$ for $p\ge100$. This gives $1-3/p<\eta<1$. Writing $f=F/p^4$ gives $1<f<1+2/p$. Substituting into $d=Br/p^4+E$ gives $st=2\lambda vx\eta+s(2E-3s)/q<2x$. The upper bound alone holds down to $p=5$, using only $\eta<1$ and the sign of $2E-3s$.

The exact formula for $G$ gives $G<2.2s^2/x$, since $\lambda/v^2<2$, $\theta x/s^2<2/(ps^3)$ and $2(1.02)/0.97^2+0.02<2.2$. Put $D_0=Br/p^4$. Expanding $\lambda_0=tG/(2s)=(d-3s/2)G/(sq)$ gives the leading term $\lambda(k/N)f/\eta$ and the three corrections $-3G/(2q)$, $D_0\theta/(sq)$ and $EG/(sq)$. The leading difference is within $5.2/p$ because $1-2/p<k/N<1$ and $(1+2/p)/(1-3/p)<1+5.2/p$. The correction magnitudes are below $13.2/p$, $2.03/p$ and $0.03/p$, respectively. In particular $D_0<(tq+3s)/2$ gives the middle bound by $t<2x/s$ and $3/(sq^2)\le3/(100p)$. Their sum is below $21/p$.

The exact identity $x(1-\lambda)=v+(x-v)/p+s/p^2$ follows from $uq=N(p-1)+s$. In $2st(1-\lambda)-4\lambda^3$ its three errors are bounded by $20/p$, $4.08x/p$ and $24x/p$, using $|v-\lambda|=1/p$, $1-\eta<3/p$ and $s<2x$. Replacing $\lambda$ by $\lambda_0$ in $2st(1-\lambda)$ adds at most $84x/p$. This verifies the stated bound $|tJ-4\lambda^3|<133x/p$.

For $p\ge100000$, $x/p<p^{-3/4}<1/5600$, so $4(0.49)^3-133/5600>0$ and $4+133/5600<5$. Both $t$ and $J=2s-tG$ are odd, so their positive product is $1$ or $3$. This also ensures $0<\lambda_0<1$. The derivative bound $|(4y^3)'|\le12$ on $[0,1]$ makes the final error $<133/5600+252/100000<0.03$. For $(t,J)=(1,1),(3,1),(1,3)$ the adjacent odd values of $s$ bracketing the monotone crossing are respectively $(1,3),(5,7),(15,17)$. The smallest exact distance from the target integer at these endpoints is $313/9826>0.03$, at $(t,J,s)=(1,3,17)$. This excludes every positive odd $s$. [Independent exact cube comparisons](verify.py)

## Independent finite certificate

The original congruence multiplied by four and reduced modulo $q^2$ gives the necessary divisibility $q^2\mid3kF+4(k-1)(q-1)$ because $(2r+1)^2$ vanishes modulo $q^2$. For $5\le p<100000$, $q<18p$ follows from $q<p^{5/4}$ and $18^4>100000$. Checking a superset with only the bound $q<18p$ is valid. For $p\ge100$ only positive $t$ remains and $s<2q/p<36$ is necessary. For smaller $p$ both signs are included.

The author divides $p(p-1)$ by each eligible odd $u$ to recover $q,s$. Its nonzero-remainder test is necessary since $0<s<u$ and $u(q+p-1)=p(p-1)+s$. The starting point rounds up strictly from $p(p-1)/(19p-1)$ and then to the next admissible odd value. The last value includes all $u<p/2$ since $p$ is odd. The sieve covers the full half-open interval for $q$.

My replay reverses the enumeration. For each prime $p$ and eligible odd $s$, it factors $p(p-1)+s$ and visits its positive divisors $u$ with $s<u<p/2$. Each $u$ determines $q$ and $k$ exactly. This covers the necessary candidates without the author’s broad scan over $u$. It used 172,470 inputs $(p,s)$, yielded 2,823 distinct candidate quadruples, and found zero even satisfying divisibility by $q$. In particular none meets the required $q^2$ test. The program uses Python integers and SymPy divisor and primality algorithms. [Independent checker](verify.py) · [Recorded output and candidate digest](verify.log)
