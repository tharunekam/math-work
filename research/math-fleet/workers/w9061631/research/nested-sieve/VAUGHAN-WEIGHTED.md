# Vaughan residue classes for the exact registered weighted certificate

**Theorem.** For absolute $c,C>0$ and sufficiently large $X$, at most $C X\exp(-c(\log X)^{2/3})$ positive integers $n\le X$ fail the following sharpened version of the registered conclusion:
\[
  \exists x,a,b>0:\quad n<5x,\quad 3x\le n,\quad
       a\mid x,\quad b\mid x,\quad 5x-n\mid a+b .
\]
In particular these witnesses use the first disjunct of the actual weighted-divisor target, and $3x\le n$ implies its required $5x\le3n$. The associated classical ordinary three-Egyptian-fraction exception bound with exponent $2/3$ goes back to Vaughan. The argument here supplies the actual named divisors of $x$ required by the registered problem. This theorem and the companion square-root-log result have different exceptional sets: the latter controls the integers satisfying the universal common-divisor exclusion alone. [Vaughan (1970)](https://doi.org/10.1112/S0025579300002886) [Pomerance and Weingartner, Theorem 1.3 and Section 4](https://math.dartmouth.edu/~carlp/ESS-ExceptionsV9.pdf)

## An explicit transfer

Suppose positive $r,s,t$ satisfy $5rst-1\mid rn+s$. Put $k=(rn+s)/(5rst-1)>0$ and $x=stk$. Then
\[
       5rx=rn+s+k,\qquad 5x-n=(s+k)/r>0.
\]
Both $s$ and $k$ divide $x$, and the last difference divides their sum. Moreover $s,k\le x\le rx$, so $rn=5rx-s-k\ge3rx$, giving $3x\le n$. This proves the required strong certificate for every hit of Vaughan's congruence. The finite algebraic transfer, small reduced-slope disjointness, and existence of each prime residue are formalized in [VaughanWeighted.lean](VaughanWeighted.lean).

## Distinct reduced slopes

Set $S=\lfloor z^{1/16}\rfloor$ and use primes $\sqrt z<\ell\le z$. For every ordered coprime pair $1\le r,s\le S$ with $5rs\mid\ell+1$, the residue $n\equiv-s/r\pmod\ell$ gives a positive integer $t=(\ell+1)/(5rs)$ and therefore an explicit certificate. Distinct reduced pairs have different residues. Indeed equality implies $su\equiv vr\pmod\ell$ for another pair $(u,v)$. The two positive cross-products are at most $S^2<\ell$, so they are equal as integers. Uniqueness of reduced positive fractions gives $(r,s)=(u,v)$. Thus the number of marked residues is exactly
\[
  \omega_\ell=\sum_{1\le r,s\le S,\,(r,s)=1} [5rs\mid\ell+1].
\]

## Reciprocal mass with divisor weights

Write $y=\sqrt z$, and $E(t,q)=\pi(t;q,-1)-\operatorname{Li}(t)/\varphi(q)$. A given modulus $q=5rs$ has at most $\tau(q)$ ordered pairs. The weighted form of Bombieri–Vinogradov required here follows from its standard unweighted form. Uniformly in $y\le t\le z$, the moduli $q\le5S^2$ lie within $t^{1/2}/(\log t)^B$ for any fixed $B$. For such moduli, $|E(t,q)|\ll t\tau(q)/q$, by the trivial progression count and $q/\varphi(q)\le\tau(q)$. Therefore
\[
 \sum_{q\le5S^2}\tau(q)|E(t,q)|\le
  (\sum_q |E(t,q)|)^{1/2}(\sum_q\tau(q)^2|E(t,q)|)^{1/2}
  \ll_A \frac{t}{(\log t)^A}.
\]
To justify the last estimate, use Bombieri–Vinogradov in the first factor with exponent at least $2A+8$, and $\sum_{q\le t}\tau(q)^3/q\le(\sum_{j\le t}1/j)^8$ in the second. The latter follows by multiplicativity from $(e+1)^3\le {e+7\choose7}$ at every prime power. Partial summation now yields
\[
  \sum_{y<\ell\le z}\frac{\omega_\ell}{\ell}
   =(\log2)\sum_{r,s\le S,\,(r,s)=1}\frac1{\varphi(5rs)}+o(1).
\]
The right side is $\gg(\log z)^2$. In detail, the harmonic weight of all ordered pairs is $H_S^2$. Noncoprime pairs weigh at most $H_S^2\sum_{j\ge2}j^{-2}\le(3/4)H_S^2$ by a union bound. Also $\varphi(5rs)\le5rs$. The coefficient of $(\log z)^2$ in this elementary lower bound is at least $(\log2)/(20\cdot16^2)+o(1)$.

## Finishing the estimate

Each local mass is at most $S^2/y<1$. Select primes until the total mass $\lambda$ first reaches $10^{-5}(\log z)^2$. For all sufficiently large $z$ this is possible and $\lambda=10^{-5}(\log z)^2+O(1)$. Use even Bonferroni to the least even order $h\ge10\lambda$. Exactly as in the [companion proof](STRETCHED-EXPONENTIAL.md), independent CRT intersections yield the normalized main term at most $e^{-\lambda}+O(e^{-2\lambda})$. The total error from counting the CRT classes in an interval is at most $(1+z S^2)^h=\exp(O((\log z)^3))$. This gives
\[
 \#\{n\le X:\text{no displayed witness}\}\ll
   X\exp(-c_0(\log z)^2)+\exp(C_0(\log z)^3).
\]
Taking $z=\exp(\eta(\log X)^{1/3})$ with sufficiently small fixed $\eta>0$ proves the theorem. It also gives the same shape for the fraction of exceptional primes, with a smaller positive constant in the exponent. [Bombieri–Vinogradov in prime-counting form](https://pub.math.leidenuniv.nl/~evertsejh/Chapter%2011.pdf)

## Size of the first denominator

Let $d=5x-n$. The same transfer gives a sharp exact identity:
\[
            qd=n+5s^2t,\qquad q=5rst-1.
\]
Indeed $rd=s+k$ and $qk=rn+s$, so $qrd=rn+(q+1)s$. Since $r\ge1$ and $s\le S$, the correction $5s^2t=(q+1)s/r$ is at most $(q+1)S$. Therefore $qd\le2n$ as soon as $n\ge(q+1)S$. The two identities and this bound are included in the Lean file.

More generally, fix any real $0<\theta<1$. Put $\beta=\min(2\theta,1-\theta)$. There are constants $c_1,c_2>0$ such that, apart from $O(X\exp(-c_1(\log X)^\beta))$ integers $n\le X$, there are positive witnesses $x,s,k$ satisfying the sharpened target above and
\[
              0<5x-n\le n\exp(-c_2(\log n)^\theta).
\]
To see this, take $\log z=\eta(\log X)^\theta$ and retain a subset of the available primes with reciprocal mass $\lambda\asymp(\log X)^\beta$. The mass is available because $\beta\le2\theta$; the constant implicit in the choice of $\lambda$ may be chosen small. The Bonferroni order is $O(\lambda)$, so the total CRT error has logarithm $O(\lambda\log z)\le \tfrac12\log X$ after choosing constants, using $\beta+\theta\le1$. The main sieve bound is $O(Xe^{-\lambda})$. The integers $n<\sqrt X$ fit within the exceptional bound. For all larger $n$, $n\ge(q+1)S$ holds uniformly for $q\le z$, since $z^{17/16}=X^{o(1)}$. Now $q>\sqrt z$ gives $d\le2n/\sqrt z$. Taking $\theta=1/3$ gives a relative first-denominator precision of order $\exp(-c_2(\log n)^{1/3})$ alongside the $2/3$ exceptional exponent.
