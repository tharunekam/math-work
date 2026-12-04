# A prime factor distinguishing the two blocks

There is an absolute $d>0$ with the following property. For all sufficiently large $k$, all integers $m\ge n+k, n\ge0$ satisfying
\[
              \log m\le d\frac{(\log k)^{3/2}}{\sqrt{\log\log k}}        \tag{1}
\]
admit a prime which divides a member of $(m,m+k]$ and no member of $(n,n+k]$. Consequently even containment of the later block's prime factors in the earlier block's prime factors has only finitely many exceptions under (1). The same conclusion holds for equal LCMs. The proof supplies an absolute positive constant in terms of the constant in a published estimate; no numerical value of $d$ or starting threshold is asserted.

## Distribution for reciprocals of primes

Fix $1\le a<b\le 2a$ and let $P\to\infty$. Suppose $|T|/P\to\infty$ and
\[
                    \log|T|\le 2d(\log P)^{3/2}/\sqrt{\log\log P}.      \tag{2}
\]
For $d$ sufficiently small absolutely,
\[
            \frac{1}{\pi(bP)-\pi(aP)}
            \sum_{aP<p\le bP} e(T/p)\longrightarrow0,\qquad
            e(z)=\exp(2\pi iz).                                          \tag{3}
\]
This holds for real $T$, and conjugation reduces to $x=|T|$. We establish it in three ranges.

* For $F=x/P\le(\log P)^{20}$, the classical strong prime number theorem $\vartheta(z)=z+O(z\exp(-c\sqrt{\log z}))$ and partial summation replace the sum weighted by $\log p$ by $\int_{aP}^{bP} e(x/t)\,dt$ with error $O_{a,b}(P(1+F)\exp(-c'\sqrt{\log P}))=o(P)$. Integration by parts bounds the integral by $O_{a,b}(P/F)=o(P)$.
* For $(\log P)^{20}<F$ and $x<P^{6/5}$, Granville and Ramaré [1, Theorem 9′, author PDF p. 6] bound the von Mangoldt sum over $y<n\le y'\le 2y$ by $5y(y/x)^{1/4}(\log(16y))^{5/2}$, if $x\ge y\ge2x^{2/3}$. At $y=aP$, $y'=bP$, both conditions hold for large $P$. The bound is $o(P)$, and prime powers of exponent at least two have total weight $O_{a,b}(\sqrt P(\log P)^2)$.
* For $x\ge P^{6/5}$, use [1, Lemma 5.1, author PDF p. 18], attributed there to J. W. Sander [2]. With $J=1$ and fixed $\epsilon=1/100$, there is $c_*>0$ such that for $y\le x$ and each fixed $0<\sigma<1$, the number of primes $p\le y$ with $\{x/p\}<\sigma$ is $\sigma\pi(y)$ plus
\[
    O\left(\left[y\exp\left(-c_*\frac{(\log y)^3}{(\log x)^2}\right)
                   +y^{3/2+\epsilon}x^{-1/2}\right](\log x)^4\right).
\]
At both $y=aP,bP$, the second summand before the logarithm is $O_{a,b}(P^{0.91})$. For large $P$, (2) gives $\log x\le(\log P)^2$. Since $a\ge1$, the exponential in the first summand is at most $(\log P)^{-c_*/(4d^2)}$. Choose $0<d<\sqrt{c_*/48}$, so the resulting error is $o(P/\log P)$. Subtract the two prefix counts and use the prime number theorem. The fractional parts over this prime band converge in distribution to the uniform measure on the unit circle, which gives (3).

In the first two ranges, $\log p=\log P+O_{a,b}(1)$ and $\pi(bP)-\pi(aP)\sim (b-a)P/\log P$. The weighted $o(P)$ bound therefore gives the unweighted average (3). This also justifies the transitions when a sequence switches among the three ranges.

## Excluding prime-support containment

Suppose infinitely many triples subject to (1) have every later prime factor also somewhere in the earlier block. The length must tend to infinity along a subsequence because the height at each length is bounded. The later block is prime-free because an actual prime in it exceeds every earlier term. By the ordinary prime number theorem, $m/k\to\infty$: on a bounded-ratio subsequence one could pass to $m/k\to r\in[1,\infty)$, where $\pi(m+k)-\pi(m)\sim k/\log k$.

Pass to a subsequence on which each of the countably many ratios $|h_1m+h_2n|/k$, for $h\in\mathbb Z^2\setminus\{0\}$, has a limit in the compactified interval $[0,\infty]$. We will always use (3) with $P=k$, on fixed bands. Every fixed nonzero linear combination, including fixed rational multiples, is bounded above in absolute value by $C m$; this obeys (2) for large $k$ whenever it diverges relative to $k$.

If $n/k$ has finite limit, choose an integer $C\ge8$ with $Ck>n+k$ eventually. The fractional parts $\{-m/p\}$ for $Ck<p\le (C+1)k$ are equidistributed by (3) and the Fourier criterion, since each nonzero fixed multiple of $m$ diverges relative to $k$. Choose a prime with fractional part in $(1/(4(C+1)),1/(2(C+1)))$. Its least residue $(-m\bmod p)$ belongs to $[1,k]$. The prime itself exceeds all earlier entries, a contradiction.

We may now suppose $n/k\to\infty$. If all the integer linear combinations diverge relative to $k$, then the pairs $(\{-m/p\},\{-n/p\})$ for $2k<p\le3k$ are jointly equidistributed by (3) in each nonzero Fourier mode. The open rectangle $(1/8,1/4)\times(5/8,3/4)$ has positive area. The corresponding least residues satisfy $0<(-m\bmod p)<k<(-n\bmod p)$, giving the required prime.

Otherwise a primitive fixed linear combination $D=vm-un$ has $|D|\le D_0 k$ on the subsequence. Since $m>n$, $n/k\to\infty$, and $m/k\to\infty$, its coefficients have opposite signs and we can take $u\ge v\ge1$. Take an integer $C\ge16(D_0+2)$ and use the prime band $Ck<p\le(C+1)k$. If $u=v=1$, all differences of later and earlier terms lie in $[1,(D_0+1)k]$, hence are strictly less than $p$. Any prime in this band hitting the later block cannot hit the earlier block, and the one-dimensional equidistribution of $\{-m/p\}$ furnishes such a prime as above.

If $u\ge2$, choose $j\in\{0,\ldots,u-1\}$ with $vj\equiv\lfloor u/2\rfloor\pmod u$. This is possible by coprimality, and $j\ne0$. The fractional parts $s=\{-m/(up)\}$ in our band are equidistributed by (3) for each fixed multiple of $m/u$. In particular we may choose one with
\[
        s=j/u+z,\qquad
        \frac{1}{4u(C+1)}<z<\frac{1}{2u(C+1)} .
\]
This open arc lies in $(0,1)$. Now $\{-m/p\}=uz$ is positive and less than $k/p$. Since $-n/p=v(-m/(up))+D/(up)$, the earlier fractional part is the class of
\[
             \frac{\lfloor u/2\rfloor}{u}+v z+\frac{D}{up} .
\]
Its first term is in $[1/3,1/2]$, while $0<vz<1/(2(C+1))$ and $|D|/(up)\le D_0/(uC)<1/16$. Thus the displayed number already lies in $(1/4,3/4)$, exceeding $k/p\le1/C$. This prime divides a later term but no earlier term. All possible subsequences lead to a contradiction, proving the theorem.

## Uniform multiplicity of the distinguishing primes

There exist absolute constants $C_0>1,\rho>0$ such that, for all sufficiently large $k$ and every pair in (1), at least $\rho k/\log k$ primes in $(k,C_0k]$ divide a later term and no earlier term. The proof gives no numerical values for $C_0,\rho$.

If this failed, one could take integers $k_j\ge j$ and admissible pairs for which fewer than $k_j/(j\log k_j)$ such primes lie in $(k_j,jk_j]$. After subsequence selection, if $m/k$ has a finite limit, the ordinary prime number theorem gives $(1+o(1))k/\log k$ primes in $(m,m+k]$, all within the tested band for large $j$. If $m/k\to\infty$, use precisely the cases above. In each case the chosen open arc or rectangle has fixed positive length or area. The prime number theorem and equidistribution thus furnish at least $c k/\log k$ distinguishing primes, for a fixed $c>0$ on the selected subsequence. Their band is contained in $(k,jk]$ eventually. In either case this contradicts the construction.

## Scope and literature

Erdős posed the disjoint equal-LCM question in *Mathematics Magazine* 52 (1979), p. 67, item 2. Also in 1979, in the distinct article [3, p. 78], he asked whether two disjoint blocks with the same set of prime factors can occur only finitely often over $k>2$. The present proof gives finiteness in region (1) even for one-way containment. It leaves general finiteness of equal prime supports and all-heights nonexistence of equal LCMs open.

The theorem of van Doorn and Tang [4, Theorem 1.1] assures that one block has a prime divisor between $k$ and $k+3k^\theta$ in a larger height region. That theorem allows the prime to divide an arbitrary earlier block as well. Granville and Ramaré [1] study squarefree binomial coefficients. Their joint fractional parts have the single numerator $x$ and denominators $p,p^2,\ldots,p^J$. Here fixed Fourier combinations of *two starts* and the near-rational alternatives distinguish two blocks. These comparisons identify the particular statements checked; they do not establish a historical priority claim.

1. A. Granville and O. Ramaré, *Explicit bounds on exponential sums and the scarcity of squarefree binomial coefficients*, Mathematika 43 (1996), 73–107, Theorem 9′ and Lemma 5.1. https://doi.org/10.1112/S0025579300011608
2. J. W. Sander, *Prime power divisors of binomial coefficients*, J. Reine Angew. Math. 430 (1992), 1–20.
3. P. Erdős, *Some unconventional problems in number theory*, Acta Math. Acad. Sci. Hungar. 33 (1979), 71–80. https://doi.org/10.1007/BF01903382
4. W. van Doorn and Q. Tang, *Consecutive integers free of certain prime factors*, arXiv:2606.19863v2, November 2026. https://arxiv.org/pdf/2606.19863
