# A sieve for the exceptional terminal gaps

Let $p$ be the smaller positive terminal order, $g$ the positive even difference in terminal orders, and $2^J$ the positive dyadic comparator. We use the leading interval of [TerminalRootSeparation.md](../TerminalRootSeparation.md). In particular, within that interval $2^J>F_g(p)/2$, where $F_g(X)=\prod_{i=1}^{g}(X+i)$. Write $b=\gcd(g,J)$, $k=g/b$, and let $Q_{k,b}$ be the polynomial part at infinity of $F_g^{1/b}$, with monic leading term. The root comparison concerns the equality $Q_{k,b}(p)=2^{J/b}$. Excluding this equality yields the explicit local comparison in the preceding papers, subject to their leading interval and their stated small-order bounds.

At $b=1$ the consecutive factors include an odd integer greater than one. The earlier arguments handle this case, even $b$, odd $k$, $k$ with an odd prime divisor, and degrees 2 and 4. The only possible remaining phase at each $g$ has $k=2^a\ge 8$, $b=g/k$ the odd part of $g$, and $J/b$ odd. The ternary local obstruction also handles degrees 16 and 1024. These facts and the qualifications for degrees 2 and 4 are recorded in [TerminalLocalPrimes.md](../TerminalLocalPrimes.md), [EvenTerminalDoubling.md](../EvenTerminalDoubling.md), and [TerminalResidue.md](TerminalResidue.md).

**Theorem.** The number of positive even gaps $g\le X$ at which these explicit tests and the test below can still leave an exceptional phase is
$$
 O\!\left(\frac{X}{(\log X)^{29/8}}\right).
$$
For every fixed $s<21/8$, the sum of $(\log g)^s/g$ over this exceptional set converges. Through $10{,}000{,}000$ the tests below resolve every even gap. The test concerns a single step in the comparison of factorial moments. The registered arbitrary-support inequality remains open.

## Local factors at nearby multiples

For $r\mid k$, $1\le r\le k/2$, and a prime $\ell>k+1$ dividing $g-r$ or $g+r$, the coefficient identity
$$
 Q_{k,b}(p)=[z^k]\prod_{i=1}^g(1+(p+i)z)^{1/b}
$$
determines the entire polynomial modulo $\ell$. If $g\equiv r$, its value is $(\prod_{i=1}^r(p+i))^{k/r}$. If $g\equiv-r$, its value is $(\prod_{i=1}^r(p-r+i))^{k/r}$. For the identity, expand the root at $X=p+1/z$ and multiply by $z^k$. Negative Laurent powers of $X$ do not contribute to the coefficient.

Indeed, in $\mathbb F_\ell[z]/(z^{k+1})$, each full block of $\ell$ consecutive factors contributes $1-z^{\ell-1}=1$. The last $r$ factors in a full block have coefficients $p-r+1,\ldots,p$. Thus the product is represented by $r$ positive factors or the inverses of the $r$ missing factors. All principal units have exponent dividing $\ell$. Since $bk\equiv\pm r\pmod\ell$, the signed $b$-th root exponent is $k/r$ modulo $\ell$. The remaining polynomial has degree $r(k/r)=k$, so its top coefficient gives the formula. If 2 fails to be a $(k/r)$-th power modulo $\ell$, its odd powers also fail, since the corresponding multiplicative quotient has order a power of two. Zero cannot equal any power of two modulo this odd prime.

## The six forbidden congruences

For any $k=2^a\ge8$, use $r=1,2,4$ with the weaker respective tests that 2 fails to be an eighth power, a fourth power, or a square. For each successful test, two distinct classes of $b\bmod\ell$, namely $\pm r/k$, are excluded. All six potential classes are distinct since $\ell>k+1\ge9$.

Set $L=\mathbb Q(2^{1/8},i)$ and $\alpha=2^{1/8}>0$. Eisenstein and reality give degree 16, and $\zeta_8=(1+i)/\sqrt2\in L$, so this is the splitting field of $X^8-2$. Each automorphism acts on the eight numbered roots by $j\mapsto uj+t\pmod8$, where $u=1,3,5,7$ and $t$ is even for $u=1,7$ and odd otherwise. This parity follows by applying the automorphism to $\alpha^4=\zeta_8+\zeta_8^{-1}$. The 16 possibilities exhaust the Galois group. The $d$-th roots for $d=2,4,8$ are obtained by powering and reducing the root index modulo $d$. The counts of group elements fixing a root are 8, 6 and 5, respectively. They follow by checking whether $\gcd(u-1,d)\mid t$.

Write $w(\ell)$ for the number of excluded classes. Away from the ramified prime 2, Frobenius has a fixed root precisely when the polynomial has a root modulo $\ell$. The average $w$ over the Galois group is therefore $2(8+10+11)/16=29/8=\kappa$. Chebotarev’s Mertens theorem in this one fixed field, applied to its finitely many conjugacy classes, gives
$$
 \prod_{11\le\ell\le z}(1-w(\ell)/\ell)^{-1}\asymp (\log z)^\kappa .
$$
Replacing each local factor by $(1-1/\ell)^{-w(\ell)}$ changes the product by bounded positive factors, since $w\le6$ and $\sum\ell^{-2}<\infty$. [Arango-Piñeros, Keliher and Keyes, Theorem A](https://arxiv.org/pdf/2103.14747)

## Uniform count over the root order

Fix $k$ and count $b\le B$, allowing all integers for an upper bound. Sieve the primes $k+1<\ell\le z$ with $w(\ell)>0$. For squarefree products of these primes, extend $w$, $a(\ell)=w(\ell)/\ell$, and $h(\ell)=a(\ell)/(1-a(\ell))$ multiplicatively, including the value 1 at 1. Let $G(D)=\sum_{d\le D}h(d)$ over those products. By CRT the forbidden residue condition at every prime of $d$ holds for $B a(d)+O(w(d))$ integers through $B$.

Choose real sieve weights, supported on these $d\le D$, by the triangular equations
$$
 y_m=\sum_{m\mid d}a(d)\lambda_d=\mu(m)h(m)/G(D).
$$
Möbius inversion gives $\lambda_1=1$ and $|\lambda_d|\le h(d)/a(d)\le d$. For the first bound, invert at $d$, write the multiple as $dn$, and majorize the resulting sum of $h(n)$ by $G(D)$. The squared sum of the weights over $d$ whose forbidden conditions hold majorizes the sifted indicator. Its main coefficient is
$$
 \sum_{d,e}\lambda_d\lambda_e a([d,e])
 =\sum_m y_m^2/h(m)=1/G(D),
$$
using $1/a((d,e))=\sum_{m\mid(d,e)}1/h(m)$. Its total error is $O(D^6)$, since $w([d,e])\le w(d)w(e)$, $w(d)\le d$, and $\sum_{d\le D}d^2=O(D^3)$.

Set $D=B^{1/8}$, $z=D^\eta$ for a sufficiently small positive absolute $\eta$. Independent selections of the sieving primes with probabilities $a(\ell)$ give product $d$ with mass proportional to $h(d)$. Their expected $\log d$ is at most $6\sum_{\ell\le z}(\log\ell)/\ell\ll\log z$ by Chebyshev’s estimate and partial summation. Choose $\eta$ so this is at most $\tfrac12\log D$ for large $B$. At least half the mass then has $d\le D$. The Mertens product above yields
$$
 E_k(B)\ll B\left(\frac{\log(k+2)}{\log(2B)}\right)^\kappa + B^{3/4}.
$$
If $z\le k+1$, the trivial bound $B$ suffices after increasing the absolute constant. For $k\le\sqrt X$ sum the inequality over dyadic $k$, using $B=X/k$ and the convergence of $\sum_a (a+1)^\kappa/2^a$. For larger $k$, the gaps are multiples of the smallest power of two exceeding $\sqrt X$, so there are at most $\sqrt X$ of them. This proves the count. Partial summation proves the logarithmically weighted convergence.

## Stronger exponents at larger 2-parts

For any **fixed** $m\ge3$, restrict to $2^m\mid g$. At the possible difficult phase $k=2^{\nu_2(g)}$, the shifts $r=1,2,\ldots,2^{m-1}$ ranging over powers of two give $2m$ distinct candidate classes. The same proof, in the fixed splitting field of $X^{2^m}-2$, gives the bound $O_m(X/(\log X)^{\kappa_m})$, with
$
 \kappa_m=2\sum_{j=1}^m(1-f_j),\qquad
 f_1=\tfrac12,\quad f_2=\tfrac38,\quad
 f_j=\tfrac14+\sum_{s=3}^{j-1}2^{1-2s}+2^{2-2j}\quad(j\ge3).
$
In particular $\kappa_m=17m/12+O(1)$. The constants in the counting estimate may depend on $m$.

To see this, let $K=\mathbb Q(\zeta_{2^j})$ for $j\ge3$. It contains $\sqrt2$ and does not contain the positive fourth root of 2, whose field is nonnormal over $\mathbb Q$ and hence cannot be a subfield of the abelian extension $K$. For $\alpha=2^{1/2^j}$ the extension $K(\alpha)/K$ is Galois and its group injects by $\sigma\mapsto\sigma(\alpha)/\alpha$ into the $2^{j-1}$ roots of unity fixing $\alpha^{2^{j-1}}=\sqrt2$. If its order were smaller, the group would fix $\alpha^{2^{j-2}}=2^{1/4}$. Thus the affine actions $(u,t)$ on indices modulo $2^j$ exhaust all odd $u$ and all shifts $t$ whose parity is prescribed by the action of $u$ on $\sqrt2$. The fraction $f_j$ that fixes a root has three contributions. All $u\equiv7\bmod 8$ work, of proportion $1/4$. For $3\le s<j$, the proportion with $\nu_2(u-1)=s$ equals $2^{-s}$ and the fraction of even shifts divisible by $2^s$ is $2^{1-s}$. Finally $u=1,t=0$ contributes $2^{2-2j}$. The limit is $f_j\to7/24$. This yields the claimed exponent by the preceding argument, retaining truncated-power tests of orders $2^m/r$ for every larger $k$.

## Four root-order classes in degree eight

For $k=8$, an unresolved odd $b$ must satisfy
$
 b\equiv359,\ 721,\ 1979,\ \text{or }2341\pmod {2700}.
$
The root-prime test already treats $3\mid b$ or $5\mid b$. At the remaining unit classes, computing the image of the truncated root as in the next section leaves $b\bmod27$ in $\{2,4,5,8,19,22,23,25\}$ and $b\bmod25$ in $\{2,4,7,9,16,18,21,23\}$. These moduli suffice. Changing $b$ by 27 adds 216 linear factors at 3. They contribute $(1-z^2)^{72}=1$ in degree at most 8 over $\mathbb F_3$. Changing $b$ by 25 adds 200 factors at 5, contributing $(1-z^4)^{40}=1$ in the same truncation. The corresponding root exponents agree modulo 9 and 25, respectively.

Consider all six positive odd numbers $N=2b\pm1,4b\pm1,8b\pm1$. If any prime divisor $\ell>9$ has $(2/\ell)=-1$, the neighboring-factor test excludes the root phase. Consequently the Jacobi character $(2/N)$ must equal $(-1)^{\nu_3(N)+\nu_5(N)}$ for each $N$. The character equals $-1$ precisely at $N\equiv3,5\bmod8$. On the allowed root classes above, every such $N$ has $\nu_3(N)<3$ and $\nu_5(N)<2$. This makes all six tests periodic modulo $4\cdot27\cdot25=2700$ in the odd parameter $b$. The verifier tests the full period and gives the four residues displayed above.

## Complete finite comparison through ten million

The accompanying program checks each of the five million even gaps exactly once. It computes the maximal phase by removing all factors of two from $g$. Within the previously unresolved phases it tests a prime of the root order with $\ell-1\mid k$, then the three uniform shifts, then every dyadic shift $r\le k/2$, then both ternary Lucas residues of [TerminalResidue.md](TerminalResidue.md). The latter formula and density argument are due to the midpoint worker. The tests leave eight gaps, all of degree 8.

For those eight, the verifier computes $Q_{k,b}(p)\bmod\ell$ on every residue of $p$ for $\ell=5$ or 11. For each tested prime with $\ell\nmid b$, all principal units modulo $z^{k+1}$ have exponent dividing the least power $\ell^v>k$, by Frobenius. Thus the inverse of $b\bmod\ell^v$ computes the genuine root even when $\ell\le k$. Each complete block contributes $1-z^{\ell-1}$. None of the eight images meets the odd powers of two for its certified prime. Separately, 284 small prime/shift rows check the local formula by directly expanding the original polynomial and extracting its root coefficients, testing all 18,680 possible input residues.

Run `node verify-neighbor-gaps.cjs` and compare with [neighbor-gap-census.json](neighbor-gap-census.json). The arithmetic replay certifies the displayed finite assertions. The asymptotic estimate also uses the published Chebotarev Mertens theorem.
