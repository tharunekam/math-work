# Simultaneous cumulant positivity outside finitely many rectangles of fixed rank

The December 3 W08 analysis had already established a stronger quantitative conclusion. In every positive order cumulants are positive once the larger side is at least $1024k^4$, with threshold $1024k^3$ when the smaller side equals $k$. The December 4 audit supplied the path estimate and checked both endpoints. Those thresholds imply the finite-exception statement below. The present argument gives an independent derivation from Wästlund’s limiting polynomials. [W08 source](https://github.com/tharunekam/math-work/blob/c553f8934821ffbee3e332ab45d1e6b2c5a12ac5/research/math-fleet/workers/w08/runs/20261203T2155Z-resume/wastlund/analytic/rectangular-positive-cumulants.md) · [Independent audit of the two thresholds](https://github.com/tharunekam/math-work/blob/a00fe06841c40cc826f974d8b40b4fc6578be442/research/lefttosolve/arxiv-2602.07563/reviews/20261204-46723-intake/wastlund-prior-review/rectangular-review.md).

For every fixed \(k\ge1\), only finitely many feasible integer pairs \(m,n\ge k\) can have **any** nonpositive cumulant of the minimum exponential \(k\)-matching cost. The assertion is uniform in the positive integer order of the cumulant. It is a consequence of Wästlund’s finite recurrence and one-side limiting numerator and denominator, together with convergence on a disk larger than the unit disk after removal of the exact unit pole. The global assertion for unrestricted rectangles and ranks is Wästlund’s Conjecture 10.

Write \(Y=(mn/k)C_{k,m,n}\), with moment generating function \(M(z)\) normalized by \(M(0)=1\). Positive scaling preserves the signs of all cumulants. Rank one is immediate because \(Y\) is a rate-one exponential.

## A uniform coefficient estimate

Suppose a family of normalized rational transforms admits a factorization
\[
 M(z)=(1-z)^{-s}D(z),\qquad s\ge1.
\]
Assume that on some closed disk \(|z|\le R\), \(R>1\), the analytic \(D\) tend uniformly to \(D_\infty(z)=\prod_\ell(1-b_\ell z)^{-1}\) with \(0\le b_\ell<1/R\). An empty product is allowed. This product is bounded away from zero there. For all sufficiently late members, \(D/D_\infty\) is uniformly close to one, so its principal logarithm is analytic and \(\varepsilon=\sup_{|z|\le R}|\log(D/D_\infty)|\) tends to zero. Cauchy's estimate then gives, for every \(p\ge1\),
\[
 \left|\frac{\kappa_p(Y)}{(p-1)!}
          -s-\sum_\ell b_\ell^p\right|\le \varepsilon\,p R^{-p}.
\]
The finite number \(B_R=\sup_{p\ge1}pR^{-p}\) is independent of the rectangle. Taking \(\varepsilon B_R<s\) proves strict positivity simultaneously at every order. The logarithm is used only after deflating: the original transform itself has a pole at \(z=1\).

## Rectangles with both sides large

Fix \(1<R<k/(k-1)\). The distributional estimate in [MatchingLaw.md](MatchingLaw.md) implies uniform convergence on this disk for \(D(z)=(1-z)M(z)\), with \(s=1\) and \(b_\ell=\ell/k\), \(1\le\ell<k\). Thus there is a common \(B(k)\) such that all orders are positive whenever \(m,n\ge B(k)\).

## One side fixed, including the boundary \(n=k\)

Fix \(n\ge k\) and let \(m\to\infty\). Wästlund’s representation writes the normalized transform with a numerator and denominator polynomial of bounded degree at fixed \(k\). The denominator is
\[
 Q_m(z)=\prod_{0\le j<i\le k}(1-\alpha_{ij}(m)z),\qquad
 \alpha_{ij}(m)=\frac{(i-j)mn}{k(m-j)(n-k+i)}.
\]
The coefficientwise limits of the numerator and denominator are the respective products in his equation (48). The numerator tends to the product of the limiting factors with \(j\ge1\). The denominator tends to all limiting factors, whose parameters are
\[
 \beta_{ij}=\frac{(i-j)n}{k(n-k+i)}.
\]
We distinguish the exact unit factors before using compact-disk convergence.

* If \(n>k\), the only limiting parameter equal to one is \(\beta_{k0}\). For \(i<k\), the inequality \(in<k(n-k+i)\) is equivalent to \((k-i)(n-k)>0\), and an index \(j>0\) further reduces the parameter. The finite factor \(\alpha_{k0}(m)=1\) is exact for every \(m\). Set \(s=1\).
* If \(n=k\), every \(\beta_{i0}=1\) and every \(\beta_{ij}=(i-j)/i<1\) for \(j>0\). All \(k\) factors \(\alpha_{i0}(m)=1\) are exact already on each finite rectangle. Set \(s=k\).

Choose \(R>1\) sufficiently close to one that \(R\beta_{ij}<1\) for every remaining parameter after these exact \(s\) factors have been deleted. The reduced denominator \(Q_m/(1-z)^s\) converges coefficientwise to a polynomial bounded away from zero on \(|z|\le R\). The numerator also converges coefficientwise, so \(D_m=(1-z)^sM\) converges uniformly there. The limiting \(j\ge1\) factors cancel between the two polynomials on this disk. The remaining limit is
\[
 D_\infty(z)=\prod_{\substack{1\le i\le k\\\beta_{i0}<1}}
                     (1-\beta_{i0}z)^{-1}.
\]
It is the empty product when \(n=k\). The uniform coefficient estimate applies. This shows that for every fixed \(k,n\) all sufficiently large \(m\) have positive cumulants at **all** orders. The same statement holds with the side lengths reversed.

Finally, outside the both-sides-large region at least one side belongs to the finite set of integers \(k\le n<B(k)\). Each such strip has finitely many potentially exceptional values of the other side. Their finite union proves the claim.

## Attribution and remaining scope

Wästlund’s [*Moment generating functions in combinatorial optimization: Bipartite matching*](https://arxiv.org/abs/2602.07563) states cumulant positivity as Conjecture 10 and zero-freeness as Conjecture 11. Proposition 13 relates these conjectures. Proposition 16 proves a finite-exception statement for zero-freeness at each fixed rank, using coefficientwise convergence in equations (42)–(48). This argument reuses the limiting polynomials, removes the exact unit factors, and applies one coefficient estimate uniformly in the cumulant order. It gives no explicit enumeration of the exceptional finite boards, and it does not impose a bound on the possible rank of an exception.
