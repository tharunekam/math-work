# A uniform exterior zero-free region and a half-plane count

Let \(F(u)=\mathbb E\exp(uY)\) near zero, \(Y=(mn/k)C_{k,m,n}\), with the usual rational continuation. Write \(P\) for its original cleared numerator, including common factors with the original denominator. For every pair of integer dimensions \(m,n\ge k\ge1\), every zero of \(P\) satisfies
\[
                   |u|<12k^2.
\]
Consequently the reciprocal numerator eigenvalues have modulus greater than \(1/(12k^2)\). Moreover the **entire closed half-plane** \(\Re u\le1\) contains at most \(O(k\log(2k))\) numerator zeros, with multiplicities. Equivalently at most that many reciprocal eigenvalues are on or outside the circle of diameter \([0,1]\). The conjecture would exclude roots in the open disk centered at zero of radius one.

## The leading coefficient of the negative real transform

Put \(R=mn/k\), and denote the family of all size-\(k\) matchings by \(\mathcal M\). For a matching \(M\), let \(X_M\) be its cost in the original iid exponential board. At \(s>0\) the physical transform on the negative real axis is the expectation of the maximum of \(Z_M=e^{-sR X_M}\). For any finite family of nonnegative numbers the difference between its sum and maximum lies between zero and the sum over unordered pairs of their minima. Distinct members of \(\mathcal M\) use at least \(k+1\) edges in their union, and
\[
 \mathbb E\min(Z_M,Z_N)\le \mathbb E\sqrt{Z_MZ_N}
   \le (1+sR/2)^{-|M\cup N|}.
\]
Each distinct edge in the union appears with coefficient at least \(sR/2\), and the edge costs are independent. Since each \(\mathbb E Z_M=(1+sR)^{-k}\), we obtain for each fixed board
\[
 A_0:=\lim_{s\to\infty}s^k F(-s)=|\mathcal M|R^{-k}>0,
 \qquad s^kF(-s)\le A_0\quad(s>0).
\]
The limit needs no uniform estimate on the number of overlapping pairs. The upper bound holds uniformly and uses the same leading coefficient.

## Bounding all higher positive path terms

In the [death-process representation](queue-cayley.md), a path of probability \(p\) has \(L\) positive holding scales. The bounds \(k\le L\le2k-1\) follow by counting one positive holding at every birth stage, and at most one extra before a following positive holding for each of the first \(k-1\) particle deaths. More explicitly, with \(D\) deaths and \(E\) exits from a stage at zero population, \(L=k+D-E\) when the last stage has a finite horizon. If \(D=k\), all particles have died and at least the final horizon exits at zero; if \(D<k\), the upper bound is immediate. At an infinite last horizon, append a costless exit when its population reaches zero, giving the same count. At a positive state with current population \(q\) at stage \(i\), the scale is
\[
 \alpha=\frac{mn\,q}{k(m-i+q)(n-k+i)}\in[1/k,1].
\]
For its lower bound use \(q\ge1\), \(q\le i\), \(m-i+q\le m\) and \(n-k+i\le n\). The upper bound uses \(q/(m-i+q)\le i/m\), then \(ni\le k(n-k+i)\).

Group the path weights \(p\prod\alpha^{-1}\) by \(L=k+j\), writing \(A_j\) for their sums. The group at \(j=0\) equals the physical \(A_0\) just computed, by multiplying the finite path expansion of \(F(-s)\) by \(s^k\) and taking \(s\to+\infty\). For \(s>0\) every correction product satisfies
\[
 \prod(1+(s\alpha)^{-1})^{-1}\ge \exp(-2k^2/s),
\]
so the preceding physical upper bound gives the coefficient majorant
\[
             \sum_{j\ge0}(A_j/A_0)s^{-j}\le \exp(2k^2/s).
\]

For a complex \(s\) with \(v=|s|\ge12k^2\), put \(x_h=1/(s\alpha_h)\) along one path. Then \(|x_h|\le1/2\), and the absolutely convergent product of geometric series gives
\[
 \left|\prod_h(1+x_h)^{-1}-1\right|
 \le \prod_h(1-|x_h|)^{-1}-1\le e^{4k^2/v}-1 .
\]
In particular each correction product has modulus at most \(e^{4k^2/v}\). Using the difference estimate on the leading group and the absolute estimate on all later groups yields
\[
 \left|\frac{s^kF(-s)}{A_0}-1\right|
 \le (e^{4k^2/v}-1)+e^{4k^2/v}(e^{2k^2/v}-1)
 =e^{6k^2/v}-1<1 .
\]
The original denominator has roots \(1/\alpha\in[1,k]\); hence clearing it introduces no zeros in this exterior domain. In conjunction with the known triangular denominator of degree \(k(k+1)/2\), the nonzero coefficient \(A_0\) also gives numerator degree exactly \(k(k-1)/2\).

## Counting the closed half-plane

The [tilted Jensen bound](dyadic-closed-disk-zero-count.md) gives at most
\[
 (4k-2)\log7/\log(3\sqrt3/4)
\]
transform zeros on each half-annulus \(r/2\le|1-u|\le r,\ \Re u\le1\), uniformly for **every** \(r>0\). All denominator roots in this half-plane are confined to \(u=1\). For \(r_*=1/[20k^2(1+\log k)]\), the partial rectangle and singly saturated strips in that proof give nonvanishing on the whole intersection of the half-plane and \(|1-u|\le r_*\), and the [bilateral cap](TWO_SIDED_SQUARE_CAP.md) gives it for the square. Alternatively the independent [cleared-polynomial Jensen bound](independent-review/CLOSED_DISK_LOCAL_JENSEN.md) counts at most \(8k\) zeros in the entire central disk \(|1-u|\le k^{-2}\), including coincident denominator factors. Starting from this latter bound, every other relevant point satisfies
\[
        k^{-2} < |1-u| <12k^2+1 .
\]
At most \(\lceil\log_2[(12k^2+1)k^2]\rceil\) half-annuli suffice. This proves the asserted half-plane count. For \(k=1\) the numerator is constant. Finally for \(\lambda=1/u\), multiplying \(\Re(1/\lambda)\le1\) by \(|\lambda|^2\) gives \(|\lambda-1/2|\ge1/2\).
