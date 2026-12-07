# Natural density at the logarithmic cofactor boundary

The notation and the prime-coordinate argument are those of [NaturalPrimeCofactor.md](NaturalPrimeCofactor.md). In fact it suffices that the tails are tight on the logarithmic cofactor scale:
\[
 \lim_{B\to\infty}\limsup_{X\to\infty}
 \sum_{\substack{q\le X\\d_q>B\log X}}\frac1q=0. \tag{1}
\]
For example, (1) holds when \(d_q=O(\log q)\). It also holds when \(A(X)=\sum_{q\le X}1/p_q=O(\log X)\), since each summand \(1/q\) in the tail is at most \(1/(p_qB\log X)\). Thus both earlier little-oh conditions in the companion note can be relaxed at their endpoints.

Fix \(B>0\) and eventually take \(D=\lfloor B\log X\rfloor\). Color primes in increasing order cyclically using \(k\) colors, and color each \(d>1\) by the color of its largest prime factor. Give \(1\) any color. Put \(L_i(t)=\operatorname{lcm}\{d\le t:\operatorname{color}(d)=i\}\), with empty least common multiple equal to one. There is an absolute constant \(c\) such that
\[
 \log L_i(t)\le ct/k+c\sqrt t\log(2t)+c\log(2t). \tag{2}
\]
For primes at most \(\sqrt t\), each prime contributes at most \(\log t\) to the log-lcm. A larger prime dividing \(d\le t\) is the largest prime factor of \(d\) and enters only to exponent one. Its log contribution is thus confined to its own color. The sum of \(\log p\) for one cyclic color amongst \(p\le t\) differs from \(k^{-1}\sum_{p\le t}\log p\) by at most \(2\log(2t)\): each prefix count differs from the all-color average by at most one, then apply summation by parts to the increasing weights. Chebyshev gives \(\sum_{p\le t}\log p\ll t\). This proves (2) uniformly in the color count.

Run the stopped-hazard argument separately within each of the \(k\) parent colors for the \(p>d\) subfamily. Every guard appearing for \(d\) within color \(i\) now has period dividing \(L_i(d)\). Its Haar interpretation along the chosen progression is unchanged: \(d\mid L_i(d)\) and \(p>d\) is coprime to \(L_i(d)\). The finite number of limiting high-guard exceptional measures tend to zero as the old prime cutoff tends to infinity with \(k\) and \(h\) fixed. The \(k\) stopped main terms contribute at most \(kh\).

Let \(R=\sqrt{\log X}\), and take
\[
 u_d=cd/k+c\sqrt d\log(2d)+c\log(2d)+2\log(d+1)+R,
 \qquad Y_d=Xe^{-u_d},
\]
increasing \(c\) as necessary for (2). Take \(k\) so large compared with \(B\) that \(cB/k<1/4\). Then uniformly over \(d\le D\), \(\log Y_d\ge(\log X)/2\) for all sufficiently large \(X\). By (2), the total normalized discrepancy of the low-prime terms is at most \(e^{-R}\sum_{d\ge1}(d+1)^{-2}\). The large-prime cost, summed over *all* colors, is at most
\[
 \sum_{d\le D}\frac1d\sum_{Y_d<p\le X}\frac1p
 \ll \frac{D/k+\sqrt D\log(2D)+(R+1)\log(2D)+\log^2(2D)}
              {\log X}
 \ll B/k+o_{B,k}(1).
\]
Every \(d\) occurs in exactly one color, which is needed for the saving \(1/k\). The implied constant preceding \(B/k\) is absolute. Each high guard has period at most \(L_i(D)\) times a fixed head period, so its normalized counting error tends to zero by (2). The contribution from \(d>D\) is bounded once by the reciprocal mass in (1).

For the \(p\le d\) subfamily, split into at most \(k^2\) groups by the colors of \(d\) and \(p\). Within one group, the full cylinders with \(d\le D\) have common period dividing \(L_i(D)\) times the product of the primes at most \(D\) of the tag color. Indeed each modulus is \(dp\); divisibility by this product holds even if \(p\mid d\). The log of this period is at most \(2cD/k+O(\sqrt D\log(2D))\). With \(k\) large compared to \(B\) it is less than \((\log X)/2\) for large \(X\). Thus its sample count agrees with Haar up to \(o_{B,k}(X)\), and activation costs at most \(D^2=o(X)\) early points. This also applies outside any fixed finite head by multiplying its finite period. Within each group, approximate its limiting Haar union by a finite subunion. The far-tail mass across these groups is bounded by their contribution to the same tail in (1).

For any prescribed positive error, choose \(B\) so that the limsup tail in (1) is sufficiently small. Choose \(k\) large both for the period bounds and to make \(B/k\) sufficiently small. Next choose \(h\) so that \(kh\) is small, and finite heads making all the Haar high-guard or ordinary-tail residuals small. The resulting finite union approximates the entire sample in upper natural density with the prescribed error. This proves the natural-density statement under (1).
