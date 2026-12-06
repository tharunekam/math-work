# Newton identities give uniform natural permanent bounds down to order 21

Let \(S_0=UDU\) be the symmetric doubly stochastic scaling of the natural path distance matrix on \(n\) sites. Put \(H_n=\operatorname{per}S_0/(n!/n^n)\). The following bounds are for the actual permanent.

| Orders | Upper bound for \(H_n\) |
| ---: | ---: |
| \(21\le n\le109\) | 1.197621039 |
| \(n\ge110\) | 1.235087820 |
| \(n\ge150\) | 1.225119004 |
| \(n\ge200\) | 1.219519719 |
| \(n\ge300\) | 1.214962503 |
| \(n\ge500\) | 1.211965888 |
| \(n\ge700\) | 1.210823770 |
| \(n\ge1000\) | 1.210012662 |

In particular \(H_n<1.236\) uniformly for \(n\ge21\). The finite first line uses the exact natural permanents already computed by the W853 rank-two transfer (arithmetic/first-two-transfer/through-109.json at 45149b33366077cc742060014a4f34eb20ca13bd). The other lines use only a low-order calculation of Newton coefficients and a uniform bound for the tail.

## Coefficients of the signed Wick polynomial

Write \(B=J-S_0\), where each entry of \(J\) is \(1/n\). As proved in global-permanent-mean-square-restriction.md, \(B\) is real positive semidefinite, \(B{\bf1}=0,\ B_{ii}=1/n,\ \operatorname{tr}B=1\). We verify below \(\operatorname{tr}(B^2)\le\sigma=.315\) throughout \(n\ge21\); put \(\lambda=.562>\sqrt\sigma\).

Let \(Z\) be a centered circular complex Gaussian with covariance \(B\). Write \(e_k=e_k(Z_1,\ldots,Z_n)\) for its elementary symmetric polynomial and \(p_j=\sum_i Z_i^j\). One has \(p_1=0\) almost surely. Comparing coefficients for \(s\ge0\) in the Wick identity for \(\operatorname{per}(J+sB)\), then evaluating the polynomial at \(s=-1\), gives
\[
 H_n=\sum_{k=0}^n(-1)^k\,\frac{n^k}{(n)_k}\,\mathbb E|e_k|^2,\qquad
 (n)_k=n(n-1)\cdots(n-k+1).
\]
Indeed add an independent common scalar normal \(g/\sqrt n\) to the coordinates \(\sqrt s Z_i\). Expanding their product and integrating the phase of \(g\) leaves coefficients \((n-k)!n^{-(n-k)}\mathbb E|e_k|^2\). Dropping the odd terms gives an upper bound.

For homogeneous holomorphic polynomials of standard circular complex normals, the symmetric tensor representation and Wick pairing give \(\|P_d\|_2=\sqrt{d!}\,\|T_{P_d}\|_{\rm HS}\). Multiplication tensors and then symmetrizes; this orthogonal projection is a contraction. Consequently,
\[
 \frac{\|P_dQ_b\|_2}{\sqrt{(d+b)!}}\le
 \frac{\|P_d\|_2}{\sqrt{d!}}\frac{\|Q_b\|_2}{\sqrt{b!}}.
\]
Apply it to the standard independent Gaussian coordinates from a square root of \(B\). Wick pairing also gives \(\|p_j\|_2^2=j!\sum_{i,k} B_{ik}^j\). Since \(|B_{ik}|\le1/n\) by positivity and the diagonal, for every \(j\ge2\) this is at most \(j!\,\sigma\,n^{-(j-2)}\). Newton's identity \(k e_k=\sum_{j=1}^k(-1)^{j-1}p_j e_{k-j}\) now yields
\[
 \|e_k\|_2/\sqrt{k!}\le c_k,\qquad
 c_0=1,\quad c_k=\frac{\sqrt\sigma}{k}\sum_{j=2}^k n^{-(j-2)/2}c_{k-j}.
\]
The finite even terms through a chosen even \(r\) are thus bounded by \(1+\sum_{2\le k\le r,\ 2\mid k} n^k k!c_k^2/(n)_k\). Every factor is nonincreasing in \(n\). The checker uses rational square-root ceilings and exact arithmetic.

## A tail bound uniform in both order and degree

For any complex vector \(Z\) with zero sum put \(T=\sum_i |Z_i|^2\). Phase averaging and arithmetic-geometric mean give, pointwise for \(t\ge0\),
\[
 \sum_k |e_k|^2t^k
 =\frac1{2\pi}\int\prod_i|1+\sqrt t e^{i\theta}Z_i|^2\,d\theta
 \le(1+tT/n)^n .
\]
Optimize the majorant for its \(k\)-th coefficient at \(t=kn/[(n-k)T]\) (use limits for \(k=n\) or \(T=0\)). This proves
\[
 \frac{n^k}{(n)_k}|e_k|^2\le C(n,k)\frac{T^k}{k!},\qquad
 C(n,k)=\frac{n^n}{k^k(n-k)^{n-k}\binom nk}\le e\sqrt k .
\]
For the last inequality, the increasing function \(-\log(1-x/n)\) has sum over \(x=0,\ldots,k-1\) at most its integral up to \(k\), which is \(k+(n-k)\log(1-k/n)\). Substitution gives \(C(n,k)\le k!e^k/k^k\). The integral of the concave logarithm over \([1,k]\) is at least its composite trapezoid sum, giving \(k!\le e\sqrt k(k/e)^k\). These arguments also hold in the \(k=n\) limit.

Diagonalize \(B\); \(T\) is a sum of independent exponential variables times the eigenvalues. Coefficientwise in \(z\),
\[
 \log \mathbb Ee^{zT}=z+\sum_{j\ge2}\operatorname{tr}(B^j)z^j/j
 \ \le_{\rm coeff}\ (1-\lambda)z-\log(1-\lambda z),
\]
since \(\operatorname{tr}(B^j)\le\sigma\lambda^{j-2}\le\lambda^j\). Exponentiation preserves this coefficientwise order. Thus \(\mathbb ET^k/k!\le\lambda^k\exp(1/\lambda-1)\). Starting at the next even degree \(d=r+2\), the entire even tail is bounded by
\[
 \frac{e\,\exp(1/\lambda-1)\sqrt d\,\lambda^d}
      {1-\lambda^2\sqrt{1+2/d}} .
\]
The checker uses \(e<2.72\) and \(\exp(1/\lambda-1)<2.19\), both verified by the exponential series. It takes \(r=14,16,20,22,28,32,36\) at the seven thresholds.

## Uniform numerical inputs and the finite first line

For \(n\ge700\), the integer profile proof in natural-radial-strata.md (38cc2adac85c7304dfa4d9d1c638bebb39cd296e) gives \(\operatorname{tr}(B^2)<.315\). For the 679 orders \(21,\ldots,699\) the new checker produces symmetric integer test vectors \(w\), with scale unit \(U=10^9\). The initial floating-point update only proposes the integers; the verification below uses integer or rational arithmetic exclusively. It checks that \(w_i/U\ge1\) and every row of \(\mathrm{diag}(w/U)D\mathrm{diag}(w/U)/n^2\) has sum \(1\pm10^{-8}\) by an exact prefix sum.

The normalized raw overlap exceeds .12: before normalizing it is at least \((1-4/n^2)/8\) from the two-center row counting bound and \(w_i/U\ge1\). If \(a_i=nu_i\) is the exact scale and \(v_i=a_iU/w_i\), the max/min ratio \(X\) satisfies the oscillation inequality of capacity-displacement-024.md,
\[
 X\le RB/[1-R(1-B)],\quad B=.12,\quad R=(1+10^{-8})/(1-10^{-8}).
\]
Consequently \(\max_i v_i\le\sqrt{X/(1-10^{-8})}<1.000001\). For a symmetric profile \(b_i=w_i/U\), put \(A=\sum b_i^2/n\) and \(C=\sum b_i^2((i-(n-1)/2)/n)^2/n\). The square-sum of the raw matrix equals \(2AC\) by expanding \((i-j)^2\) and using symmetry. Therefore \(\operatorname{tr}B^2\le(1.000001)^4 2AC-1\). The worst verified upper bound is .314641754, at \(n=21\).

For the 89 orders \(21,\ldots,109\) multiply the exact integer \(\operatorname{per}D\) by \(\prod[(1.000001)w_i/U]^2/(n^n n!)\) to bound \(H_n\). The largest verified ratio occurs at order 21. Run `node natural-newton-bound.js through-109.json` for the finite checks and all the uniform Newton thresholds. No bound on a permuted scaling is needed here.
