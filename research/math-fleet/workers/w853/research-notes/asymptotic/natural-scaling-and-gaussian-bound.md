# Two finite bounds for the naturally scaled distance matrix

Write \(D_{ij}=|i-j|\), on sites \(0,\ldots,n-1\), and let \(S_0=U_0DU_0\) be its symmetric doubly stochastic scaling. Set \(P_{\rm vdW}=n!/n^n\).

## The largest scaling entry

For \(n\ge2048\), \(m=\max_i (U_0)_{ii}<8/(3n)\). To see this, put \(u_i=(U_0)_{ii}\) and \(g_i=1/u_i=\sum_j |i-j|u_j\). Reversal symmetry and \(\Delta^2 g_i=2u_i\le2m\) place a minimum of \(g\) at the centre. At order \(2\ell+1\), the first right slope from the central minimum is \(m\); the value at offset \(j\) is at most \(m^{-1}+m j^2\). At order \(2\ell\), the two central values agree; from the right-hand minimum the first outward slope is \(2m\), giving the bound \(m^{-1}+m j(j+1)\). The opposite partners in that case are at distances \(j,j+1\) from the right-hand minimum. In both cases its row equation implies
\[
 1\ge\sum_{j=1}^{\ell-1}\frac{2j}{m^{-2}+(j+1)^2}.
\]
If \(m\ge8/(3n)\), set \(A=9n^2/64+2n\). The last sum is at least
\(\log[(A+\ell^2)/(A+1)]-n/(2A)\), by bounding each log increment by \((2j+1)/(A+j^2)\). Since \(\ell\ge n/2-1\),
\(4\ell^2-7A-11\ge n^2/64-18n-7>0\). The log is larger than \(\log(11/4)>1+1/256\) and the loss is less than \(1/256\), a contradiction. For the numerical log inequality, \(e<87/32\) and \(e^{1/256}\le256/255\) suffice. At either endpoint \(1/u_i=(n-1)\sum_j u_j/2\) by symmetry; convexity of \(g\) makes it maximal there. Thus \(\min u_i>3/(4n)\) as well.

## A global permanent upper bound for the natural scaling

For \(n\ge2^{36}\),
\[
                  \operatorname{per} S_0 < (18/5) P_{\rm vdW}.
\]
Use the finite scaling facts already established on this branch: \(B_0=J-S_0\) where \(J_{ij}=1/n\) satisfies \(B_0\succeq0,\ {\rm tr} B_0=1,\ \|B_0\|_{\rm op}\le19/20\). Each diagonal entry is \(1/n\). For a standard circular complex Gaussian \(g\) and an independent circular Gaussian vector \(Z\) of covariance \(B_0\), Wick's identity with lists \(g/\sqrt n+Z_i,\ g/\sqrt n-Z_i\) gives \(\operatorname{per} S_0\). After taking absolute values each paired factor is \(|g^2/n-Z_i^2|\). Integrating the phase, putting \(R=|g|^2\), and extracting the factor \(P_{\rm vdW}\) gives the upper bound
\[
 \mathbb E_{R,Z}\,\prod_i |1-(n/R)Z_i^2|,\qquad R\sim\Gamma(n+1,1).
\]

Take \(R\ge(1-1/1024)n\), \(c=n/R\), and \(\max_i|Z_i|^2\le1/4096\). The power series for \(\log(1-w)\) gives a bound for the log product by
\(-c\Re\sum_i Z_i^2+\epsilon\sum_i|Z_i|^2\), with \(\epsilon=1/4096\). Here \(c^2/(2(1-c/4096))<1\). In an orthonormal real eigenbasis of \(B_0\) the expectation of this exponential is
\[
 \prod_\lambda [1-2\epsilon\lambda-(c^2-\epsilon^2)\lambda^2]^{-1/2}
 \ \le\ (4000/371)^{10/19}<7/2 .
\]
Indeed the bracket is at least \(1-(191/200)\lambda\) for \(0\le\lambda\le19/20\), and the positive logarithm of the inverse is convex and zero at the origin. Use \(\sum\lambda=1\).

To bound the complementary contribution, in the original radial integral use
\(\prod_i |R/n-Z_i^2|\le((R+T)/n)^n\), \(T=\sum |Z_i|^2\). After the change \(R'=R+T\), the normalized integrand majorant is the \(\Gamma(n+1,1)\) density at \(R'\) times \(e^T\). This Gaussian tilt has normalizer \(\det(I-B_0)^{-1}\le20^{20/19}<24\), and covariance \(B_0(I-B_0)^{-1}\preceq20B_0\). Hence the entire bad-maximum contribution is at most \(24n e^{-n/81920}\). With a good maximum, \(T\le n/4096\), so a bad radius implies \(R'\le(1-3/4096)n\). Its contribution is bounded by \(24\exp[-n(3/4096)^2/2]\) by the gamma lower-tail inequality. These two bounds sum to less than \(1/10\) for \(n\ge2^{36}\) (both decrease there). This proves the stated strict upper bound.

For every legal band permutation with squared displacement \(L\), van der Waerden and the existing capacity comparison now give
\[
 \log(\operatorname{per} A/\operatorname{per} D)
       \ge 3L/(64n^2)-\log(18/5).
\]
In particular for \(L\ge30n^2\) the lower bound exceeds \(L/(256n^2)\), since \(330/256>\log(18/5)\). This is a finite improvement, independent of the outstanding small-displacement estimates. Neither result alone decides the original all-orders statement.
