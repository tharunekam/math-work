# A squarefree totient ratio of controlled height in every interior interval

Let \(R_v=\varphi(v)/v\) for squarefree positive integers \(v\), and let \(F\) be the ordinary limiting distribution function of \(\varphi(n)/n\). Fix a compact \(K\subset(0,1)\). Uniformly for all sufficiently short intervals \(I\subset K\) of length \(r\), with \(L=\log(1/r)\), there is a squarefree \(v\) with \(R_v\) in the middle half of \(I\) and
\[
             v\ll_K r^{-20/11}L^5 .
\]
Consequently for every fixed nonnegative integer \(k\),
\[
       \inf_{\deg P\le k}\sup_{z\in I}|F(z)-P(z)|
                \gg_{K,k} r^{20/11}/L^6 .
\]
This conclusion applies separately to both sides of every interior point and to every sufficiently small radius. A finite positive first derivative with arbitrary \(o(r)\) remainder remains possible.

## Choosing a prime whose successor has many usable primes

We use Olli Järviniemi, *On large differences between consecutive primes*, Theorem 3.2. With \(c=9/20\) there are constants \(d,C_0>0\) such that a collection of disjoint integer-start intervals \([n,n+n^c]\), \(n\in[X,2X]\), containing at most \(d n^c/\log X\) primes has cardinality at most \(C_0 X^{0.19}\). This takes \(\nu=0.01\). The theorem applies over a bounded collection of dyadic ranges by summation. We call the other intervals rich, with a single sufficiently small richness constant throughout a fixed bounded scale band. Section 9.3 discusses the related approximation of real numbers by the sum-of-divisors function. https://arxiv.org/pdf/2212.10965

Write \(t\) for a real target and \(y>t\) for a current Euler product. If \(T=y/(y-t)\), inserting a prime \(p>T\) changes the ideal to
\[
      Z=T+\frac{T(T-1)}{p-T}=\frac{T(p-1)}{p-T}.
\]
For scheduled next scale \(H\), prescribe the test bin \([n,n+n^c]\) with
\[
       n=\left\lceil T+\frac{T(T-1)}{A H-T}\right\rceil .
\]
The ideal at the unrounded start is exactly \(AH\). For two distinct integers \(p,p'\) in the bin the absolute separation of their ideals is exactly \(T(T-1)|p-p'|/((p-T)(p'-T))\).

The initial preparation steps use \(Y\le T\le2Y,\ H=Y^\xi,\ A=3/2\) for \(\xi\in[7/5,3/2]\). Throughout a bin \(p-T\asymp Y^2/H\); the rounding and bin length \(O(Y^c)\) are \(o(Y^2/H)\), uniformly. Thus \(Z/H=3/2+o(1)\) and \(Z\in[H,2H]\). Its separation over distinct primes is \(\gg H^2/Y^2\gg H^c\), since \(2\xi-2>c\xi\).

For the long tail put \(\rho=31/20,\ C=3/5,\ A=8/3,\ H=CY^\rho\) and allow ideals \(T\in[Y,3Y]\). For \(u=T/Y\in[1,3]\) the left endpoint gives \(Z/H=A+o(1)\). At the right endpoint, substitution of \(p-T=T(T-1)/(AH-T)+T^c(1+o(1))\) gives
\[
     Z/H=A/(1+AC\,u^{c-2})+o(1)\ge A/(1+AC)+o(1)=40/39+o(1).
\]
All errors are uniform, and \(Z\) decreases with \(p\). Thus \(Z\in[H,3H]\) for every candidate. Again \(p-T\asymp Y^2/H\) and distinct candidates have separation \(\gg H^2/Y^2\gg H^c\), because \(2\rho-2>c\rho\). All tail primes are at most \(13Y/4\) once the starting scale is sufficiently large.

For the successor bin, with next scheduled scale \(J\), its unrounded start \(Z+Z(Z-1)/(A'J-Z)\) has derivative at least one: the rational summand increases throughout the band. The ceiling can lose at most one in separation. Thus the successor bins for different current prime choices are disjoint, since their lengths are \(O(H^c)\). Their starting points are in \([H,4H]\). At most \(O(H^{0.19})\) successor bins are poor. A rich current bin supplies \(\gg Y^c/\log Y\) candidates, exceeding this bound since \(c>0.19\rho\). Hence some prime produces a rich next bin. This holds also at the transition between preparation and tail since the width and the monotonicity arguments apply to either successor type. The next scale exceeds all primes just inserted, keeping the products squarefree.

## Reaching a prescribed terminal scale

For each \(t_*\in K\), take successive primes starting beyond a sufficiently large fixed cutoff until multiplying their Euler factors first reaches or falls below \(t_*\). The reciprocal-prime sum diverges, so this occurs. The preceding product \(y\) is strictly above \(t_*\); its ideal is at least the crossing prime and strictly exceeds all previously used primes. In some neighborhood of \(t_*\) the same seed works with \(T_0=y/(y-t)\) still sufficiently large, above all seed primes and bounded above by a finite constant. A finite cover provides uniform seed costs and bounds for all midpoints in \(K\) (or its compact interval hull).

Take \(Y_0=T_0,\ Y_1=Y_0^{7/5}\). For the bootstrap, use all primes giving output ideal in \([7Y_1/5,8Y_1/5]\). Inverting the formula for \(Z\) gives an interval of length \(\asymp Y_0^{3/5}\) starting at a point \(\asymp Y_0\). The uniform prime number theorem of Guth and Maynard, Corollary 1.3, gives \(\gg Y_0^{3/5}/\log Y_0\) primes because \(3/5>17/30\). Distinct outputs are separated by \(\gg Y_0^{4/5}\gg Y_1^c\). At most \(O(Y_1^{0.19})\) candidates have poor successor bins. We can therefore start with a rich preparation bin, for any prescribed \(\xi\). https://annals.math.princeton.edu/2026/203-2/p06

Perform eight preparation steps with the same real \(\xi\in[7/5,3/2]\). The tail starting scale is \(W=Y_1^{\xi^8}\). Put \(D=C^{-1/(\rho-1)}\), so the tail recursion sends \(\log(Y/D)\) to \(\rho\log(Y/D)\). The upper and lower endpoints of the positive range for \(\log(W/D)\) have ratio greater than \((15/14)^8>\rho\), since subtracting the same positive number from numerator and denominator increases their ratio. Its dilates by all nonnegative integer powers of \(\rho\) thus cover all sufficiently large prescribed \(\log(B/D)\). The threshold is uniform over the finite seed cover. For the given interval choose its midpoint as \(t\) and \(B=16/r\). Choose \(\xi\) and the number \(m\) of tail steps to hit \(B\) exactly. The rich-bin induction realizes the schedule, using any prime from the final rich bin at the last step. For the final ratio \(z\), we have \(0<z-t=z/T_{\rm final}\le1/B\), since \(T_{\rm final}\in[B,3B]\).

The finite preparation has uniformly bounded height. The tail adds at most
\[
       \frac{\log B}{\rho-1}
         +m\log((13/4)C^{-1/(\rho-1)})+O_K(1)
\]
to the logarithm of the height. Indeed \(\sum_i\log Y_i=(\log B-\log W-m\log C)/(\rho-1)\) over the tail inputs, and \(p_i\le13Y_i/4\). We have \((13/4)(5/3)^{20/11}<(31/20)^5\), and \(\rho^m=\log(B/D)/\log(W/D)\ll_K\log B\). This proves the stated squarefree height bound.

## Transferring the anchor to the ordinary CDF

Set \(s=r/(vL^2)\). In the independent Euler representation with prime marks of probability \(1/p\), prescribe all bits through \(1/s\) to be precisely the divisors of \(v\). The cutoff contains these primes. The event probability is \(\prod_{p\le1/s}(1-1/p)/\varphi(v)\gg1/(vL)\) by Mertens and the height bound. The independent remaining factors decrease the ratio by at most the sum of their selected reciprocals. This sum has expectation \(\sum_{p>1/s}p^{-2}\ll s/\log(1/s)\), so Markov's inequality leaves \(\gg1/(vL)\) mass in \((z-s,z]\), wholly inside \(I\). A degree-\(k\) polynomial approximating \(F\) with error at most one is bounded by two on \(I\). Markov's polynomial inequality bounds its change across this microinterval by \(O_k(s/r)=O_k(1/(vL^2))\). Comparing endpoint values proves uniform error \(\gg_k1/(vL)\), hence the asserted lower bound. In particular even a one-sided linear Taylor remainder \(o(r^{20/11}/L^6)\) is impossible.

The companion integer verifier exercises the rounded-bin geometry and height constants. The infinite prime supply is provided by the cited prime theorems. No official root-checker verdict is claimed.
