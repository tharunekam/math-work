# Every late completion of a typical prefix fails below the known extremal scale

Write \(L=\log y\), \(z=\sqrt{y/L}\), \(V(z)=\prod_{p\le z}(1-1/p)\), and
\[
 c_* = \exp\{-e^{-\gamma}(1-\log 2)\}.
\]
Fix \(c>c_*\), and put \(w=y/L^c\). For every prescription of the classes at **all primes through \(L^4\)**, choose the classes at the remaining primes through \(z\) independently and uniformly. There are \(d>0\) and \(\rho>0\), depending only on \(c\), such that outside a fraction \(\le \exp[-(\log y)^{1+d}]\) of these middle assignments, every completion by one class at every prime through \(w\) leaves at least \(\rho y/\log y\) survivors. Allowing another \(O(w/\log w)\) arbitrary distinct larger primes and choosing all their classes adaptively gives the same assertion. The statement holds simultaneously for any fixed polynomial number of prescribed interval origins. The extremal function still takes a maximum over *all* phases, including the exceptional ones.

For example \(c=9/10\) is admissible. The result at this cutoff requires an interval of order \(w(\log w)^{9/10}\), below the known unconditional extremal lower scale \(w\log w\log_3 w/\log_2 w\) of Ford, Green, Konyagin, Maynard and Tao. Thus any covering interval at their length gives a prefix in this exceptional set by restriction to a shorter interval of the asserted length. The conclusion also applies to the variant that permits \(o(y/\log y)\) uncovered sites. It describes the frequency of prefixes for which an adversarial late completion can work. It proves no uniform upper bound on the maximum gap.

## Whole interval and the long progressions

Choose \(0<\delta<1/2\), small enough that
\[
 2\log((1+\delta)/c) < 2e^{-\gamma}(1-\log 2).
\]
It suffices to treat \(c<1+\delta\), since increasing \(c\) shrinks the prime cutoff; the supplementary tail budget shrinks with it. Set \(u=L^4\), \(h=L^{1+\delta}\), \(H_0=\exp(\sqrt L)\), and \(\lambda=L^{1+\delta/2}\). Test the whole interval and each progression of a prime \(q>z\); write \(H=y/q+O(1)\) for its number of consecutive index positions. The progression difference is a unit modulo all old primes. For \(H\ge H_0\), the dimension-one fundamental lemma at \(D=H^{1/2}\) has \(\log D/\log u\to\infty\) uniformly. It therefore gives \((1+o(1))HV(u)\) initial survivors under every fixed prescription through \(u\), with rounding error \(O(\sqrt H)=o(HV(u))\). The Doob martingale from ConditionalPhaseMartingale.md has terminal mean \((1+o(1))HV(z)\) and variance bound \(v\ll H^2/u+H\log L\), with increments bounded by \(b=H/u+1\). Uniform Freedman deviation at confidence parameter \(\lambda\) is
\[
 T(H)\ll H\sqrt{\lambda/u}+\sqrt{H\lambda\log L}+H\lambda/u+\lambda.
\]
This is \(o(H/L)\) for \(H\ge H_0\). The union bound over \(O(y^2)\) rows and the whole interval costs at most \(\exp[-\tfrac12\lambda]\) after choosing the absolute constant in \(T\). Thus the whole stock is \((1+o(1))yV(z)\), and the long rows cost at most
\[
 (1+o(1))yV(z)\sum_{z<q\le y/H_0}1/q=(\log 2+o(1))yV(z).
\]
Rounding at either boundary affects the estimates by \(o(y/L)\). The same failure bound, after reducing the exponent if necessary, survives any fixed polynomial-size menu.

## Intermediate progressions

For \(h\le y/q\le H_0\) the trivial initial bound \(N_0\le H\) gives terminal conditional mean \(\le HV(z)/V(u)\ll H\log L/L\). Use the same simultaneous deviation \(T(H)\); relative concentration is unnecessary. By the prime number theorem, or its standard uniform partial-summation corollaries, in this range
\[
 \sum 1/q\ll L^{-1/2},\quad \sum \sqrt{y/q}\ll y/(L\sqrt h),\quad \#\{q\}\ll y/(Lh).
\]
For the first inequality an upper bound for \(\pi(t)\) on dyadic intervals and partial summation suffice. The other two follow by dyadic summation from the upper endpoint \(y/h\); throughout this band \(\log q\asymp L\). Consequently the mean contributes \(O(y\log L/L^{3/2})\). In units of \(y/L\), the \(H\)-linear error terms contribute \(O(\sqrt L[\sqrt{\lambda/u}+\lambda/u])=o(1)\). The other terms contribute \(O(\sqrt{\lambda\log L/h}+\lambda/h)=o(1)\). Thus even taking the maximum row at each prime, the whole band costs \(o(y/L)\).

## Short progressions

In a progression of \(H\asymp y/q\) consecutive indices all primes through \(z\) exclude one class. For \(L^c\ll H\ll h\), the classical dimension-one upper sieve gives at most \((2+o(1))H/\log H\) survivors, uniformly in their classes and in the progression origin. For example use the linear sieve at level \(D=H/(\log H)^B\) with \(B\) fixed sufficiently large, sieving through \(D^{1/2}\le z\). CRT remainders sum to \(O(D)\) with bounded sieve weights, and the standard value \(F(2)=e^\gamma\), together with Mertens's product, gives coefficient two. Equivalently one may apply the classical admissible-diameter lower bound to these short quotient sets. The estimates are uniform since the smallest length here tends to infinity.

Summing over \(y/h<q\le w\) gives the total short-row charge at most
\[
 (2+o(1))\frac yL\int_{L^c}^{L^{1+\delta}}\frac{dt}{t\log t}
 = (2+o(1))\frac yL\log((1+\delta)/c).
\]
Here \(1/\log q=(1+o(1))/L\) uniformly. Partial summation with the prime number theorem applies on the full multiplicative range; the endpoint error from replacing \(\pi(q)\) by \(\operatorname{li}(q)\) is \(o(y/L)\), for instance by the classical effective PNT, since \(q\ge y/h\). For \(w<q\le y\), pad the chosen row to \(\lceil(y+1)/w\rceil+1\) consecutive indices, so the same deterministic sieve bound is \(O(L^c/\log L)\). Any \(O(w/\log w)\) such rows cost \(O(y/(L\log L))\). Primes \(q>y\) have at most one position in the true interval and obey the same total allowance.

Finally, \(yV(z)=(2e^{-\gamma}+o(1))y/L\). The surviving coefficient is at least \(2e^{-\gamma}(1-\log 2)-2\log((1+\delta)/c)+o(1)>0\). Take any smaller fixed \(\rho\) and any \(0<d<\delta/2\).

The martingale, fundamental lemma and attribution are given in ConditionalPhaseMartingale.md. The lower-scale comparison uses K. Ford, B. Green, S. Konyagin, J. Maynard and T. Tao, *Long gaps between primes*, https://doi.org/10.1090/jams/876 . The BFT extremal survivor statistic and earlier sieve martingale appear in W. Banks, K. Ford and T. Tao, https://doi.org/10.1007/s00222-023-01199-0 . This is a written conditional-probability theorem using established analytic inputs; it has not been formalized in Lean.

## Earlier detection in a covering assignment

Replace \(z\) by \(y^\alpha\), with \(0<\alpha<1\) fixed. The same proof changes the first-harmonic charge from \(\log 2\) to \(\log(1/\alpha)\) and changes \(LV(z)\) from \(2e^{-\gamma}\) to \(e^{-\gamma}/\alpha\). The intermediate and short bounds are unaffected for large \(y\). Thus the surviving coefficient before the deterministic short-row loss becomes
\[
 G(\alpha)=e^{-\gamma}(1+\log\alpha)/\alpha.
\]
It is positive precisely for \(\alpha>1/e\). For every such fixed \(\alpha\), **every** \(c>\exp(-G(\alpha)/2)\) permits a positive fixed survivor margin, with the same stretched-exponential-in-log exceptional bound. In particular pick such a \(c<1\). Any FGKMT-scale or longer covering, after restricting its interval to the corresponding \(w(\log w)^c\) scale, already requires an exceptional assignment at primes through \(y^{1/e+\epsilon}\), for each fixed \(0<\epsilon<1-1/e\). This is a statement on all possible larger-prime completions after the observed prefix. Below \(1/e\), the uncorrected sum of the separate main terms exceeds the available stock, so this proof gives no positive margin there.
