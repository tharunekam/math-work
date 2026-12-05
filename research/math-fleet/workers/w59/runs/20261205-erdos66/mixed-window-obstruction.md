# Ordinary mixed rows of two distinct thin digit masks

The following example separates a complete cyclic mixed-row estimate from the ordinary estimate required at a physical boundary. Both inputs may have vanishing density while every complete mixed row is exactly its predicted size. Nevertheless, at one ordinary boundary the entire logarithmic main term is missing. The example concerns mixed rows only. It does not satisfy the simultaneous self-row estimates in the agent brief, and it does not rule out that brief's independently phased construction.

## Exact consecutive-moduli example

Take integers \(1\le k\le m/4\), and set \(q=m(m+1)\). The old digits comprise all \(x\bmod q\) with \(x\bmod m<k\). The new digits have \(y\bmod(m+1)<k\). Their densities are \(k/m\) and \(k/(m+1)\). For any target \(s\bmod q\) and pair \(0\le i,j<k\), the conditions \(x\equiv i\pmod m\), \(x\equiv s-j\pmod{m+1}\) select exactly one address per period by the Chinese remainder theorem. Thus every complete one-way mixed row has exactly \(k^2\) hits.

At target zero write \(x=i+mt\), \(0\le t\le m\). The second congruence becomes \(t\equiv i+j\pmod{m+1}\), and hence \(t=i+j\). All \(k^2\) addresses are of the form \(i+m(i+j)\), strictly less than \(q/2\). Consequently the second half of the period has zero hits, differing from the density-product prediction by \(k^2/2\). This is an ordinary crossing count: use the old interval \([q/2,q)\), new interval \([q,3q/2]\), and target \(2q\). Every old address has its complementary summand in the new interval. The harmless endpoint at \(q\) belongs only to the new interval. Taking \(k=\lfloor\sqrt{\log q}\rfloor\) gives discrepancy of order \(\log q\) at this target for all sufficiently large \(m\). The companion Lean file covers the carry parameter and first-half inequality.

## Fourier condition for every incomplete mixed row

Let \(D,E\subseteq\mathbb Z/q\), \(a=|D|\), \(b=|E|\), and use unnormalized Fourier transforms \(\widehat f(h)=\sum_x f(x)e^{-2\pi ihx/q}\). Let \(W_m\) be the indicator of \([0,m)\). For starts \(u\) and targets \(s\) define

\[
X(u,s;m)=\sum_x D(x)W_m(x-u)E(s-x).
\]

Its mean over \((u,s)\) is \(mab/q^2\). Its two-dimensional Fourier coefficient at \((h,j)\) is exactly

\[
\widehat X(h,j;m)=\widehat D(h+j)\,\widehat E(j)\,\widehat W_m(-h).
\]

This follows by making the independent substitutions \(v=x-u\) and \(y=s-x\). Thus any nonconstant coefficient gives an incomplete error lower bound equal to its absolute value divided by \(q^2\). If \(k\) is the positive circular distance of \(h\) to zero, one can choose \(m\) with \(|\widehat W_m(-h)|\ge q/(2\pi k)\). Indeed the order of \(h\) is at least two, so some \(|\sin(\pi mh/q)|\ge1/2\), while \(|\sin(\pi h/q)|\le\pi k/q\). For all \(\gamma\ne\beta\) this yields

\[
\frac{\max_{m,u,s}|X(u,s;m)-mab/q^2|}{ab/q}
\ \ge\ \frac{|\widehat D(\gamma)|}{a}\frac{|\widehat E(\beta)|}{b}
\frac{1}{2\pi\,\operatorname{dist}_q(\gamma,\beta)}.
\]

In particular, a family with relative error tending uniformly to zero must exclude old/new normalized Fourier coefficients which stay bounded below and lie a bounded distance apart. Disjoint Fourier supports by themselves only control complete cyclic rows. In the example above the complete-row supports have only the zero character in common, but the old and new masks have normalized coefficients approaching one at \(m+1\) and \(m\), respectively, when \(k=o(m)\).

For a criterion at any one cut length \(m\), the exact sum of squared sliding increments is

\[
\sum_{u,s}(X(u+1,s;m)-X(u,s;m))^2
=2\{ab-|D\cap(D-m)|\,|E\cap(E-m)|\}.
\]

Sliding the first interval by one removes \(D(u)E(s-u)\) and adds \(D(u+m)E(s-u-m)\). Expand the square and sum independently over \(u\) and \(s-u\). Therefore constant incomplete counts over all starts and targets at length \(m\), for two nonempty inputs, require \(m\) to be an actual period of both masks. This applies even if the complete rows are exactly flat.
