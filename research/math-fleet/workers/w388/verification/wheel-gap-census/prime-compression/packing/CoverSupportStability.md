# Necessary prime support and sieve profiles of a near-quadratic cover

Let \(y\) consecutive integer sites be covered by one residue class at each prime in a set \(P\) of cardinality \(k\). A coprime-free interval for a positive modulus \(m\) is the special case \(P=\{p:p\mid m\}\). Put \(L=\log y\) and \(V(z)=\prod_{p\le z}(1-1/p)\).

Suppose along a sequence of such covers that \(y\to\infty\) and \(\log k/\log y\to1/2\). Then for every fixed \(0<a<1/2\),
\[
 \sum_{y^a<p\le\sqrt y,\ p\notin P}1/p=o(1).
\]
This constrains a minimal subcover as well as the original family. In a minimal subcover each retained prime has a site covered only by its own row. Thus the conclusion also applies to those indispensable primes after passing to any inclusion-minimal subcover with near-quadratic budget. In fact an upper budget \(k\le y^{1/2+o(1)}\) suffices for the proof.

## The parity-point equality

Write \(f,F\) for the classical dimension-one lower and upper linear-sieve functions, normalized by the common factor \(yV(z)\). Their relation is \((s f(s))'=F(s-1)\) for \(s>2\), with \(f(2)=0\). The upper function is strictly decreasing for finite positive arguments. In its initial range \(F(s)=2e^\gamma/s\); subsequently \((sF(s))'=f(s-1)\), and \(f(s-1)<1<F(s)\) gives strict decrease. See A. Granville, *Sieving intervals and Siegel zeros*, Acta Arithmetica 205 (2022), §1, https://arxiv.org/abs/2010.01211 .

At every prime through \(u=y^a\) retain its actual row if it belongs to \(P\) and add any class otherwise. The initial surviving count \(S_u\) is at least \((f(1/a)+o(1))yV(u)\). Each squarefree CRT count has error bounded by 1 on the interval, so one may use level \(D=y/(\log y)^B\) with a fixed sufficiently large \(B\). Now process every prime \(q\in(u,\sqrt y]\) in increasing order. Use its actual row if \(q\in P\). Otherwise artificially remove a least-occupied residue class on the current survivors. This specifies an ordinary one-class sieve at all preceding primes while preserving the fact that any terminal survivor must meet an actual later row.

With \(t=\log q/L\), each actual \(q\)-row meets the current survivors in at most
\[
 (F(1/t-1)+o(1))\,(y/q)V(q).
\]
Indeed its consecutive quotient interval has length \(y/q+O(1)\); every smaller prime sees exactly one forbidden class there. For a missing prime the increment costs at most \(S_{q-}/q\), bounded instead by \((F(1/t)+o(1))(y/q)V(q)\) by the upper sieve on the whole interval. At fixed \(a\) these estimates are uniform on \(a\le t\le1/2\), with \(D\) for each interval chosen as its length divided by a sufficiently large power of its logarithm. At \(s\) near one, the usual upper bound can equivalently use the sieve through \(D^{1/2}\), which gives \((2+o(1))H/\log H\), exactly the stated \(F(s)\) normalization. Excluding \(q\) itself from the preceding sieve changes its product by \(1+o(1)\).

Summing the bound for actual rows over **all** primes in this range, in units of \(yV(u)\), gives
\[
 a\int_a^{1/2} F(1/t-1)\,dt/t^2+o(1)
   =a\int_2^{1/a} F(s-1)\,ds+o(1)=f(1/a)+o(1).
\]
Here Mertens gives \(V(q)/V(u)=(a/t)(1+o(1))\). A missing prime saves at least \(\delta_a yV(u)/q\), with \(\delta_a>0\) any sufficiently small lower bound for \((a/t)[F(1/t-1)-F(1/t)]\) on this compact range. This is the structural gain from inserting its least-occupied class.

The actual tail above \(\sqrt y\) removes only \(o(y/L)\). For any fixed \(0<\xi<1/4\), up to \(y^{1/2+\xi}\) a row meets the previous full sieve in \(O(y/(qL))\) sites, using just primes through a fixed small power of \(y\). The uniform coefficient can be chosen independent of \(\xi\) on that range. Their reciprocal sum is \(O(\xi)+o(1)\). Above \(y^{1/2+\xi}\) at most \(k\) rows cost \(k(y^{1/2-\xi}+1)=o(y/L)\). Take \(\xi\downarrow0\) after the limsup. All previously surviving sites must be covered by this tail. The displayed prime-support necessity follows.

The same bounds show \(S_u=(f(1/a)+o(1))yV(u)\) for the auxiliary full prefix, even when the arbitrary missing classes through \(u\) are selected in advance. In a primorial cover with every prime through \(u\) present this is the **original** stock at each fixed power \(u\). The total deficit of actual row occupancies from their upper-sieve budgets, after normalization, also tends to zero on each compact intermediate range. A uniform improvement over the linear-sieve lower coefficient by a positive fixed amount at any one fixed \(a<1/2\) would therefore rule out near-quadratic covers. Granville's Corollary 1 proves conditional attainability of the individual interval-sieve extrema under infinitely many Siegel zeros. That comparison is a substantial obstruction to treating a uniform improvement as routine. The condition is sufficient, and is not proved here.

## A concrete power bound for missing a band

Assume no prime of \(P\) lies between \(y^{1/3}\) and \(y^{2/5}\). Then
\[
     k\ge y^{4/7-o(1)}.
\]
To see this, insert all classes through \(u=y^{1/3}\) as above. Use the fixed old cutoff \(u\) on every later row. For \(1/3\le t\le\beta<1\), the upper coefficient is \(F(3(1-t))=2e^\gamma/[3(1-t)]\). The initial lower coefficient is \(f(3)=2e^\gamma\log 2/3\). The normalized maximal loss from primes in \((y^{2/5},y^\beta]\) is at most
\[
 \frac{2e^\gamma}{3}\int_{2/5}^\beta\frac{dt}{t(1-t)}+o(1).
\]
This is smaller than \(f(3)\) precisely when \(\beta<4/7\), for \(\beta>2/5\). If \(k\le y^{\beta-\xi}\) for some fixed \(\xi>0\), rows above \(y^\beta\) each meet at most \(y^{1-\beta}+1\) sites and hence cannot remove that positive surviving proportion of \(yV(u)\). Taking a fixed intermediate \(\beta<4/7\) rules out any fixed exponent below \(4/7\). At general fixed bounds \(1/4\le a<b<1/2\), deleting \([y^a,y^b]\) yields the threshold determined by \(\beta/(1-\beta)=[b/(1-b)]/[a/(1-a)]\). This last formula starts the old sieve at \(y^a\), so \(f(1/a)=2e^\gamma a\log((1-a)/a)\) and every required upper coefficient uses the same initial range of \(F\).

## A near-linear class of actual moduli

Fix \(0<\theta<1\). If all \(k\) distinct prime divisors of \(m\) lie at most \(k^\theta\) or at least \(k^{1-o(1)}\), then
\[
 j(m)\le k^{\max(1,2\theta)+o(1)}.
\]
Here \(j(m)\) is the least length guaranteeing an integer coprime to \(m\) in every signed interval. The assertion is along any sequence with \(k\to\infty\) and a gap between its two indicated prime ranges. In particular \(\theta=1/2\) gives a genuine near-linear upper bound for these moduli.

For \(y=k^{A}\) rounded to an integer, take fixed \(A>\max(1,2\theta)\). Artificially fill every missing prime through \(k^\theta\); the lower coefficient \(f(A/\theta)>0\) leaves \(\gg_{A,\theta} y/\log k\) sites. Choose \(0<\xi<(A-1)/2\). For remaining primes through \(k^{1+\xi}\), their quotients have length at least \(k^{A-1-\xi+o(1)}\). The retained small primes give the upper sieve \(O_{A,\theta}(y/(p\log k))\) per row, with a constant uniform in these \(\xi\). Their reciprocal sum from \(k^{1-o(1)}\) is \(O(\xi)+o(1)\). All larger rows together cost at most \(k(y/k^{1+\xi}+1)=o(y/\log k)\). Taking \(\xi\) sufficiently small leaves a survivor of the actual modulus. Only the specified prime-support classes have been treated; neither the unrestricted Jacobsthal exponent nor the explicit Θ order for the original \(Y\) follows.

The estimates here are consequences of the classical linear sieve and CRT. The paper *When the sieve works* by A. Granville, D. Koukoulopoulos and K. Matomäki distinguishes its results for intervals starting at zero from its broader arbitrary-interval question. The present necessary conditions use the near-quadratic covering budget and specific missing-prime hypotheses. Research derivation, without a formalization of the linear-sieve analytic inputs or a priority claim. [Granville–Koukoulopoulos–Matomäki](https://dms.umontreal.ca/~andrew/PDF/GrKoMatv6.pdf)

## Explicit bounds when all the large factors exceed the prime budget

Assume more specifically that each of the \(k\) distinct prime divisors lies either at most \(k^\theta\) or at least \(k\). Put \(L=\log k\). For fixed \(1/4\le\theta<1/2\) and any fixed \(\epsilon>0\),
\[
 j(m)\ll_{\theta,\epsilon} k(\log k)^{(1-\theta)/(1-2\theta)+\epsilon}.
\]
For \(\theta=1/3\) this gives exponent \(2+\epsilon\) on the logarithm. Set \(y=kL^A\), with \(A>1\). The initial stock after the small primes is at least \((C_\theta+o(1))y/L\), where \(C_\theta=e^{-\gamma}f(1/\theta)/\theta=2\log((1-\theta)/\theta)\). For \(k\le p\le kL\), the upper sieve on \(H=y/p+O(1)\) consecutive indices leaves at most \((2+o(1))H/\log H\); here \(H\ge L^{A-1}+O(1)\to\infty\) and the fixed small primes contain all primes through \(H^{1/2}\). The row sum, by the effective prime number theorem and partial summation, is at most
\[
 (2+o(1))\frac yL\log\frac A{A-1}.
\]
Indeed \(1/\log p=(1+o(1))/L\) throughout, and \(\log(y/p)\) runs from \((A-1)\log L\) to \(A\log L\). For all actual \(kL<p\le y\), pad to \(\lceil y/(kL)\rceil+1\) positions so their total cost is \(O(y/(L\log L))\). For \(p>y\) there is at most one site per class, already within that allowance. A strictly positive stock remains exactly when \(2\log(A/(A-1))<C_\theta\), equivalently \(A>(1-\theta)/(1-2\theta)\). The same derivation works for \(0<\theta<1/4\) with \(A>1/(1-\exp(-C_\theta/2))\) using the general \(f\) in \(C_\theta\).

At the endpoint \(\theta=1/2\) there is the quantitative estimate
\[
 \limsup_{k\to\infty}\frac{\log(j(m)/k)}{\sqrt{\log k\,\log\log k}}\le 1/\sqrt2
\]
along all such moduli. Take \(y=k\exp(T)\) with \(T=c\sqrt{L\log L}\), \(c>1/\sqrt2\). The uniform near-parity lower bound of Iwaniec, explicitly recorded in Granville §1.4, gives at \(z=\sqrt k\)
\[
 S\ge [4+o(1)]\,yT/L^2.
\]
It has main term \(4y[\log(y/z^2)-O(1)]/(\log y)^2\). This explicit near-\(u=2\) result is needed here because an unspecified \(o(1)\) in the fixed-parameter linear sieve could dominate the vanishing relative margin. For \(k\le p\le kL\), \(\log(y/p)=T+O(\log L)=(1+o(1))T\), so their total cost is at most \((2+o(1))y\log L/(LT)\). Beyond \(kL\) the padding argument costs \(O(y/(LT))\), with the \(k\) singleton rows above \(y\) negligible as well. The comparison \(4T/L^2>2\log L/(LT)\) has a fixed relative margin under the stated choice of \(c\). This proves the claimed limsup. [Explicit interval-sieve estimate](https://dms.umontreal.ca/~andrew/PDF/SievingSiegel.pdf)
