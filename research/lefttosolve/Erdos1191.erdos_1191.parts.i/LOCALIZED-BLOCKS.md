# Dense intervals of localized differences in a sparse infinite Sidon set

Write \(D_{R,q}(t;X)\) for the number of distinct multiples of \(q\) in \([1,t)\) equal to \(b-a\) for some \(a,b\in A\) with \(R<a<b\le X\). There is an infinite Sidon set \(A\) with
\(\liminf_{x\to\infty}A(x)\sqrt{\log x/x}=0\) and an increasing sequence of integers \(N_k\) with the following property. Fix \(R\ge0\) and \(0\le\alpha<1/2\), and put \(\beta=2-2\alpha\). For every sufficiently large \(k\), every integer
\[
256N_k^{1/\beta}\le t\le N_k,\qquad 1\le q\le t^\alpha ,
\]
satisfies
\[
D_{R,q}\bigl(t;t\lfloor t^{1-2\alpha}\rfloor\bigr)\ \ge\ \frac{t}{16q}.
\]
At \(t=N_k\), the elementary construction below improves the coefficient to \(1/4-o(1)\), uniformly in these \(q\). Using Singer difference sets as the finite blocks improves this to \(1/2-o(1)\). The same block sequence works for all fixed \(R,\alpha\). The normalized counting function actually tends to zero uniformly across these intervals of \(t\).

## A finite Sidon block

Use the classical Erdős–Turán quadratic-residue construction. For an odd prime \(p\), take \(N=2p^2\), \(r_i\) the least nonnegative residue of \(i^2\) modulo \(p\), and \(s_i=2pi+r_i\) for \(0\le i<p\). These \(p\) increasing integers lie in \([0,N)\). If \(j=i+h\), then \(s_j-s_i\) lies strictly between \(2ph-p\) and \(2ph+p\), so the integer gap determines \(h\). Modulo \(p\) the gap is \(2hi+h^2\), which determines \(i\), since \(1\le h<p\). Every positive difference has a unique representing pair.

Alternatively, take a Singer perfect difference set modulo \(N=p^2+p+1\), using the representatives in \([0,N)\). It has \(p+1\) elements and its nonzero directed differences modulo \(N\) are distinct. Hence its ordinary positive differences are distinct as well. The argument below uses the size and uniqueness, so it does not require controlling which direction of a cyclic difference crosses the endpoint. [Singer, *A theorem in finite projective geometry and some applications to number theory* (1938)](https://doi.org/10.1090/S0002-9947-1938-1501951-4)

## Joining the blocks

Let \(F\) be the finite Sidon set constructed so far and \(m=|F|\). Start, for example, with \(F=\{1\}\). Each positive difference of \(F\) occurs in at most one pair of the chosen new block. Delete one endpoint of every such pair. This costs at most \(\binom m2\) elements. Call the remaining block \(T\). Translate it by \(2N\). Choose \(N>2\max F\). The internal differences of \(F\) and \(T\) are disjoint and each is below \(N\). Every difference between \(2N+T\) and \(F\) is greater than \(N\). If two such cross differences agree, subtracting shows either the two pairs coincide or a nonzero difference occurs inside both old and new blocks. Thus \(F\cup(2N+T)\) is Sidon.

At step \(k\), choose \(p\) so large that \(m^2/\sqrt N\to0\) along the successive steps. Impose also \(m^2/N^{1/3}\le1/k\), \(\max F<\sqrt N\), and \(m\sqrt{\log(\sqrt N)/\sqrt N}\le1/k\). All are possible with fixed \(F\) at this step. Pass to the increasing union. For \(\sqrt N\le t\le N\), its counting function equals \(m\), since the new block begins at \(2N\) and later blocks lie beyond it. The normalization is decreasing on \([e,\infty)\), giving the asserted uniform sparsity. Every fixed deletion \(R\) eventually precedes the whole new block.

## Pair count within one block

Let \(M=|T|\). For the elementary block \(M/\sqrt N\to1/\sqrt2\), and for Singer \(M/\sqrt N\to1\). In either case, once \(k\) is sufficiently large,
\[
 M\ge(2/3)\sqrt N,\qquad M\le(3/2)\sqrt N.
\]
For integers \(1\le t\le N\), split \([2N,3N)\) into \(J=\lceil N/t\rceil\le2N/t\) consecutive bins of at most \(t\) integers, then split each bin by residue modulo \(q\). Cauchy–Schwarz on the \(Jq\) occupancies gives at least
\[
 \frac12\left(\frac{M^2}{Jq}-M\right)
 \ \ge\ \frac12\left(\frac{2t}{9q}-\tfrac32\sqrt N\right)
\]
unordered same-bin, same-residue pairs. Each supplies a distinct positive multiple of \(q\) below \(t\). Since \(t\ge256N^{1/\beta}\) and \(q\le t^\alpha\), we have \(t/q\ge256^{1-\alpha}\sqrt N\ge16\sqrt N\). The pair count is therefore at least \((2/9-3/32)t/(2q)=37t/(576q)>t/(16q)\). All endpoints are below \(3N\). Indeed \(t\lfloor t^{1-2\alpha}\rfloor\ge t^\beta-t\ge256^\beta N-N>3N\). At \(t=N\), use \(J=1\) without rounding. Then \(D_{R,q}(N;3N)\ge(M^2/q-M)/2\) and \(qM/N=o(1)\) uniformly for \(q\le N^\alpha\), giving the sharper coefficients.

## What successive scales can detect

This construction also has thin localized horizons. Put \(u_k=\lfloor N_k^{1/3}\rfloor\). For every fixed \(\alpha<1/2\), \(u_k\lfloor u_k^{1-2\alpha}\rfloor<2N_k\), so only the old \(m\) points can contribute. In particular,
\[
D_{R,1}\bigl(u_k;u_k\lfloor u_k^{1-2\alpha}\rfloor\bigr)/u_k
\ \le\ \binom m2/u_k \ \longrightarrow\ 0.
\]
A universal thinness argument would therefore need to select its horizons using the behavior of \(A\) across scales. A single horizon, even supplemented by an entire polynomial interval of neighboring horizons and every modulus in the displayed range, can have uniformly dense localized supports for a genuine Sidon set of zero critical liminf.
