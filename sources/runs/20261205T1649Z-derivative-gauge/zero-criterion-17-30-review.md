# Independent review of the smaller-cutoff zero-derivative criterion

The contraction proves the criterion at \(b=17/30\), including a separate left-derivative criterion. Let \(H=1/h\), \(a=30/43\), \(Y_K=\sum_{p\le K}B_p\log(p/(p-1))\), and \(\nu_K=\operatorname{Law}(Y_K)\). Use the full law \(\mu=\operatorname{Law}(Y)\) and an interior centre \(y\). The sufficient range below the endpoint is every fixed \(1/2<b\le a\) satisfying

\[
C(b)=1-b+\tfrac12\log\frac{2a-1}{2b-1}<1.
\]

In this range the ordinary derivative is zero exactly when \(\nu_{h^{-b}}([y-h,y+h])=o(h)\). The full **left** derivative is zero exactly when \(\nu_{h^{-b}}([y-h,y))=o(h)\). The exclusion of the centre in the latter condition also permits attained centres. The exponent \(17/30\) gives \(C(b)=13/30+\tfrac12\log(255/86)=0.9767914578\ldots\). The fourth-degree partial sum for \(\exp(17/15)\) exceeds \(255/86\), proving strictness with rational arithmetic. The discarded-prime bounds used below are the prime kernel and terminal estimates of `fixed-power-prefix-derivative.md` and the Brun–Titchmarsh calculation in `smaller-cutoff-sieve.md`.

## Localization and deletion

Write \(D_-(u)=\mu([y-u,y])/u\), \(D_+(u)=\mu([y,y+u])/u\). Set \(D=\max(D_-,D_+)\) in the two-sided proof and \(D=D_-\) for the left alone. Use the localized bound

\[
M(h)=\sup_{2h\le u\le C_0h^b}D(u)
\]

with a fixed sufficiently large \(C_0\). Fix exponents \(a<c<d<1\), a small \(0<\epsilon<1\), and finite partitions of \([b,c]\) and \([c,d]\). The bottom cutoff is \((2h)^{-b}\); constant cutoff factors have no effect on the estimates below. Let \(I\) be one full half-window, of width one in units of \(h\).

For a full hit with some mark \(H^d<p\le H\), delete one such prime and sum the resulting odds. On \((H^d,H/(\log H)^2]\) the strict short-interval PNT applies. Its inverse-prime kernel integrated against the lower-side cumulative \(\mu([y-u,y])\le uM(h)\) costs \([\log(1/d)+o(1)]hM(h)\). Both original half-windows delete to ordinates strictly below \(y\) here because \(w(p)/h\to\infty\). The kernel uses only radii between a constant times \((\log H)^2/H\) and a constant times \(H^{-d}\). The outer dyadic boxes between \(H/(\log H)^2\) and \(H\) cost \(O(hM(h)\log\log H/\log H)\) by Brun–Titchmarsh. Use radius \(\max(2h,C/Q)\) for a box at \(Q\). For the event of a full hit with \(W_H=Y-Y_H>\epsilon h\), Markov and one-mark deletion cost \(O_\epsilon(hM(h)/\log H)\), since \(w(p)\le 2h\) for \(p>H\). For a left hit every deleted test interval stays below \(y\), including in these terminal bounds. For a right hit the terminal estimates may use both sides.

All remaining full hits have no mark in \((H^d,H]\) and \(W_H\le\epsilon h\). The corresponding prefix lies in the original test interval enlarged to the left by \(\epsilon h\), of width \(wh\) with \(w=1+\epsilon\). For the left test its right endpoint is strictly excluded since \(W_H>0\) almost surely by independent Borel–Cantelli. The no-mark probability through \(H\) is independent of the prefix.

In each finite band \((H^s,K]\) with \(K=H^t\), the prefix hit probability with any band mark is bounded by the sum of the single-mark deletion odds. At a deleted ordinate \(v\), \(u=y-v\) lies in \([l,r]\), with \(l=1/(2K)\), \(r\ll H^{-s}\). Constant factors can be enlarged for the bottom cutoff. Restart the cumulative at \(l\) by setting \(G(u)=\nu_K([y-u,y-l])\). The independent nonnegative tail satisfies \(\mathbb E W_K\ll1/(K\log K)\), so

\[
G(u)\Pr(W_K\le l)\le\mu([y-u,y]),\qquad
G(u)\le (1+O(1/\log K))uM(h).
\]

This estimate uses only the left full mass, includes any atom at \(u=l\), and holds uniformly because \(l\gg h^d\gg h\), \(r\ll h^b\). It also avoids any need to control the prefix atom at \(y\).

On \([b,c]\) the prime kernel is bounded by \((2+o(1))wh/[u\log(h/u^2)]\). On \([c,d]\) it is bounded by \((1+o(1))wh/[u\log(1/u)]\). For the latter bound, the unconstrained inverse-prime interval at \(q=(1-e^{-u})^{-1}\) has length \((w+o(1))hq^2\); on every such band \(2-1/c>17/30\), providing a fixed positive power margin in the uniform short-interval PNT. Apply this upper bound before clipping, so interval endpoints cost at most the same estimate. The odds are \((1+o(1))/q\). Both kernels decrease with \(u\) on their relevant ranges. For the corresponding decreasing function \(f\) after removal of its constant coefficient, Stieltjes integration gives

\[
\int_{[l,r]}f\,dG\le(1+o(1))M(h)\left(lf(l)+\int_l^r f(u)\,du\right).
\]

Here \(lf(l)=O(1/\log H)\). Thus a Brun–Titchmarsh band costs at most \([w\log((2t-1)/(2s-1))+o(1)]hM(h)\), and a PNT band costs at most \([w\log(t/s)+o(1)]hM(h)\). The finite proportions obtained from Mertens multiply the contribution at upper band edge \(H^t\) by \(t+o(1)\), the probability of avoiding all primes between that edge and \(H\). This follows by partitioning according to the highest occupied band and including the already imposed avoidance above \(H^d\). The surviving bottom prefix lies in \([y-2h,y+2h]\), or in \([y-2h,y)\) for the left test. At cutoff \((2h)^{-b}\) it contributes \(o(h)\) by the single stated hypothesis applied at radius \(2h\).

## Contraction and converse

For fixed \(c,d,\epsilon\), the finite-partition coefficient tends with the mesh to

\[
\log(1/d)+(1+\epsilon)\left(c-b+\tfrac12\log\frac{2c-1}{2b-1}+d-c\right).
\]

The two integral factors arise from \(\int_b^c2t\,dt/(2t-1)\) and \(\int_c^d t\,d\log t\). As \(d\uparrow1\), \(c\downarrow a\), and \(\epsilon\downarrow0\), the coefficient tends to \(C(b)\). Choose these constants and a sufficiently fine fixed partition to give a strict margin before taking \(h\downarrow0\). The localized recurrence is \(D(h)\le o(1)+\kappa M(h)\) at all sufficiently small scales for one fixed \(\kappa<1\). Descending dyadic induction gives boundedness, since the radii in \(M(h)\) are at least \(2h\) and \(D(u)\le1/u\) away from zero. Now \(C_0h^b\to0\), hence \(\limsup_{h\downarrow0}M(h)\le\limsup_{u\downarrow0}D(u)\). The recurrence forces this finite nonnegative limsup to vanish. The localization is essential in this last step.

Conversely, at any fixed \(0<b<1\), independent avoidance of marks in \((h^{-b},h^{-1}]\) and \(W_{h^{-1}}\le h\) has probability tending to \(b\). A symmetric prefix hit then yields a full hit in \([y-h,y+2h]\), giving the two-sided converse. For a left derivative alone, split \(0<y-Y_{h^{-b}}\le h\) into bins \(u/2<y-Y_{h^{-b}}\le u\) with \(u=2^{-j}h\). Avoiding through \(V=8/u\) and requiring \(W_V\le u/4\) occurs independently with probability \(\gg \log(h^{-b})/\log V\), uniformly in \(j\). Such a hit gives \(Y\in[y-u,y)\). Thus the bin mass is \(\ll uD_-(u)\log V/\log(h^{-b})\). The sum of these bounds is \(O_b(h\sup_{0<u\le h}D_-(u))=o(h)\), since \(\sum_j (1+j)2^{-j}<\infty\). No assumption about the right derivative is needed in the left test. The criterion still requires an arithmetic estimate of the finite count at the particular centre where it is applied.
