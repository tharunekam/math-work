# Arbitrarily tight one-sided localization can coexist with positive derivatives

Let \(g\) be any positive nondecreasing function on a right neighbourhood of zero with \(g(\ell)=o(\ell)\). Fix a finite prime cutoff \(P\ge2\) and a finite set \(A\subset(0,1)\) disjoint from the finite Euler products \(R_m=\varphi(m)/m\) with \(m\mid\prod_{p\le P}p\). There is a singular, continuous, full-support probability law \(\mu\) on \([0,1]\) with the following simultaneous properties.

* \(X=W\prod_{p\le P}(1-1/p)^{B_p}\) has law \(\mu\), with independent ordinary Euler bits \(\Pr(B_p=1)=1/p\) and an independent \(W\in(0,1]\).
* The CDF \(F\) has a finite strictly positive two-sided derivative at every \(x\in A\), and a finite strictly positive right derivative at \(1/2\). In particular \(A\) can contain both \(3/4\) and \(5/8\) at every finite cutoff: a reduced denominator of a squarefree Euler product divides its squarefree label.
* For every sufficiently small \(\ell>0\), **all** maximizers of \(F(t)-F(e^{-\ell}t)\) are in \([1/2,e^{g(\ell)}/2]\). For every such \(\ell\) with \(F'(e^{-\ell}/2)=0\), each maximizer is **strictly** above \(1/2\). This includes Lebesgue-almost every small \(\ell\).
* Uniformly on compact subintervals of \((0,1)\), every interval of length \(h\) has mass \(\gg h/[1+\log(1/h)]\). For each finite-prefix anchor \(r=R_m\), as \(\ell\downarrow0\), the left mass equals \([1-F(e^{-\ell})]/\varphi(m)+O_{P,r}(\ell^{1/2})\) and its right mass is \(O_{P,r}(\ell^{1/2})\). The main term is the exact contribution of pattern \(m\) for sufficiently small \(\ell\).

Thus neither localization at an arbitrarily prescribed rate, nor this localization together with the singularity, window lower bound, and exact dependence on any prescribed finite family of Euler bits, guarantees even one width maximizing at \(1/2\) with a zero-derivative opposite endpoint. The construction is allowed to depend on \(P\); it does not identify the law with the infinite Euler product.

## The singular residual law

Work in the log coordinate \(z=\log X\le0\). Take a normalized positive reference density \(f\) on \((-\infty,0)\) equal to \(c/(s\log^2(1/s))\) at \(z=-s\) for \(0<s<s_0<e^{-3}\), for some constant \(c>0\). Take it continuous and bounded away from that endpoint, positive on all compact sets, and integrable at \(-\infty\). Put \(L(s)=c/\log(1/s)\) for \(s<s_0\). For each \(x\in A\cup\{1/2\}\) and each \(R_m>x\), specify \(\log(x/R_m)<0\) as an anchor. This finite set may be empty except for anchors at \(1/2\).

We redistribute the mass of each of a countable partition of intervals \(D\) using an affine copy of the following fixed law \(S\) on \([0,1]\). In a binary expansion choose independent digits with probability \(2/3\) of one at levels \(2^j\), \(j\ge0\), and \(1/2\) at all other levels. This is an atomless full-support singular law by the strong law on the exceptional levels (frequency \(2/3\) versus \(1/2\) under Lebesgue measure). An \(n\)-digit dyad has mass between \(c_1 2^{-n}/(1+n)\) and \(c_2 2^{-n}(1+n)\): the two factors at each exceptional level lie between \(2/3\) and \(4/3\), and there are at most \(1+\log_2 n\) such levels. Every interval of length \(u\) meets at most two dyads of length between \(u\) and \(2u\) and contains a dyad of length at least \(u/4\). Hence
\[
 S(J)\ll |J|^{1/2},\qquad
 S(J)\gg |J|/[1+\log(1/|J|)].
\]

Use cells of length \(\delta\le1\) satisfying \(\sup_D f\,\delta^{1/2}\le C_0\). In a small dyadic annulus \(s\in[b,2b]\) at zero subdivide to lengths at most \(\min(b^4,g(b/2)/100)\). In disjoint small dyadic annuli at distance in \([b,2b]\) from each of the finitely many interior anchors, on both sides, subdivide to lengths at most \(b^2\). The leftover intervals can be partitioned into cells of length at most one satisfying the displayed supremum bound. This is a countable disjoint partition up to endpoints and anchor points. Give each cell mass \(\int_D f\) redistributed by the scaled law \(S\), and give all endpoints zero mass. The resulting probability \(\eta\), the law of \(\log W\), is singular, atomless, and has full support on \((-\infty,0]\).

For every interval \(J\), all whole cells retain their integral. Each of at most two partial cells contributes at most \(C\sup_D f\,\delta^{1/2}|J|^{1/2}\) both for the redistributed mass and for the integral. Thus
\[
 \left|\eta(J)-\int_J f\right|\ll |J|^{1/2}.
 \tag{1}
\]
In particular \(\eta([-s,0])=L(s)+O(s^{1/2})\). At an interior anchor \(z_*\), a segment of length \(u\) with one endpoint \(z_*\) has only its other endpoint inside a partial cell; the whole mass of that cell is \(O(u^2)\). Hence both derivatives of the CDF of \(\eta\) at \(z_*\) equal \(f(z_*)>0\). On compact sets the lower bound claimed for \(\eta\) follows by splitting an interval into whole cells and at most two partial cells. If the whole cells cover less than half its length, one boundary cell contributes length at least \(|J|/4\), and the scaled lower bound for \(S\) applies, using \(\delta\le1\) and the positive local lower bound on the cell-average density. Boundary cells meeting a fixed compact lie inside a slightly larger compact or near zero, where \(f\) is bounded below as well.

## Endpoint comparisons

In the log law of \(X\), each \(c_m=\log R_m\) translates \(\eta\) and carries positive weight \(w_m=V(P)/\varphi(m)\), where \(V(P)=\prod_{p\le P}(1-1/p)\). The finitely many centres are distinct: cancel common primes, and compare valuations at the largest remaining prime. The largest weight \(w=V(P)\) occurs exactly at \(m=1,2\); all other weights are at most \(w/2\). The log law is singular. Its \(X\)-CDF derivative at \(x\in A\) is
\[
 \frac1x\sum_{R_m>x} w_m f(\log(x/R_m))>0.
\]
The same formula holds from the right at \(1/2\); the component ending there contributes zero on that side. The \(m=1\) component gives the compact lower window bound after change of coordinates. Near the upper endpoint 1 only \(m=1\) is active. Near any other finite-prefix centre, all other components contribute \(O(\ell^{1/2})\) in windows of length \(\ell\) by (1) away from their own endpoints. This proves the asserted cusp formulas, including the exact factor \(w_m/w\).

Write \(M_\ell(z)=\Pr(z-\ell<\log X\le z)\). Fix disjoint neighbourhoods of the finitely many \(c_m\). Away from these, \(M_\ell=O_P(\ell^{1/2})\). We first check that \(\eta((z-\ell,z])\) is maximized at its endpoint \(z=0\) for all small \(\ell\). Positive shifts only remove mass. A negative shift \(z=-v\) with \(0<v\le\ell\) loses \(L(v)+O(v^{1/2})\) and gains at most
\[
 C\frac{v}{\ell\log^2(1/\ell)}+C v^{1/2}
   =o(L(v)),
 \tag{2}
\]
uniformly. Indeed \((v/\ell)\log(1/v)\le\log(1/\ell)+1\) and \(v^{1/2}\log(1/v)=o(1)\) uniformly for \(v\le\ell\). For \(v\ge\ell\) the entire shifted interval has mass \(O(1/\log^2(1/\ell)+\ell^{1/2})\), since the reference density on the relevant radial range is bounded by \(C/(\ell\log^2(1/\ell))\); use (1). This is strictly smaller than \(\eta((-\ell,0])\).

Near each lower-weight centre, its own component therefore contributes at most \((w/2)\eta((-\ell,0])\) while the others contribute \(O_P(\ell^{1/2})\). Near \(c_1=0\) only the first component contributes, with maximum \(w\eta((-\ell,0])\), and at \(c=\log(1/2)\) this value is strictly exceeded because its own weight is \(w\) and the \(m=1\) component has full support. Thus all maximizers are near \(c\).

For \(z=c-v\) with \(0<v\le\ell\), (2) still gives strict loss because the other components' total gain is \(O_P(v^{1/2})\), uniformly as the opposite endpoint varies within this fixed neighbourhood. For \(v\ge\ell\) in the same neighbourhood the bound for an interval lying radially beyond \(\ell\), plus \(O_P(\ell^{1/2})\), again gives strict loss. For \(z=c+u\), \(0<u\le\ell\), all the components together gain at the top at most \(O_P(u)\) by the finite right derivative at \(c\). The component ending at \(c\) loses \(w\eta([-\ell,-\ell+u])\). If \(g(\ell)\le u\le\ell/2\), both radial endpoints lie in \([\ell/2,\ell]\). By construction their cells have length at most \(g(\ell)/100\), so whole cells within the interval give
\[
 \eta([-\ell,-\ell+u])\gg \frac{u}{\ell\log^2(1/\ell)}.
\]
This strictly exceeds the upper gain after multiplication by the fixed \(w>0\). For \(\ell/2\le u\le\ell\), use the lower bound at \(u=\ell/2\), which already dominates \(O_P(\ell)\). For \(u\ge\ell\) within the neighbourhood of \(c\), its own component contributes zero and the others give \(O_P(\ell^{1/2})\). This completes the global localization.

Finally put \(a=1/2\), \(b=a e^{-\ell}\). If \(F'(b)=0\), translating the window right by \(u\) in log coordinates gives
\[
 M_\ell(\log a+u)-M_\ell(\log a)
 =[F(ae^u)-F(a)]-[F(be^u)-F(b)]
 =aF'_+(a)u+o(u)>0
\]
for all sufficiently small positive \(u\) (the threshold may depend on \(\ell\)). Thus no such \(\ell\) maximizes at \(a\), despite the arbitrarily tight global bound. Singularity gives \(F'(b)=0\) almost everywhere and the monotone smooth change \(\ell\mapsto b\) preserves null sets locally. The missing information for the actual Euler law concerns the infinite residual distribution, including its behaviour on intervals finer than the maximizing-displacement bound.
