# Independent review of the two subendpoint counts

The necessary bounds pass review assuming the endpoint implication in `fixed-power-half-window.md`. The argument uses the ordinary finite derivative on both sides. The prime-deletion and integration estimates give the claimed constants for every fixed exponent in the stated range. The arithmetic conclusion leaves open the existence of an individual centre with a finite positive derivative.

## Checks on the probability bounds

1. Write \(W_K=Y-Y_K\). Independence gives the upper bound for the coarse prefix interval after division by \(\Pr(W_K\le\epsilon u)=1-o_\epsilon(1)\). For the lower bound, deletion in the full marked law replaces \(B_p\) by \((1-B_p)/(p-1)\) and shifts the test interval down by \(w(p)\). For \(Ku\ge1/3\) this shift is at most \(6u\). The mass of the resulting common envelope is \(O_L(u)\). The Markov-weighted deletion error is thus \(O_{L,\epsilon}(1/(K\log K))=O_{L,\epsilon}(u/\log K)\). All these errors are uniform as \(K\to\infty\) and \(u\to0\) in the specified range.
2. The same deletion identity in the prefix law gives (2) by the union bound. The inverse derivative has magnitude \(q(q-1)\). Relative variation across the candidate interval is \(O(hq)\), uniformly small up to \(2K\). The unclipped interval length \(H=(1+o(1))hq^2\) tends to infinity uniformly since \(2\beta-1>0\). Applying Brun–Titchmarsh before clipping gives the factor \(2+o(1)\) after multiplying by the prime odds. This handles endpoint rounding for open and closed intervals alike.
3. The kernel decreases with \(u\) once \(\log(q^2/Z)>2\). The coarse estimate has error at most \(o(1)u\) uniformly, so integration by parts costs \(o(1)\bigl(ak(a)+bk(b)+\int_a^b u(-k')\bigr)=o(1)\). Boundary atoms are at most \(O_L(u)\) and give \(O_{L,\beta}(1/\log Z)\). In the integral in \(q\), changing \(1/(q-1)\) to \(1/q\) costs \(o(1)\). The substitution \(v=\log(q^2/Z)\) gives \(\tfrac12\log((2\theta-1)/(2\beta-1))\). This cancels the factor two from the sieve. Each fixed band has the same calculation with its own upper cutoff.
4. The highest occupied band gives a disjoint partition. Avoidance above its upper edge is independent and tends to \(s_j/\theta\). Taking \(h\downarrow0\) at each fixed partition before refining it gives the stated integral of \(2s/(2s-1)\). The threshold is \(0.56398515009\ldots\); at \(\beta=3/5\) the lower coefficient is \(1-(5/6)\log(85/43)=0.4321240493\ldots\).

## Arithmetic conclusion and a quantitative refinement

An attained centre would put an atom of normalized weight asymptotic to a positive constant times \(1/(h\log(1/h))\) in the upper count. At a nonattained centre the squarefree weights, the conversion via \(|\varphi(m)-xm|\sim\varphi(m)\delta_m\), and the Tonelli estimate in (3) are correct. Markov's inequality on the sum of both sector counts gives their simultaneous removal outside a set of annular measure tending to zero. One wording clarification is that a term can contribute only for \(\delta_m\le h\le(P^+(m))^{-1/\beta}\), subject to the chosen endpoint convention.

There is also a necessary lower bound on the series inside each moving distance range. Let \(c_\beta\) be the theorem's dimensionless lower coefficient. On **each** strict sign of \(\log(r_m/x)\), for every fixed \(C>1\),

\[
\liminf_{T\to\infty}
\sum_{\substack{m\ {\rm squarefree}\text{ on that sign}\\
e^{-CT}\le\delta_m\le e^{-T},\ P^+(m)\le\delta_m^{-\beta}}}
\frac{1}{\varphi(m)\delta_m\log^2(1/\delta_m)}
\ \ge\ e^\gamma\beta c_\beta L\log C .
\]

Indeed the same bound for a normalized prefix window holds with lower coefficient \(|I|c_\beta L\) for any fixed bounded interval \(I\) of positive length. The endpoint paper gives flatness on such intervals. Translating the test interval changes the inverse-prime range by \(O_I(hq^2)\) at each end, and its full length becomes \((|I|+o(1))hq^2\). The integrated bound scales by \(|I|\) because \(\log(|I|hq^2)/\log(hq^2)\to1\) uniformly. All avoidance factors are unchanged.

Use \(I=[1/2,1]\) or \([-1,-1/2]\). Integrate its normalized count with \(dh/(h\log(1/h))\) from \(2e^{-CT}\) to \(e^{-T}\). The lower limit of the integral is at least \(c_\beta L\log C/2\). Each contributing \(m\) satisfies the displayed distance and prime bounds, and can appear only for \(h\in[\delta_m,2\delta_m]\). Mertens gives the avoidance product uniformly as \((e^{-\gamma}+o(1))/(\beta\log(1/h))\). On this interval the ratio \(\log(1/h)/\log(1/\delta_m)\) tends to one uniformly, and \(\int_{\delta_m}^{2\delta_m}h^{-2}dh=1/(2\delta_m)\). The contribution is therefore at most \((e^{-\gamma}/(2\beta)+o(1))/(\varphi(m)\delta_m\log^2(1/\delta_m))\). This proves the bound. Any family satisfying (3) can be removed because its weight in these shrinking distance ranges tends to zero. An upper estimate for the arithmetic sum over the complementary integers remains necessary to obtain a contradiction by this route.
