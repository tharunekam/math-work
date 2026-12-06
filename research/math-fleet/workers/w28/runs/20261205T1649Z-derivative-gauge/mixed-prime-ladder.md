# Regeneration after the two largest primes

Use the hypotheses and notation of [the largest-prime ladder](largest-prime-ladder.md). A scale is the current logarithmic accuracy, initially \(\log H\). Write \(v,u\) for the largest and second-largest selected exponents at that scale, in descending order. A single-prime transition uses \(v\in(\alpha,1)\), \(\alpha=30/43\), and continues at scale \(v\) times the old scale. A two-prime transition uses
\[
 {\cal D}=\{15/28<v<\alpha,\quad 1/2<u<v\},
\]
and continues at scale \(u\) times the old scale. For a fixed finite word of these transition types and continuous tests compactly supported in their respective open domains, the conditional joint expectation tends to the product of the ordinary transition integrals
\[
 \int_\alpha^1g(v)\,dv,\qquad
 \int_{\cal D}g(v,u)\,\frac{dv\,du}{v}.
\]
This applies in both signs and on the linear prefix, under the finite positive ordinary derivative hypothesis. It describes the law restricted to paths on which the specified transitions succeed.

## Deterministic kernel for the two-prime step

Use smooth dyadic partition factors \(\beta(p/U),\eta(q/V)\) for the smaller and larger prime. Write \(U=H^{u+O(1/\log H)}, V=H^{v+O(1/\log H)}\). On a compact subset of \({\cal D}\), \(U/V=o(1)\) with a fixed power margin. Use the weighted two-prime inverse estimate proved in [the directional transfer](two-prime-directional-transfer.md), for the fine interval \(I\) and with no other inserted shifts. For every residual ordinate \(z\), the sum of odds in the dyads for which \(z+w(p)+w(q)\in y+hI\) equals the corresponding continuous prime-odds convolution, with uniform absolute error \(o(hU/(\log U\log V))\); both vanish outside \(|y-z|\le C/U\). The same statement holds for a fixed smooth compactly supported fine test \(f\) by interval approximation. The strict uniform short-interval margins here follow from \(v>15/28,\ u>1/2,\ u>\alpha v\); the last inequality follows already from \(\alpha^2<1/2\). Taking the support compact avoids comparable dyads.

In the continuous convolution, after multiplying the ordinate by \(U\), the smaller-prime jump has smooth compactly supported density
\[
 (\log U)^{-1}\bigl[K(s)+o(1)\bigr],\qquad K(s)=\beta(1/s)/s .
\]
This follows by the change of variables \(s=Uw(p)\) in \(dp/((p-1)\log p)\), with convergence uniform on the whole line when the weight is extended by zero. The larger-prime rescaled jump is \(O(U/V)=o(1)\); its integrated odds are \((\int\eta(z)\,dz/z+o(1))/\log V\). The fine interval has rescaled size \(hU=o(1)\). The conditional pair-sum kernel is therefore, uniformly in \(z\),
\[
 \frac{hU(\int f)}{\log U\log V}
      \left(\int\eta(z)\,\frac{dz}{z}\right)K(U(y-z))
 + o\!\left(\frac{hU}{\log U\log V}\right)
        {\bf1}_{|y-z|\le C/U}.
\]
Against any bounded, possibly changing configuration functional \(A\), the integrated error is \(o(h/(\log U\log V))\), by the full-law upper derivative bound at \(y\). No smoothness of \(A\) enters.

## Ordered deletion and the void

In the odds identity the two selected bits are cleared; their replacement by ordinary residual bits gives the additional indicators \(B_p=B_q=0\). Fix constants \(c,C\) so the smaller dyad and \(U\) are in \([cU,CU]\). First restrict the cleared configuration to have no selection in \((cU,H]\) (choose \(c\) strictly below the support). This event forces both zero indicators and guarantees that the inserted primes are the two largest. Conversely, an actual ordered largest pair in these dyads omitted by that extra restriction has a third mark in \([cU,CU]\). Bound this omitted contribution by dropping the two zero indicators and all other restrictions, keeping just that third-mark test on the cleared configuration. The deterministic kernel and the smooth-window late-tail estimate in the ladder note, with a cutoff immediately below \(cU\), give \(O(h/(\log^2 U\log V))+o(h/(\log U\log V))\): the dyad occupancy has ordinary probability \(O(1/\log U)\) independently of the small prefix. Summed over \(O((\log H)^2)\) dyad pairs this is \(o(h)\). Any residual statistic here is bounded.

On the restriction, the remaining largest primes up to \(p\) coincide with the largest primes up to \(U\). The adjacent ratio errors from replacing \(p,q\) by \(U,V\) are \(O(1/\log U)\) on the compact test domains. The upper void on \((CU,H]\) factors in the smooth coarse window by the same tail estimate; changing the lower endpoint of the void between \(cU, U, CU\) costs \(O(1/\log U)\) relative on the coarse scale. Its probability is \((1+o(1))\log U/\log H\). The rest of the test now uses only primes up to \(U\), and the coarse fine-window shape is the fixed reflected \(K\). Apply induction on the number of remaining transitions at scale \(U\); its initial smooth weight integrates to \(\int\beta(s)ds/s=\log2\). A dyad pair contributes, apart from subsequent ordinary integrals, the term
\[
 \frac{Lh(\int f)(\log2)^2}{(\log H)(\log V)}g(v,u)
     +o\!\left(\frac h{(\log H)^2}\right).
\]
The dyadic Riemann sum gives \(du\,dv/v\). A first single-prime transition uses the ordinary single-step argument in the ladder note with the same induction hypothesis. Finite induction proves the mixed law. Smooth initial windows extend to bounded intervals using the full derivative; the smooth-window tail estimate transfers to the linear prefix.

## Conditional entropy

An accepted single transition supplies gain \(2v-1\) and restart factor \(v\). An accepted pair supplies gain \(v+2u-1\) and restart factor \(u\). To see the latter, the two deleted primes contribute \(u+v\) to the log denominator in current units. The remaining ratio is within \(O_J(H^{-t u})\) of \(x\), at current relative scale \(t\), so the moving-cylinder bound supplies the new floor \(u\) in current units. This replaces the previous floor \(1\). On each word of bounded depth these deterministic bounds telescope with one final \(o_J(1)\) cost. Smooth minorants in the disjoint transition domains, then increasing compact exhaustion and summation over finite words, give a lower bound for the conditional mean excess over \(1\) of \(G(1+R+\cdots+R^{J-1})\). Here \(\alpha=30/43,\ c=15/28\) and
\[
 \begin{split}
 G&=\alpha(1-\alpha)+
     \int_c^\alpha\int_{1/2}^v\frac{v+2u-1}{v}\,du\,dv\\
  &=\alpha(1-\alpha)+\alpha^2-c^2-\tfrac32(\alpha-c)+\tfrac14\log(\alpha/c),\\
 R&=(1-\alpha^2)/2+
     \int_c^\alpha\int_{1/2}^v\frac{u}{v}\,du\,dv\\
  &=(1-\alpha^2)/2+(\alpha^2-c^2)/4-\tfrac18\log(\alpha/c).
 \end{split}
\]
The finite-depth bounds apply regardless of what happens on an unaccepted transition. Since \(R<1\), the entropy identity in the ladder note yields
\[
 \liminf_{H\to\infty}
 \frac{\operatorname{Ent}(m\mid Y_H\in y+H^{-1}I)}{\log H}
 \ \ge\ G/(1-R)=0.3218130580307\ldots .
\]
A finite positive derivative would require this information cost at every fine accuracy. An arithmetic upper estimate, or any contradiction with this requirement, remains open.
