# Every slope occurs on both sides on a set of dimension at least 11/20

For the ordinary totient-ratio CDF \(F\), let \(E\) be the set of points where the cluster sets at \(h\downarrow0\) of both
\[
       (F(x+h)-F(x))/h,\qquad (F(x)-F(x-h))/h
\]
are the whole extended interval \([0,\infty]\). The two sides may attain a slope along different sequences. In each nonempty open \(U\subset(0,1)\), \(\dim_H(E\cap U)\ge11/20\) and \(\dim_P(E\cap U)=1\).

For squarefree \(v\ge3\), let \(z_v=\varphi(v)/v,\ h_v=1/(v(\log v)^3)\). Use two systems of open balls of radius \(h_v/4\), centered respectively at \(z_v-2h_v\) and \(z_v+2h_v\). By the companion prescribed-scale theorem, for each \(x\in U\) and all sufficiently small \(r\) there is a squarefree \(v\) with \(0<z_v-x\le r/16\), \(v\ll_x r^{-20/11}\log^5(1/r)\), by taking \(x\) as the midpoint of the working interval. The strict positive gap implies the selected indices escape every finite set as \(r\downarrow0\). Writing \(L=\log(1/r)\) gives \(h_v\gg_x r^{20/11}/L^8\). Therefore \(r=o(h_v^s)\) and \(h_v=o(h_v^s)\) for \(0<s<11/20\). Each system enlarged to radius \((h_v/4)^s\) covers every \(x\in U\) infinitely often. Only finitely many radii exceed any fixed positive threshold.

By Arnaud Durand, *Describability via ubiquity and eutaxy in Diophantine approximation*, Theorems 5.14 and 5.8, the limsup sets \(E_-, E_+\) of the original balls are both in Falconer's class \(\mathcal G^s(U)\). Use the enlarged radii as the base family and the shrinking power \(1/s\). This class is closed under countable intersections, and its members have Hausdorff dimension at least \(s\) on every open subinterval. They also have full local packing dimension by Proposition 5.9. https://www.numdam.org/article/AMBP_2015__22_S2_1_0.pdf

Extend \(F\) constantly beyond its endpoints. Set
\[
 Z=\bigcap_{j\ge1}\ \bigcup_{q\in\mathbb Q,\ 0<q<1/j}
       \{x\in U:(F(x+q)-F(x-q))/q<1/j\}.
\]
Continuity makes this a \(G_\delta\). The ordinary totient measure is singular, so \(F'=0\) Lebesgue almost everywhere and \(Z\) has full Lebesgue measure in \(U\). Thus \(Z\in\mathcal G^s(U)\) for every \(0<s\le1\), by the dyadic net-content characterization in Durand, Definition 5.7. At each of its points both quotients approach zero along a common sequence. For the classical singularity see Tenenbaum and Toulmonde, *Sur le comportement local de la répartition de l'indicatrice d'Euler*, https://doi.org/10.7169/facm/1229442631.

Prescribe all prime bits through \(v^2\) to be exactly the prime divisors of \(v\). This has probability \(\prod_{p\le v^2}(1-1/p)/\varphi(v)\gg1/(v\log v)\). Independently the remaining selected reciprocals have expected sum \(O(1/(v^2\log v))=o(h_v)\), and their sum bounds the decrease of the Euler ratio. Consequently \((z_v-h_v/4,z_v]\) has ordinary mass \(\gg1/(v\log v)\). This interval lies inside \([x,x+3h_v]\) on each ball centered at \(z_v-2h_v\), and inside \([x-3h_v,x]\) on the corresponding ball centered at \(z_v+2h_v\). On each of the two limsups the corresponding upper one-sided quotient is therefore infinite: witnessed quotients exceed a constant times \(\log^2 v\).

The same physical intersection \(Z\cap E_-\cap E_+\) is in \(\mathcal G^s(U)\) for every \(s<11/20\). At each point the continuous functions of \(h>0\) giving the two quotients have lower limit zero and upper limit infinity. The intermediate value theorem supplies every finite positive cluster value for each side. This proves the two dimension assertions. It excludes a finite positive derivative on this set, and does not decide whether such a derivative occurs elsewhere.
