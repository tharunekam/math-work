# Supporting minima forced by an individual positive tangent

Let \(\mu\) be the ordinary Euler law, \(F\) its continuous singular CDF. Suppose \(F'(x)=d\in(0,\infty)\) at an interior point and put \(E(r)=\sup_{|t|\le r}|F(x+t)-F(x)-dt|\). A fixed class of genuine local minima of \(F(t)-(d/2)t\) then occupies \(\gg_{x,d} r/h\) cells of length \(h\) meeting \([x-r,x+r]\) whenever \(C_{x,d}E(r)\le h\le r\) and \(r\) is small. Throughout the class there are fixed constants \(a,c,C,r_0>0\) with \(a\le y\le 1-a\) and
\[
 \mu((y,y+s])\ge cs,\qquad \mu([y-s,y])\le Cs
                          \qquad(0<s<r_0).                               \tag{1}
\]
The neighborhood on which a point is an actual local minimum can depend on the point; the constants in these two separate cone inequalities are uniform. For general \(0<h<r\), this same class occupies at most
\[
  O_{x,d}\!\left(\frac rh\,\min\left\{1,\
    \frac{A(r)+\log(2\log(1/h))}{\log(1/h)}\right\}\right)         \tag{2}
\]
such cells, where \(A(r)=\log^2(1/r)/\log\log(1/r)\) (equivalently one may use a fixed enlargement of the displayed \(r\)-interval). This local estimate uses Euler arithmetic. In particular it gives \(\log(1/E(r))\ll_{x,d}\log^2(1/r)/\log\log(1/r)\). The ordinary-cylinder polynomial lower bounds in b1b7aa4950417c496dac4effe01ca709b8b92631 are stronger for \(E(r)\) itself. The distinct assertion here is (2) for the actual supporting points, at all fine scales, together with the necessary lower occupancy.

## Excursions and uniform one-sided bounds

Choose fixed \(R_0>0\) so the closed \(2R_0\)-neighborhood is interior and the tangent error there is at most \(d|t|/16\). Set \(G(t)=F(t)-(d/2)t\) on \([x-R_0,x+R_0]\), and \(M(t)=\min_{t\le z\le x+R_0}G(z)\). This is continuous and nondecreasing. The open set \(\{G>M\}\) has full length: a point with \(G'=-d/2\) (Lebesgue-almost every point by singularity) cannot minimize its forward values. On every component \((a_1,b_1)\) in the interior, \(M\) is constant and equals \(G(b_1)\); this follows by the first location attaining the forward minimum. The right endpoint is a genuine local minimum, since \(G>G(b_1)\) immediately to its left and \(G(z)\ge G(b_1)\) to its right up to \(x+R_0\).

For a component meeting \([x-r/8,x+r/8]\), both endpoints belong to \((x-r/2,x+r/2)\) for small \(r\). Indeed the bounds at the fixed neighborhood ensure every \(z\ge x+r/2\) has \(G(z)>G(t)\) for any central \(t\), and \(G(x-r/2)<G(b_1)\) since \(b_1\ge t\) and \(b_1<x+r/2\); use the local tangent bound on \([x-r,x+r]\) for the latter comparison. The lower endpoint cannot straddle this point. Comparing \(G(a_1)=G(b_1)\) with the line of slope \(d/2\) now gives \(b_1-a_1\le4E(r)/d\).

Each right endpoint has the first inequality of (1) with \(c=d/2\) up to a fixed radius. The second holds with \(C=d/2\) for \(s\le b_1-a_1\), directly from the excursion, and with \(C=O_d(1)\) for \(r\le s\le R_0/4\) by the fixed tangent estimate at \(x\). For the intermediate sizes, if \(\mu([b_1-s,b_1])>Cs\) at some \(b_1-a_1<s<r\), the entire excursion belongs to the uncentered maximal set at level \(C\) for the restriction of \(\mu\) to \([x-2r,x+2r]\). The one-dimensional weak (1,1) inequality bounds the length of their union by \(O(\mu([x-2r,x+2r])/C)\ll_d r/C\). Choose fixed sufficiently large \(C=C(d)\). The remaining excursions cover length \(\gg r\) in the central interval and have uniform cone endpoints. Their lengths are \(O_d(E(r))\); for \(h\ge C_d E(r)\) their union is covered by bounded enlargements of the mesh cells containing good endpoints. This proves the lower occupancy including distinctness of the cells. No lower bound on each individual excursion length or supporting radius is required.

## Uniform separation from Euler ratios and localized stopped paths

The left upper inequality of (1) implies uniformly that every squarefree \(v\) with \(R_v>y\) has \(R_v-y\gg1/[v\log^2(2v)]\). Here is the direct cylinder check. Write \(\delta=R_v-y\) and suppose \(\delta\) small with \(v\delta<a/8\); the complementary cases already satisfy a uniform inequality. Choose one prime \(p\in[a/(4\delta),a/(2\delta)]\), all larger than \(v\), prescribe the bits through \(\delta^{-2}\) to be exactly \(v p\), and take the remaining reciprocal sum at most \(\delta\), which has probability \(1-o(1)\) by Markov. Each ratio lies in \([y-C_a\delta,y]\). Summing the disjoint cylinders gives mass \(\gg_a 1/[v\log^2(1/\delta)]\) by the PNT in a fixed multiplicative interval and Mertens. Comparing to the uniform left upper mass and inverting \(u\log^2(1/u)\) for small \(u\) proves the asserted separation. Thus (1) implies the stopping theorem e87727cac8e710adbf1c820cc27b525012bea8cf with right windows \((y,y+h]\) instead of translated windows; its gap-before-crossing proof requires only \(y<R\le y+2h\).

We detail the localization sharpening that theorem. Let \(L_r=\log(1/r)\), \(L_h=\log(1/h)\). For \(L_h\le100L_r\), (2) is trivial for sufficiently small \(r\). Otherwise reveal bits through a dyadic \(b\in[r^{-2},2r^{-2}]\). If no dyadic block beyond \(b\) has ordinary mark count greater than the square of its index, the reciprocal tail is \(O((\log b)^2/b)=o(r)\). All fine hits in the enlarged \(r\)-interval then require \(R_{v_0}\in[x-C_1r,x+C_1r]\) for the revealed product \(v_0\). This prefix event has ordinary probability \(O_x(r)\): independently the remaining loss is at most \(r\) with probability \(1-o(1)\), and \(x\) has finite upper density. For its log moment,
\[
    \mathbb E[{\bf1}_{\rm prefix\ event}\log(2v_0)]
                         \ll_x r L_r^2/\log L_r.                        \tag{3}
\]
Indeed \(\log v_0\le N\log b\) for the ordinary count of mean \(O(\log L_r)\); at \(N>K L_r/\log L_r\), for fixed large \(K\), its unconditioned first tail moment is \(O(r^2)\) by the Chernoff inequality (or direct summation of \((e\mathbb EN/j)^j\)). Else use the displayed threshold and the prefix probability.

After this reveal, every successful fine hit with no later flagged block must obey \(p\le\theta(v_0u)=C(v_0u)(1+\log(v_0u))^4\) until \(v_0u>\sqrt{1/h}\) by the reciprocal-tail and separation argument of e87727ca. For \(v_0>e^{L_h/16}\) the trivial bound on the conditional probability costs \(O(\log(2v_0)/L_h)\). For smaller \(v_0\), majorize the rule before crossing by \(p\le t u\), with
\[
                  t=\max(2b,Cv_0(1+L_h)^4).
\]
The maximal prefix with this relaxed rule, using primes strictly larger than \(b\), must have product \(u>e^{7L_h/16}\), and it has \(t\)-dense divisors. The latter follows inductively: the intervals \([s,ts]\) for all divisors \(s\) cover \([1,tu]\), and after appending \(p\le tu\) their union with the dilates by \(p\) covers \([1,tup]\). Its conditional stopping probability is \(V(tu)/(V(b)\varphi(u))\) as in the cited stopped-law proof. Infinite chains have zero conditional probability also for this fixed \(b,t\) at the given horizon: the same first-crossing argument in that paper applies using (for fixed \(t\)) the usual \(O_t(z/\log z)\) dense-divisor count, or the following rough count once \(z\) is large.

Use É. Saias, *Entiers à diviseurs denses 2*, Journal of Number Theory 86 (2001), 39--49: the number up to \(z\) with \(t\)-dense divisors and least prime factor exceeding \(b\) is \(O(z\log(t/b)/(\log z\log b))\) uniformly for \(z\ge t\ge b+b^{0.535}\ge3,\ z\ge b^5,\ t\ge t_0\). Throughout \(z\ge e^{7L_h/16}\), all conditions hold: \(b\le e^{0.03L_h}\), \(t\le e^{L_h/8}\), \(t\ge2b\) eventually. On \(R\ge a\), \(1/\varphi(u)\le1/(au)\). Partial summation with the factor \(V(tu)/V(b)\ll\log b/\log u\) gives a conditional success probability
\[
            \ll_a \frac{\log(t/b)}{L_h}
            \ll \frac{\log(2v_0)+\log(2L_h)}{L_h}.
\]
If a flag occurs later, sum over the last such block exactly as in e87727ca, discarding the no-later-flags requirement after deterministic inclusion. Its summed probability of success is \(O_x(\exp(-cL_r^2\log L_r)/L_h)\) by the seeded bound there and the unconditioned flag tail. Combining with (3), the ordinary fine-hit mass usable anywhere in the \(r\)-interval is bounded by
\[
       \ll_x\frac r{L_h}\big(L_r^2/\log L_r+\log(2L_h)\big).
\]
The lower right mass in (1) and bounded overlap of the one-window-per-cell cover now prove (2), also using the trivial geometric count. Independently, the generalized seeded bound of e87727ca avoids the \(L_h\)-dependent logarithm at the price of replacing that numerator by \(O(L_r^3/\log L_r)\); the smaller of the two numerators is valid. In particular at \(h\asymp E(r)\) the lower occupancy absorbs the extra logarithm, giving \(L_h\ll_x L_r^2/\log L_r\). These local results permit a finite positive first derivative with an ordinary \(o(r)\) remainder.
