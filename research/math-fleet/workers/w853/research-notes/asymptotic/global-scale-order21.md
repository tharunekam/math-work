# A scale floor of five eighths in every remaining dimension

For every distance-label permutation and every \(n\ge21\), its positive symmetric scales satisfy \(n\min u_i>5/8\). In conjunction with natural-newton-bound.md this proves
\[
 \log(\operatorname{per}A/\operatorname{per}D)\ge L/(256n^2)
\]
whenever \(L/n^2\ge .55\); for \(n\ge1000\) the same holds from .495. These are unrestricted statements in the indicated displacement range.

Write \(T=\sum_i u_i,\ v_i=u_i/T,\ C=n\max v_i,\ t=1/T^2\), so \(v_i(Av)_i=t\). As in global-minimum-scale.md, \(1\le C\le4\): the row sums of \(A\) are at least \(\lfloor n^2/4\rfloor\), and \(\min u_i\ge1/[(n-1)T]\).

For a probability distribution on a row with individual column masses at most \(H\), at most one zero and at most two copies of any positive integer occur. Consequently
\[
 \mathbb E A\ge \sum_{k\ge0}(1-(2k+1)H)_+\ge (1/H-H)/4.
\]
Indeed the sum of the first \(r\) affine terms is \(r-Hr^2\); take an integer nearest \(1/(2H)\). In particular, applying this at the site with largest \(v_i=C/n\) gives \(t\ge (1-C^2/n^2)/4\). The positive complementary values \(n-A\) each occur at most twice. For such values one has \(\mathbb E(n-A)\ge1/(4H)\), by integrating the quantile bound \(s/(2H)\) from 0 to 1.

Fix one interval \(c\le C\le C_+\). Given a lower bound \(\theta\le n\min v_i\), split \(v\) into a uniform component of mass \(\theta\) and a residual of mass \(W=1-\theta\) with pointwise cap \(K/n=(C_+-\theta)/n\). Write \(\xi=1-1/n^2\). The uniform row mean of \(A/n\) is at least \(\xi/4\), using the row sums, and the uniform row mean of \((n-A)/n\) is also at least \(\xi/4\), by counting the positive values of the complement. The two preceding counting bounds applied to the normalized residual show that
\[
 t\ \ge\ c\left(\theta\xi/4+W^2/(4K)-K/(4n^2)\right),\qquad
 \max_i(Av)_i/n\ \le\ U:=1-\theta\xi/4-W^2/(4K).
\]
Use the row with largest \(v_i\) for the first inequality. The normalization identities now improve the floor to \(\theta_{\rm new}=t_{\rm lower}/U\) and give \(n\min u_i\ge \sqrt{t_{\rm lower}}/U\).

Independently the bilinear rearrangement used in global-minimum-scale.md gives \(t=v^\mathsf TAv/n\ge(v^*)^\mathsf TDv^*/n\). The same uniform and residual split applies to the rearranged vector \(v^*\). Two uniform sites have mean normalized distance \(\xi/3\). A uniform site and any fixed site have mean normalized distance at least \(\xi/4\). Two residual sites, after normalization to probability, have mean distance at least \((1/H-H)/3\) for \(H=K/(nW)\), by smearing each site over one unit interval as in global-minimum-scale.md. Weighting the three cases gives
\[
 t\ge \theta^2\xi/3+\theta W\xi/2+ W^3/(3K)-KW/(3n^2).
\]
All estimates are valid for each chosen lower bound \(\theta\). If it reaches one, the vector is uniform or the hypothesized interval is empty. In the uniform case \(n\min u_i=T\ge1\) because \(t=v^\mathsf TAv/n<1\).

The integer verifier partitions \([1,4]\) into 600 closed intervals and uses \(n=21\) in every adverse finite-size correction. It iterates the two row bounds and the pair bound 14 times, rounding lower bounds down and upper bounds up to multiples of \(10^{-6}\). Its weakest certified square is \(264123000000/673842332641>(5/8)^2\). Finally the established capacity displacement estimate, van der Waerden's inequality and the natural Newton bounds reduce the two displayed displacement claims to \(1.236<\exp(.55((5/8)^2-1/256))\) and \(1.210013<\exp(.495((5/8)^2-1/256))\). Both comparisons are checked by lower Taylor sums. Replay with Node on global-scale-order21.js.
