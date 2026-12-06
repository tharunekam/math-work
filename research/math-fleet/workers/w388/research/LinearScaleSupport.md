# Dense prime bands in every linear-length cover

Fix \(0<\kappa<1/2\), \(d>1/(1-\kappa)\) and \(c_0>0\). Put
\[
 L=\log x,\qquad w=\exp\{L/(\log L)^d\}.
\]
For all sufficiently large \(x\), suppose a collection \(S\) of primes up to \(x\), with one chosen residue per prime, covers an interval of length at least \(c_0x\). Among the geometric bands of ratio two above \(w\), at least
\[
 \gg_{\kappa,d,c_0}\frac{\log x}{(\log\log x)^d}
\]
have more than a \(\kappa\) fraction of their available prime harmonic mass in \(S\). Only the two end bands can be truncated, and they may be dropped by adjusting the count by two. The same conclusion holds with a strict threshold \(\kappa\) for the *proportion by number of primes*, using an appropriate fixed ratio \(1+\tau>1\) in place of two.

This conclusion is unconditional at lengths for which actual covers exist. For every fixed \(c_0\), the Ford–Green–Konyagin–Maynard–Tao lower bound gives such covers for all sufficiently large \(x\). The assertion applies equally to each inclusion-minimal subcover. The analytic derivation below uses the classical lower semilinear sieve and upper sieve. These analytic estimates have not been kernelized in this study. [Ford et al.](https://arxiv.org/abs/1412.5029) · [Friedlander–Iwaniec, Appendix B](https://doi.org/10.1007/s11511-009-0033-z) · [Erdős's earlier general one-sided bound](https://www.renyi.hu/~p_erdos/1962-12.pdf).

## Proof

Shorten the interval to \(y=\lfloor c_0x\rfloor\), so that \(\log y\sim L\). For each band above \(w\), keep active primes up to a total reciprocal mass of \(\kappa T_I\), where \(T_I\) is the full prime harmonic mass in the band. Keep all active primes below \(w\). The selected outer carrier satisfies the uniform local product bound of dimension \(\kappa\). Complete bands cost at most \(\kappa\) times the ordinary prime harmonic mass and the two endpoint bands add \(O(1/\log u)\) on \([u,v]\). Ordinary Mertens and the \(O(1/u)\) prime-square error give the desired product bound. If a band's active mass is at most the allowed budget, keep *all* its active primes. A final greedily rejected prime when the budget is exceeded costs at most the reciprocal of the band's lower endpoint. All rounding errors summed across bands are \(O(1/w)\).

Let \(V\) be the product of \((1-1/p)\) at the retained primes at most \(y\). The arbitrary dense prefix and the outer product condition give, uniformly,
\[
 V\gg\frac1{(\log(2w))^{1-\kappa}(\log y)^\kappa}
 \gg \frac{(\log L)^{d(1-\kappa)}}{L}.
\]
By [the dense-prefix interval bound](SuperpowerSupport.md), at least \(c yV\) sites survive all these retained rows of modulus at most \(y\). The fixed \(d>1/(1-\kappa)\) ensures that the short-progression loss in that theorem is \(o(yV)\), so \(c>0\) is fixed independently of \(x\).

Now choose a second fixed \(\epsilon>0\), sufficiently small in terms of this \(c\). Consider *all* unretained rows with \(y^{1-\epsilon}<q\leq y\). Sieve each of their progressions by the selected preliminary rows up to the fourth root of the progression length. In dyadic groups with \(H\leq y/q<2H\), \(w^4\leq H\leq y^\epsilon\), summing the upper sieve bound costs
\[
 O\!\left(yV L^{\kappa-1}\sum_{j\leq\epsilon L/\log 2}(1+j)^{-\kappa}\right)
 =O(\epsilon^{1-\kappa}yV)+o(yV).
\]
For \(H<w^4\) the whole cost over all primes is
\[
 O\!\left(yV(\log(2w)/L)^{1-\kappa}(1+\log\log(3w))\right)=o(yV).
\]
These bounds already hold if every prime in the specified range has a row. They use just the selected preliminary sieve to majorize each progression's surviving sites. If \(x>y\), every prime between \(y\) and \(x\) covers at most one position; even all of them cost at most \(\pi(x)=o(yV)\) by the displayed lower bound on \(V\). Any retained prime exceeding \(y\) is counted in this last estimate as well.

After choosing \(\epsilon\) small and then \(x\) large, \(c yV/2\) sites must therefore be hit by unretained primes \(w<q\leq y^{1-\epsilon}\). Each such progression has length at least \(y^\epsilon\). Sieve to its fourth root (or to \(y\), if smaller), with level the square of that cutoff. The local product ratio is \(O_{\kappa,\epsilon}(1)\), since the cutoff exceeds \(w\) and its logarithm is a fixed positive multiple of \(L\). The total hits of a single \(q\) are thus at most \(C_{\kappa,\epsilon}(y/q)V\), including CRT rounding. It follows that
\[
 \sum_{\substack{q\ {\rm active,\ unretained}\\w<q\leq y^{1-\epsilon}}}\frac1q
 \geq c'_{\kappa,d,c_0}>0.
\]
Every band containing an unretained active prime exceeded its budget. Each complete outer band has prime reciprocal mass \(O(1/\log w)\), so at least \(\gg\log w\) bands exceeded the budget. This proves the stated count.

For the counting-density version, choose \(\kappa'\) a little larger than \(\kappa\) so that \(d>1/(1-\kappa')\) still holds. Select a fixed \(1+\tau\) with \(\kappa'/(1+\tau)>\kappa\). On bands of this ratio, exceeding a \(\kappa'\) fraction of harmonic mass implies exceeding a \(\kappa\) fraction by prime count. The geometric rounding error is \(O_\tau(1/w)\) and the same estimates apply.

The separate, kernel-verified finite inequality [`WheelSupportMass.reciprocal_mass`](subcritical-native/SupportMass.lean) implements the final weighted cover count after clearing a common denominator. The theorem above strengthens the earlier logarithm-of-logarithm band count for known cover lengths. The unrestricted asymptotic order of \(Y(x)\) remains open.

