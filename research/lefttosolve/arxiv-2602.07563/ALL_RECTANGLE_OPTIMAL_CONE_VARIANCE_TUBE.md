# A physical negative-real variance tube for every rectangle and rank

Let \(C\) be the minimum size-\(k\) matching cost on an \(m\times n\) board of independent rate-one exponential entries, \(1\le k\le\min(m,n)\), and \(F(z)=\mathbb E e^{zC}\). For every real \(x<1\) let \(\operatorname{Var}_x\) denote variance under the tilted law with density \(e^{xC}/F(x)\). Then
\[
   (\log F)''(x)=\operatorname{Var}_x C\le \frac{k}{(1-x)^2},
   \qquad
   |\Im z|<\sqrt{\frac2k}\,(1-\Re z),\quad \Re z<1
       \ \Longrightarrow\ F(z)\ne0.                                      \tag{1}
\]
For a saturated \(k\times n\) board, \(u=z/n\). At \(\Re u=-A\le0\), the certified vertical half-width is \(\sqrt{2/k}\,(A+1/n)\). In particular, it is of order \(k^{-1/2}\) at every fixed \(A>0\), including the negative end of the square radius. This is a physical all-label result. The width shrinks with rank and does not prove the full conjectured disk.

## The selected edge coordinates

Fix one matching \(M\) of size \(k\) and denote its selected edge weights by \(X_1,\ldots,X_k\). Write \(Y\) for the edge coordinates outside \(M\). Distinct size-\(k\) matchings have distinct total costs almost surely, because at least one independent continuous coefficient enters their difference nontrivially. The row and column permutation groups act transitively on the size-\(k\) matchings, preserving the board law and cost. Thus the law of \(C\), including under its scalar exponential tilt, agrees with its conditional law given that \(M\) is the minimizing matching. On this event \(C=\sum_{i=1}^k X_i\).

Define \(g(a)\) for every \(a\in\mathbb R^k\), even with negative coordinates, by integrating the density of the other exponential edges over all \(Y\ge0\) subject to
\[
       \sum_{i\in M\setminus M'} a_i
              \le \sum_{j\in M'\setminus M}Y_j
       \quad\text{for every size-}k\text{ matching }M' .
\]
In this expression \(a_i\) is the coordinate of the selected edge \(i\). The function is positive and at most 1: taking all other edge weights sufficiently large strictly satisfies each constraint from a distinct matching, and a board with no rival constraints has \(g=1\). Each constraint tightens when a selected coordinate increases, so \(g\) is nonincreasing in every coordinate. Its defining density in \((a,Y)\), the exponential of a linear function times the indicator of a convex polyhedron, is log-concave. Prékopa's marginal theorem gives log-concavity of \(g\). Its sections have finite integrals; equivalently restrict \(a\) first to successively larger boxes to apply the usual integrable form. Consequently \(V=-\log g\) is finite, convex, nonnegative, continuous, and coordinatewise nondecreasing on \(\mathbb R^k\).

At \(s=1-x>0\), the tilted selected weights therefore have density on the positive orthant proportional to
\[
                         \exp[-s\textstyle\sum_i a_i-V(a)].               \tag{2}
\]
All moments in question exist for \(x<1\), since before conditioning the minimum is bounded above by any one matching sum, which has the Gamma\((k,1)\) law.

## A variance inequality on the positive orthant

For any \(s>0\) and potential \(V\) as above, the measure (2) satisfies
\[
              \operatorname{Var}\!\left(\sum_i a_i\right)
                 \le \frac1s\mathbb E\sum_i a_i
                 \le \frac{k}{s^2}.                                      \tag{3}
\]
First take \(V\) smooth. In the coordinates \(y_i=\log a_i\), its potential, including the Jacobian, is
\[
   \Phi(y)=s\sum_i e^{y_i}-\sum_i y_i+V(e^{y_1},\ldots,e^{y_k}).
\]
The composition \(V(e^y)\) is convex because \(V\) is convex and nondecreasing in every coordinate. Thus \(\nabla^2\Phi\succeq\operatorname{diag}(s e^{y_i})\) pointwise. Apply the Brascamp–Lieb variance inequality for the log-concave density \(e^{-\Phi}\) to the observable \(H(y)=\sum_i e^{y_i}\):
\[
  \operatorname{Var}(H)
      \le\mathbb E[\nabla H^{\mathsf T}(\nabla^2\Phi)^{-1}\nabla H]
      \le\frac1s\mathbb E\sum_i e^{y_i}.
\]
If the uniformly convex version of this inequality is used, first add \(\epsilon\|y\|^2/2\) to \(\Phi\), use smooth truncations of \(H\) with derivative in \(H\) bounded by one, and then pass to \(H\) and \(\epsilon\downarrow0\) by dominated convergence. The required first and second moments are finite under the unregularized density.

For the last inequality in (3), conditional on all other coordinates, (2) is an exponential density of rate \(s\) reweighted by a nonincreasing function of \(a_i\). The covariance of \(a_i\) with that weight in the original exponential law is nonpositive. Therefore every conditional mean is at most \(1/s\). For a general nonsmooth \(V\), convolve it in its \(a\) coordinates with a smooth nonnegative compactly supported approximate identity. The convolutions retain convexity, nonnegativity and coordinatewise monotonicity, and converge pointwise to \(V\). Passing (3) to the limit in (2) uses the dominating product exponential density and its first two moments. This proves (3) for the actual matching cone.

Finally, differentiating the transform at real \(x<1\) gives the variance identity in (1). For \(z=x+ih\), multiplication of \(F(z)/F(x)\) by \(e^{-ih\mathbb E_x C}\) gives a centered characteristic function whose real part is at least \(1-h^2\operatorname{Var}_x(C)/2\). This proves (1).

## References

- A. Prékopa, “On logarithmic concave measures and functions,” *Acta Scientiarum Mathematicarum (Szeged)* **34** (1973), 335–343. [University of Szeged archive](https://acta.bibl.u-szeged.hu/14411/)
- H. J. Brascamp and E. H. Lieb, “On extensions of the Brunn–Minkowski and Prékopa–Leindler theorems, including inequalities for log concave functions, and with an application to the diffusion equation,” *Journal of Functional Analysis* **22** (1976), 366–389. [DOI](https://doi.org/10.1016/0022-1236%2876%2990004-5)
- S. G. Bobkov and M. Ledoux, “From Brunn–Minkowski to Brascamp–Lieb and to logarithmic Sobolev inequalities,” *Geometric and Functional Analysis* **10** (2000), 1028–1052. Equation (1.5) states the inverse-Hessian variance inequality used above. [Author's PDF](https://www.math.univ-toulouse.fr/~ledoux/BrunnMinkowski.pdf)
