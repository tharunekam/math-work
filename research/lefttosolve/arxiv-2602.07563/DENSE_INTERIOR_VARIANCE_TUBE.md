# A variance bound and a mesoscopic interior tube on the actual 2k by 2k board

There are absolute constants ε,c,C>0 such that, for every k and m=n=2k, the literal matching transform is nonzero on
\[
 |\Re u-1/2|\le\epsilon,\qquad |\Im u|\le c /\sqrt{k}.
\]
Moreover its cumulant generating function satisfies \((\log F)''(u)\le Ck\) on the stated real interval, with derivatives in normalized u. This tube is centered away from the first pole. Its width tends to zero.

## A real convex integral with an imaginary linear mark

Set v=2u. In the reverse-count formula let U_i,V_i be integration variables in the positive orthant. Put
\[
 M_j=\min(U_j,V_j),\quad
 R=\tfrac12\sum_j M_j+\tfrac1{2k}\sum_{ij}\min(U_i,M_j),\quad
 Y=\sum_i(V_i-U_i).
\]
The integral
\[
 I(v)=\int \exp[-k\max U_i-\sum_i U_i-vY+R],dU,dV
\]
is proportional to \(F(v/2)/v^k\), with proportionality independent of v. Indeed labelled U density is \(\prod_{s=1}^k[k+s(1-v)]/k!\) times its exponential factor, and V supplies \(v^k\). The no-death product multiplies the U normalizer by the reciprocals of \(1- sv/(k+s)\), with remaining factors independent of v. Real v in a neighborhood of 1 gives a convergent integral. Dominated integration extends it to small complex changes in v. Its real tilted law has \(\partial_v^2\log I=\operatorname{Var}(Y)\). The physical second derivative in u is \(4[\operatorname{Var}(Y)-k/v^2]\).

Introduce \(T\) by \(e^{-k\max U}=\int_{\max U}^\infty k e^{-kT}dT\). Given T, the integral lives on \([0,T]^k\times[0,\infty)^k\), with density proportional to \(\exp[(v-1)\sum U-v\sum V+R]\). Write \(J_v(U)\) for the result of integrating V, and \(Z(T)=\int_{[0,T]^k}J_v\). The joint potential before integrating V is concave in its exponent, since all minima in R are concave. Prékopa's theorem gives log-concavity of \(J_v\). Changing a single \(U_i\) by \(d\) changes the log of the integrand by at most \((|v-1|+3/2)|d|\): the b term, the i-th row and the i-th column each cost at most \(|d|/2\). The same bound passes to \(\log J_v\) by pointwise comparison.

## A quantitative cube form of Prékopa's argument

If a positive log-concave \(J\) has \(L\)-Lipschitz log in each coordinate, then on any fixed compact interval \(a\le T\le A\) of positive radii, \(\log\int_{[0,T]^k}J\) is strongly concave with parameter \(c(a,A,L) k\). The constant is independent of dimension. To see this, put the normalized cube measures at \(T_1,T_2\) into triangular increasing conditional-quantile correspondence \(x\mapsto Q(x)\). For fixed earlier coordinates, each next conditional density on \([0,T_i]\) lies between \(e^{-LA}/A\) and \(e^{LA}/a\). Integrating all later coordinates preserves the fixed-coordinate log ratio. Thus all diagonal derivatives \(d_j=\partial_{x_j}Q_j\), ratios of conditional densities, lie between two fixed positive constants. For each fixed earlier history, \(\int_0^{T_1}(d_j-1)dx_j=T_2-T_1\). The density lower bound and Cauchy–Schwarz give
\[
 \mathbb E_1 (d_j-1)^2\ge c(T_2-T_1)^2 .
\]
Apply the midpoint map \((x+Q(x))/2\), which takes values in the midpoint cube. Its triangular Jacobian is \(\prod (1+d_j)/2\). By concavity of \(\log J\), the density change of variables for Q, and Jensen on its positive Jacobian surplus, the midpoint log partition exceeds the average of the endpoint log partitions by at least
\[
 \sum_j \mathbb E_1\log[(1+d_j)/(2\sqrt{d_j})]\ge c k(T_2-T_1)^2.
\]
Triangular changes of variables here also follow by iterated one-dimensional substitutions, so mixed differentiability of Q is unnecessary. Continuity gives the asserted strong concavity. The factor \(e^{-kT}\) leaves it intact.

Use \(a=1/5,A=16/5\). Under the marginal of T, the contribution of the complement, even weighted by \((1+T)^p\) for any fixed p, is \(O_p(e^{-c k})\), uniformly for real \(|v-1|\le\epsilon_0\) with a sufficiently small absolute \(\epsilon_0>0\). Indeed \(0\le R\le\sum_i M_i\). Thus
\[
 e^{-\epsilon_0 kT}(T/v)^k\le Z(T)
 \le e^{2\epsilon_0 kT}(T/v+T^2/2)^k.
\]
For the upper bound integrate each V, using \(\int_0^U e^{-(v-1)t}dt+ e^{-(v-1)U}/v\le e^{\epsilon_0 U}(U+1/v)\). At v=1 the lower exponent at T=1 is −1. The upper exponents at a and A are respectively \(\log(0.22)-0.2<-1.7\) and \(\log(8.32)-3.2<-1.08\); the upper exponent increases up to a and decreases beyond A with strictly negative derivative bounded away from zero. These strict margins persist for small \(\epsilon_0\). A fixed small neighborhood of T=1 lower bounds the normalizing integral with a strict margin. On the restricted interval the one-dimensional strongly log-concave law of T consequently has variance at most \(C/k\) by the ordinary one-dimensional Brascamp–Lieb inequality, applied with convex interval support (or by smoothing the endpoints).

## Conditional label contraction

For fixed \(a\le T\le A\), site i consists of \((U_i,V_i)\). Its pair interaction with site j in the exponent is
\[
 (2k)^{-1}[\min(U_i,M_j)+\min(M_i,U_j)] .
\]
Changing site i changes this interaction by a function of site j of oscillation at most \(2T/(2k)\). Indeed the change of one min of a fixed argument and a variable has oscillation no greater than the absolute change of the fixed argument. Multiplying a probability density by an exponential whose log has oscillation \(\Delta\) changes total variation by at most \(\tanh(\Delta/4)\); this follows by extremizing the normalized likelihood ratio at its two endpoints. Hence the one-site conditional influence matrix has entries at most \(T/(4k)\) off its diagonal. Both row and column sums are at most \(A/4=4/5\). The same statement holds after clipping each \(V_i\) at T, because the only dependence on an excess \(V_i-T\) is its own exponential factor.

A bounded observable with each site oscillation at most B then has conditional variance at most \(C k B^2\). For completeness, condition on the first r sites and change only the last fixed one. The unfixed sites admit a coupled single-site heat-bath comparison with discrepancy vector bounded by \(\sum_{l\ge0}C_0^l c\), where \(C_0\) is the influence matrix restricted to the unfixed sites and c is its influence column from the changed boundary. This follows by maximal coupling one update at a time; random-scan iteration contracts the expected Hamming distance and its stationary marginals are the two specified Gibbs distributions. The sum of discrepancies is at most \((4/5)/(1-4/5)\) by the column bound. The resulting Doob martingale difference has range at most \(5 B\). Summing its squared increments proves the estimate.

Write \(W_i=\min(V_i,T)\). Given \((U,W)\), the V excesses on \(W_i=T\) are independent exponentials of rate v. Thus \(Y\) has conditional variance at most \(k/v^2\) and conditional mean
\[
 Y'=\sum_i [W_i-U_i+\mathbf1_{W_i=T}/v].
\]
The per-site oscillation of this mean is bounded by \(2A+1/v\). Hence \(\operatorname{Var}(Y\mid T)\le Ck\).

It remains important to control the *change* of this conditional mean with T. Keep V on its original half-line and substitute \(U_i=T s_i\) with \(0\le s_i\le1\). When differentiating the conditional normalized mean the constant Jacobian score \(k/T\) cancels. Its other score is
\[
 B_T=(v-1)\sum s_i+\partial_T R(Ts,V).
\]
Its one-site oscillations are bounded by an absolute constant: each summand from the b term is bounded by 1/2, and changing one site affects at most 2k terms from the pair sum, each of derivative magnitude at most \(1/(2k)\). This score is a function of the clipped variables, up to irrelevant null sets. Differentiation under the integral is justified by bounded piecewise-linear scores. Therefore
\[
 |\partial_T\mathbb E[Y\mid T]|
 \le k+|\operatorname{Cov}(Y',B_T\mid T)|\le Ck
\]
almost everywhere, and the conditional mean is Lipschitz with that bound. Together with the restricted T variance and two independent copies to estimate the variance of a Lipschitz function, this bounds the variance of Y under the restricted mixture by \(Ck\). For T outside the interval, its conditional second moment is at most \(C k^2(1+T)^2\) from the same excess decomposition. Exponential cutoff tails therefore permit removing the restriction. This proves \(\operatorname{Var}_v Y\le Ck\).

Finally \(I(v+i h)/I(v)=\mathbb E_v e^{-ihY}\). After centering Y, the real part is at least \(1-h^2\operatorname{Var}_v(Y)/2\). Taking \(|h|\le c/\sqrt k\) proves the claimed nonvanishing, since \((v+ih)^k\ne0\). The full disk at comparable dimensions is open.
