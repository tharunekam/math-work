# A macroscopic positive-radius variance tube for every finite square

Let \(C_k\) be the minimum perfect matching cost of a \(k\)-by-\(k\) board of independent rate-one exponential entries. Write \(F_k(ku)=\mathbb E e^{ku C_k}\). For every \(k\ge1\) and \(0\le x<1\) the variance under the \(e^{kx C_k}\)-tilted law satisfies
\[
           \operatorname{Var}_x(k C_k)\le\frac{202k}{(1-x)^6}.
\]
In particular the actual physical transform is nonzero at \(u=x+ih\) when
\[
        0\le x<1,\qquad |h|\le\frac{(1-x)^3}{11\sqrt{k}}.               \tag{1}
\]
Every compact part of the positive real radius has a vertical half-width of order \(k^{-1/2}\). The result does not cover the whole unit disk.

## A physical representation by truncated ages

Write \(d_0=0,\ d_i=i/(k-i)\) for \(1\le i<k\). Take independent gaps \(E_i\sim{\rm Exp}(i)\) and independent ages \(H_j\sim{\rm Exp}(1)\), independent of those gaps. For \(1\le j<k\) put
\[
 L_j(E,H_j)=\sum_{r=1}^j(d_r-d_{r-1})
              \left(\sum_{l=r}^jE_l-H_j\right)_+,\qquad L=\sum_{j=1}^{k-1}L_j.
\]
For real \(0\le x<1\), put \(\theta=x/(1-x)\). Then
\[
                  F_k(kx)=(1-x)^{-(2k-1)}\,\mathbb E e^{-\theta L}.       \tag{2}
\]

To derive (2), use the verified finite Poisson product of
SQUARE_FINITE_POISSON_TUBE.md (Git blob 8fc93a083c822fd2a908604c02876aa54cdedc4a).
Here \(t=k^2(1-x)\), \(\lambda=1/t\), the original gaps have law \({\rm Exp}(1)\), \(T_j\) are their partial sums, and \(s(v)=i\) on the \(i\)-th gap. The discount rate in the product has the exact split
\[
 c_s=\frac{ks}{k-s}(\lambda-1/k^2)-1/k,\qquad
 A(v)=\int_0^v k d_{s(w)}\,dw .
\]
For a fresh \(D_j\sim{\rm Exp}(1/k)\) the \(j\)-th factor equals
\[
 1+\frac1k\int_0^{T_j}e^{v/k}e^{-(\lambda-1/k^2)A(v)}dv
   =e^{T_j/k}\mathbb E_{D_j} e^{-(\lambda-1/k^2)A((T_j-D_j)_+)}.
\]
The atom at zero contributes exactly 1 on the right. Multiplying with independent \(D_j\), the weight \(\exp(\sum_jT_j/k)\) tilts the \(i\)-th original gap to \({\rm Exp}(i/k)\). Its total normalizing factor \(k^{k-1}/(k-1)!\) cancels the physical pole prefactor. Divide the new gaps and the \(D_j\) by \(k\) to obtain the stated \(E_i,H_j\). On the rescaled clock, \(A/k^2\) is the integrated stage slope \(d_i\). Integrating the slope increments \(d_r-d_{r-1}\) up to the clipped time \((\sum_{l\le j}E_l-H_j)_+\) gives exactly \(L_j\). Finally \(k^2(\lambda-1/k^2)=\theta\), proving (2).

## Conditional variance and the gap marginal

Set
\[
 A_j=\sum_{l\le j}d_lE_l,\quad a_j=\sum_{l\le j}\frac1{k-l},\quad
 \bar A_i=\frac1{k-i}\sum_{j=i}^{k-1}A_j,\quad
 \bar a_i=\frac1{k-i}\sum_{j=i}^{k-1}a_j .
\]
Write \(\mathbb E_\theta\) for expectation after tilting all gaps and ages by \(e^{-\theta L}\) and normalizing. For fixed gaps the tilted ages are independent. Since \(0\le L_j\le A_j\), the conditional variance of \(L\) is at most \(\sum_j A_j^2\).

The marginal gap law has density proportional to
\[
      \exp[-\sum_i i E_i-V(E)],\qquad
      e^{-V(E)}=\mathbb E_H e^{-\theta L(E,H)}.                          \tag{3}
\]
Every \(L_j\) is a nonnegative sum of positive parts of affine forms, hence jointly convex in gaps and ages and nondecreasing in every gap. Because \(\theta\ge0\), Prékopa's theorem applied to the integrand with the product exponential age density implies \(V\) convex, and monotonicity implies \(V\) nondecreasing in the gaps. In fact the same formula defines a finite nonnegative convex nondecreasing function on all real gap vectors. For every nonnegative coordinatewise nondecreasing observable of \(E\), its tilted expectation is at most its independent-gap expectation. This follows from the product-measure association inequality between an increasing observable and the decreasing multiplier \(e^{-V}\). Association follows by induction, using the covariance identity for two monotone functions of one random variable and the monotonicity of their conditional expectations.

For such a gap potential the Brascamp–Lieb variance inequality gives, for a locally Lipschitz observable \(f\) with the finite moments used here,
\[
        \operatorname{Var}_{\theta}(f(E))
             \le \mathbb E_\theta\sum_{i=1}^{k-1}\frac{E_i}{i}
                                          |\partial_i f(E)|^2 .          \tag{4}
\]
Indeed on setting \(y_i=\log E_i\) the logarithmic-coordinate potential is \(\sum_i i e^{y_i}-\sum_i y_i+V(e^y)\). Its Hessian in the smooth case dominates \(\operatorname{diag}(i e^{y_i})\) by convexity and coordinatewise monotonicity of \(V\). Apply the inverse-Hessian inequality to \(f(e^y)\). The nonsmooth case follows by smoothing \(V\) on its real gap coordinates with nonnegative compactly supported mollifiers, preserving \(V\ge0\), convexity and monotonicity. For compactly supported smooth observables one may first add \(\delta|y|^2\) and let \(\delta\downarrow0\). The inequality extends by approximation to locally Lipschitz observables of finite energy under the displayed diagonal bound. In the present application \(f\) and its gap derivatives have polynomial growth; a direct justification uses ordinary cutoffs and smooth approximations in the gap coordinates, including up to the zero faces where \(f\) has a locally Lipschitz extension. For bounded smooth gap observables with bounded gap derivatives, logarithmic-coordinate cutoffs can be applied by first truncating away from \(E_i=0\) with a logarithmically slow transition: the additional energy is \(O(1/|\log \eta|)\) for a cutoff from \(E_i=\eta^2\) to \(\eta\), using a derivative bounded by \(1/(|\log\eta| E_i)\) and bounded gap density there. At infinity the independent exponential tails dominate polynomial terms. These approximations and dominated convergence prove (4).

Use \(f(E)=\mathbb E_\theta[L\mid E]\), the sum of the separate conditional means. For \(i\le j\), \(\partial_i L_j\) takes values in \([0,d_i]\) away from a finite set of age thresholds, because only the summands with \(r\le i\) depend on that gap. For \(i>j\) it is zero. Differentiation of a conditional mean gives the conditional mean derivative of the observable minus \(\theta\) times its conditional covariance with the derivative:
\[
 \partial_i\mathbb E_\theta[L_j\mid E]
     =\mathbb E_\theta[\partial_i L_j\mid E]
          -\theta\operatorname{Cov}_\theta(L_j,\partial_i L_j\mid E).
\]
The age density is continuous away from its zero endpoint and has no mass on any threshold. Local domination follows from the range bounds, and the conditional normalizer is positive. Since \(0\le L_j\le A_j\), both terms in the covariance difference lie in \([0,A_jd_i]\). Thus
\[
           |\partial_i f|\le (k-i)d_i(1+\theta\bar A_i)
                             =i(1+\theta\bar A_i).                        \tag{5}
\]

## Summing the bounds

For the original independent-gap law, Minkowski's inequality gives \(\|A_j\|_p\le(p!)^{1/p}a_j\) and \(\|\bar A_i\|_p\le(p!)^{1/p}\bar a_i\) for the positive integers \(p\) used here. If \(n=k-j\) then \(a_j=\sum_{l=n}^{k-1}1/l\le 1+\log(k/n)\). Averaging to get \(\bar a_i\) adds at most 1 to \(1+\log(k/(k-i))\), since \(n^{-1}\sum_{m=1}^n\log(n/m)\le1\). Comparison to the integral over \(0<s<1\) therefore yields
\[
   \sum_j a_j^2\le k\int_0^1(1-\log s)^2ds=5k,\qquad
   \sum_i\bar a_i^2\le k\int_0^1(2-\log s)^2ds=10k .
\]
Conditional variance contributes at most \(2\sum_j a_j^2\le10k\) after averaging, by the domination following (3). For (4) and (5) the needed integrands \(iE_i(1+\theta \bar A_i)^2\) are also nonnegative and increasing. In the independent-gap law Hölder's inequality bounds their expectations by \(6^{1/3}(1+\theta6^{1/3}\bar a_i)^2\le4+16\theta^2\bar a_i^2\). Thus total variance satisfies
\[
             \operatorname{Var}_\theta L
                 \le 14k+160k\theta^2\le200k(1+\theta)^2 .              \tag{6}
\]
At real \(0\le x<1\), differentiate (2) twice. At zero right derivatives suffice by analyticity of the physical transform and the finite moments of \(L\). Since \(\theta'=1/(1-x)^2\) and \(\theta''=2/(1-x)^3>0\),
\[
 \operatorname{Var}_x(kC_k)
   =\frac{2k-1}{(1-x)^2}
       +(\theta')^2\operatorname{Var}_\theta L-\theta''\mathbb E_\theta L
   \le\frac{202k}{(1-x)^6}.
\]
For \(u=x+ih\), the real part of the centered tilted characteristic function is at least \(1-h^2\operatorname{Var}_x(kC_k)/2\), which is positive throughout (1). The original transform exists for \(\Re u<1\) by the real finite Poisson formula and domination. The empty lists at \(k=1\) give \(L=0,\ F_1(x)=(1-x)^{-1}\).

## References

A. Prékopa, “On logarithmic concave measures and functions,” Acta Sci. Math. (Szeged) 34 (1973), 335–343. H. J. Brascamp and E. H. Lieb, “On extensions of the Brunn–Minkowski and Prékopa–Leindler theorems, including inequalities for log concave functions, and with an application to the diffusion equation,” J. Funct. Anal. 22 (1976), 366–389.
