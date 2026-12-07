# A relative variance tube up to the square first pole

Let \(F_k(ku)=\mathbb E e^{ku C_k}\) for the minimum perfect matching cost on the literal \(k\)-by-\(k\) independent unit-rate exponential board. Then for every \(k\ge1\) and \(0\le x<1\),
\[
 \operatorname{Var}_x(k C_k)\le\frac{380k}{(1-x)^2},\qquad
          |h|\le\frac{1-x}{14\sqrt{k}}
                \ \Longrightarrow\ F_k(k(x+ih))\ne0.                    \tag{1}
\]
Variance here uses the physical tilt \(e^{kx C_k}\). The width is proportional to the distance to the first physical pole, uniformly up to that pole. This proves a tube inside the conjectured disk and also applies to any indicated point outside the disk with real part below one. It does not prove the entire disk.

Use the exact age representation, gap-marginal convexity, and elementary positive-tilt moment bound of SQUARE_POSITIVE_MACROSCOPIC_VARIANCE_TUBE.md (Git blob bb3829b0d1d1d0f244f7d50f1530c159bfb72266). Its notation is summarized here. Set \(d_i=i/(k-i)\) for \(1\le i<k\) and \(d_0=0\). Take independent \(E_i\sim{\rm Exp}(i)\) and \(H_j\sim{\rm Exp}(1)\). For \(1\le r\le j<k\) write \(G_{rj}=\sum_{l=r}^jE_l\), and put \(G_{rj}=0\) if \(r>j\). Then
\[
 L_j=\sum_{r\le j}(d_r-d_{r-1})(G_{rj}-H_j)_+,\quad L=\sum_j L_j,
 \quad F_k(kx)=(1-x)^{-(2k-1)}\mathbb E e^{-\theta L},\quad
 \theta=x/(1-x).
\]
Throughout, a sum indexed by \(r\le j\) starts at 1. Write \(\mathbb E_\theta\) for normalized tilt by \(e^{-\theta L}\). We prove
\[
                     \operatorname{Var}_\theta(\theta L)\le68k
                      \qquad(\theta>0).                                  \tag{2}
\]
Let \(B=\sum_i iE_i+\sum_j H_j\). Both \(B\) and \(L\) are homogeneous of degree one in all \(2k-2\) nonnegative variables. Changing all variables by the factor \(1+s\) gives \(\mathbb E_\theta e^{-s(B+\theta L)}=(1+s)^{-(2k-2)}\) for \(s\ge0\). In particular its variance is \(2k-2\). It suffices to bound the variance of \(B\).

## Conditional age response

Fix the gaps and one \(j\), and denote its tilted age density on \(h\ge0\) by \(p(h)\). Let \(m=\mathbb E_p h\) and
\[
 s(h)=\theta\sum_{r\le j}(d_r-d_{r-1})\mathbf1_{\{h<G_{rj}\}}.
\]
This is nonnegative and decreasing in \(h\). The continuous piecewise smooth density satisfies \(p'(h)=(-1+s(h))p(h)\) almost everywhere, with a pure exponential tail. It is the unit exponential density reweighted by an increasing function of \(h\), hence \(m\ge1\). Integration first of \(p'\) and then of \(h p'\) gives
\[
             \mathbb E_p s=1-p(0),\quad \mathbb E_p[hs]=m-1,\quad
             -\operatorname{Cov}_p(h,s)=1-mp(0)\le\mathbb E_p s .
\]
For every \(c\ge0\) we also have
\[
     0\le-\operatorname{Cov}_p(h,\min(s,c))\le\mathbb E_p\min(s,c).       \tag{3}
\]
For the upper bound, relative to the probability weighted by \(s\), weighting further by \(\min(s,c)/s\) gives larger mean \(h\): that ratio on the support \(s>0\) is nondecreasing in \(h\). Therefore \(m-\mathbb E_p[h\min(s,c)]/\mathbb E_p[\min(s,c)]\) is bounded above by \(m-\mathbb E_p[hs]/\mathbb E_p[s]\le1\). If a denominator vanishes the corresponding assertion is immediate. The lower bound follows from opposite monotonicities.

For \(i\le j\), \(\theta\partial_i L_j=\min(s(h),\theta d_i)\) almost everywhere in \(h\); the active stages form an initial segment. Consequently the gap derivative of its conditional age mean satisfies
\[
 0\le \partial_i\mathbb E_\theta[H_j\mid E]
       =-\operatorname{Cov}_p(h,\theta\partial_i L_j)
       \le\mathbb E_p[\theta\partial_i L_j] .
\]
All these derivatives vanish when \(i>j\). Differentiation under the age integral is justified locally by bounded slopes and the exponential tail.

The gap marginal has density proportional to \(\exp[-\sum_i i E_i -V(E)]\) where \(e^{-V}=\mathbb E_H e^{-\theta L}\). As shown in the cited note \(V\) is convex and coordinatewise nondecreasing on the entire real gap space, and all increasing gap observables are dominated in expectation by the original independent gaps. Write \(V_i=\partial_i V=\sum_j\mathbb E_\theta[\theta\partial_i L_j\mid E]\); in particular \(0\le V_i\le\theta i\). For \(f=\mathbb E_\theta[B\mid E]\) we have just proved \(0\le\partial_i f\le i+V_i\).

The inverse-Hessian variance inequality in logarithmic gap coordinates gives the refined diagonal bound
\[
          \operatorname{Var}_\theta f
               \le\mathbb E_\theta \sum_i\frac{E_i}{i+V_i}|\partial_i f|^2
               \le\sum_i\mathbb E_\theta[E_i(i+V_i)]=k-1.               \tag{4}
\]
For the first inequality take \(y_i=\log E_i\). The Hessian of the potential in these coordinates dominates \(\operatorname{diag}(E_i(i+V_i))\): the remaining term is the positive semidefinite congruence of the gap-coordinate Hessian of \(V\). Apply Brascamp–Lieb as in the cited note. For a nonsmooth convex \(V\), convolution on the real gap space preserves convexity and monotonicity, and the gradients converge almost everywhere. The quotients in (4) are dominated by \(E_i/i\), so the same cutoff and dominated-convergence argument proves the refined inequality. The last equality in (4) is integration of the \(E_i\)-derivative of \(E_i\exp(-\sum_l lE_l-V)\); the zero and infinite boundary terms vanish. The derivatives of \(f\) are bounded by \(i(1+\theta)\) for each fixed \(\theta\).

## A uniform second moment for conditional fluctuations

Set \(a_*=\lfloor k/(2\theta+1)\rfloor\) and \(b_*=\lceil 2k/(\theta+2)\rceil\). For \(\theta>0\), \(0\le a_*\le k-1,\ 1\le b_*\le k,\ a_*+1\le b_*\). For age \(j\) put \(a=G_{b_*,j}\) and \(b=G_{a_*+1,j}\). If \(0<h<a\), the active slope is at least \(\theta d_{b_*}\ge2\), a condition used only when \(b_*\le j<k\); hence \((\log p)'\ge1\) there. If \(h>b\), the active slope is at most \(\theta d_{a_*}\le1/2\), hence \((\log p)'\le-1/2\) there. For \(v\ge0\) translation of the corresponding density integrals yields
\[
       \Pr_p(h<a-v)\le e^{-v},\qquad \Pr_p(h>b+v)\le e^{-v/2}.
\]
Thus \(\mathbb E_p[(a-h)_+^2+(h-b)_+^2]\le 2+8=10\). In particular
\(\operatorname{Var}_p h\le\mathbb E_p(h-a)^2\le2(b-a)^2+20\).

The interval length \(b-a\) is at most \(\sum_{a_*<r<b_*}E_r\). The sum of \(1/r\) over these indices is bounded by \(1+\log4\): every such \(r\) lies strictly between \(k/(2\theta+1)\) and \(2k/(\theta+2)\), numbers of ratio less than 4. For any nonempty such integer interval use \(1/r_{\min}+\log(r_{\max}/r_{\min})\). By gap domination and Minkowski's inequality the tilted second moment of \(b-a\) is at most \(2(1+\log4)^2\). It follows that \(\mathbb E_\theta[\operatorname{Var}_\theta(H_j\mid E)]<44\) for every \(j\). Together with conditional independence of the ages and (4) this gives \(\operatorname{Var}_\theta B\le45k\). The triangle inequality for centered \(L^2\) norms applied to \(\theta L=(B+\theta L)-B\) gives (2) since \((\sqrt2+\sqrt{45})^2<68\).

## Physical variance

Twice differentiating (2) of the cited age representation gives
\[
  (1-x)^2\operatorname{Var}_x(kC_k)
     \le 2k+\frac{\operatorname{Var}_\theta L}{(1-x)^2}.
\]
The discarded term is \(-2\mathbb E_\theta L/(1-x)\le0\). For \(3/7\le x<1\), (2) above bounds the right side by \((2+68/x^2)k<380k\). For \(0\le x\le3/7\), the prior bound \(\operatorname{Var}_\theta L\le (14+160\theta^2)k\) from the cited proof gives at most \((2+(14+160(3/4)^2)(7/4)^2)k<380k\). At zero use right derivatives; the physical transform is analytic near zero. Rank one also satisfies (1) immediately. The real part of the centered characteristic function is at least \(1-h^2\operatorname{Var}_x(kC_k)/2\), strictly positive for the stated width, proving (1).
