# A rank-independent complex neighborhood of the positive real radius

For every \(\epsilon>0\) there is \(r_\epsilon>0\) such that, for every matching rank \(k\) and every \(m,n\ge(1+\epsilon)k\), the physical transform of the minimum matching cost \(C\) satisfies
\[
 \mathbb E e^{(mn/k)uC}\ne0
 \qquad (|u|<1,\quad\Re u\ge0,\quad|\Im u|\le r_\epsilon).
\]
The width is uniform over both shapes and rank. Its value is existential. The argument below first works about any fixed positive real interior mark and any two strictly nonsaturated finite aspect ratios. It uses concavity of the physical energy in the quantile function, including variation of the cutoff. The terminal cap and the large-dimension theorem then handle the ends of the parameter range.

## Physical quantile action and its optimizer

Write \(h=k/(n-k),\ \tau=k/m,\ \lambda=\tau h,\ v=(1+h)u\). At first fix \(h>0,\ 0<\tau<1,\ 0<v<1+h\), all real. Use the [exact rectangular integral](DENSE_NEARBY_RECTANGLES_PHYSICAL_LEFT.md) and the uniform real tail estimates in [the variance proof](UNIFORMLY_NONSATURATED_REAL_DIAMETER_TUBE.md). At fixed cutoff \(T>0\) and probability \(\mu\) on \([0,T]\), the log integrand per label, before the Lebesgue entropy, is \(-T+G_v(\mu)\), where
\[
 G_v(\mu)=(v-h)\int y\,d\mu(y)+\int\log\left\{\int_0^\infty
   e^{-vb+\tau\min(y,b)+\lambda\int\min(s,y,b)\,d\mu(s)}\,db\right\}d\mu(y).
\]
Taking \(\mu\) equal to the empirical distribution is an exact formula for the finite labeled integral, including each interaction of a site with itself. Write \(H(\mu)=-\int f\log f\) with respect to Lebesgue measure, and give singular measures entropy \(-\infty\). The real variational problem maximizes \(-T+G_v(\mu)+H(\mu)\). It attains a maximum with \(T\) bounded above and bounded away from zero. On a compact cutoff interval this follows from continuity of \(G_v\), upper semicontinuity of entropy after rescaling to \([0,1]\), and weak compactness. At extreme cutoffs the same single-label bound as in the variance proof gives the upper bound
\[
 \log[T(1+(\tau+\lambda)T)]-\gamma T-\log v,\qquad
 \gamma=1-\max(0,v-h,\tau+\lambda-h)>0 .
\]
Here \(H(\mu)\le\log T\) and the complementary estimate applies to every empirical tail, hence to every probability by weak continuity. The upper bound tends to \(-\infty\) at either end, while a uniform distribution at \(T=1\) has finite objective.

At fixed \(T\) every maximizer has a strictly positive Lipschitz density bounded above and below. Indeed the first variation of \(G_v\) is integration against a bounded Lipschitz function \(b_\mu\). Differentiate its displayed formula: the exterior variation is linear, variation of the outer measure tests the logarithm of a strictly positive integral with bounded spatial log slopes, and variation of the inner measure averages a bounded Lipschitz minimum under the one-site laws. If \(\nu\) has density proportional to \(e^{b_\mu}\), concavity of entropy shows that the one-sided objective increment per unit mass along \((1-t)\mu+t\nu\) is at least \(D(\mu\|\nu)\) in the limit \(t\downarrow0\). Thus a maximizer equals \(\nu\). In particular there are no gaps at either endpoint at a maximizer.

Its increasing quantile \(q\) satisfies \(q(0)=0,\ q(1)=T,\ q'>0\), with bounded positive Lipschitz derivative. The quantile objective is
\[
 {\cal P}(q)=\int_0^1\log q'(t)\,dt-q(1)+{\cal G}_v(q),\qquad
 {\cal G}_v(q)=(v-h)\int_0^1q(r)\,dr+\int_0^1\log K_r(q)\,dr ,
\]
where \(K_r(q)\) is the integral over \(b\) above with \(y=q(r),\ s=q(t)\) and \(dt\) in the inner average. The function \({\cal G}_v\) is concave along affine interpolations of real increasing quantiles. In fact each minimum of the affine evaluation coordinates and the integration variable \(b\) is jointly concave. Prékopa applied in \(b\ge0\) gives concavity of \(\log K_r\), and integration in \(r\) preserves it. The entropy term is strictly concave in \(q'\) and \(q(0)\) is fixed. Any two maximizers are regular by the preceding argument, and their convex interpolation is an admissible increasing quantile with its linearly interpolated endpoint cutoff. They must coincide. This proves unique maximization over all cutoffs and measures without imposing smoothness on the competing measures.

## Analytic continuation of the stationary quantile

For increasing real \(q\) split the \(b\) integral at \(b=q(r)\) and put \(b=q(t)\) below it. Set \(X(t)=\tau+\lambda(1-t)\) and \(\Phi(t)=(X(t)-v)q(t)+\lambda\int_0^t q\). Then
\[
 K_r(q)=\int_0^r q'(t)e^{\Phi(t)}dt+e^{\Phi(r)}/v .
\]
This gives an analytic energy on a complex \(C^0\) neighborhood of the real quantile, with \(q(0)=0\). To remove the apparent derivative let \(W(t)=\exp(\lambda\int_0^t q)\) and \(P(t,s)=\int_0^s e^{(X(t)-v)y}dy\), entire in \(s\) even if \(X(t)=v\). The integral on the right equals
\[
 W(r)P(r,q(r))-\int_0^r W(t)
       [\partial_tP(t,q(t))+\lambda q(t)P(t,q(t))]dt .
\]
The positive \(K_r\) at the real saddle have a uniform lower bound. Products, analytic pointwise operations and spatial integrations consequently give the local holomorphic logarithm. The derivative of \({\cal G}_v\) in \(q\) integrates its input against a continuous density \(g_v(q)(r)\), holomorphic with values in \(C[0,1]\). In the last formulas evaluation at the outer endpoint \(r\) is integrated in \(dr\) in the energy; all earlier-variable evaluations are inside ordinary Volterra integrals. Swapping the order of these bounded continuous kernels gives precisely this density, with no endpoint evaluation at a fixed positive time.

Put \(p=q'\), \(q(r)=\int_0^r p\). At a regular real maximizer, perturbing \(p\) by any continuous real function preserves positivity for sufficiently small perturbations. The stationary equation is the identity in \(C[0,1]\)
\[
  1/p(s)-1+\int_s^1 g_v(q)(r)\,dr=0 .
\]
Its derivative in \(p\) is invertible. It is the sum of multiplication by \(-p^{-2}\) and a compact operator since integration from \(p\) to \(q\) is compact \(C^0\to C^0\). The real quadratic form of this derivative is at most \(-\int(\dot p/p)^2\), by concavity of \({\cal G}_v\). Its real kernel is trivial, and its complexification has trivial kernel by splitting real and imaginary parts. The compact Fredholm alternative gives bijectivity. The holomorphic implicit function theorem produces a local analytic \(q_v\) depending also on the shape parameters; the stationary equation gives \(q_v\) holomorphic in \(C^2\) by differentiating in \(s\). For real nearby parameters the branch still has positive slope and real cutoff. The concavity just proved makes it the maximizer, since every global maximizer is regular and the interpolation between the two regular quantiles is admissible. Write \(q_*=q_v,\ T_*=q_v(1)\) on this branch.

## Exact deformed integral

Use real uniform labels \(r_i\in[0,1]\) with empirical law \(\nu\), and a real scalar \(z>0\). On the deformed contour use \(T=zT_*,\ U_i=zq_*(r_i)\). For an arbitrary label probability \(\nu\), put
\[
  M_\nu(t)=\int q_*(\min(s,t))\,d\nu(s)
          =\int_0^t q_*'(s)\nu([s,1])\,ds,\qquad
  L_\nu(t)=z[(\tau-v)q_*(t)+\lambda M_\nu(t)] .
\]
The exact one-site factor obtained by splitting the half-line \(V\) above and below its label is
\[
 K_{\nu,z}(r)=\int_0^r zq_*'(t)e^{L_\nu(t)}dt+e^{L_\nu(r)}/v .
\]
The scalar integrand, apart from external factors \(kT_*\), \(v^k\) and a nonzero normalization independent of the mark, is the uniform-label expectation of
\[
 e^{-kzT_*}\prod_{i=1}^k
   [zq_*'(r_i)e^{(v-h)zq_*(r_i)}K_{\nu,z}(r_i)] .
\]
It holds first at real nearby parameters by an ordinary increasing change of variables. It then holds for complex nearby marks by holomorphic continuation for each \(k\). In detail, on every compact \(z\)-interval all expressions are uniformly holomorphic and bounded. Relative to the real reference quantile and real mark, a perturbation of size \(\delta\) changes the real part of every site exponent by at most \(C\delta z\), uniformly in \(\nu,r\); the derivative, cutoff and \(1/v\) factors change by multiplicative bounds \(e^{C\delta}\). Since all terms of the preceding one-site integral at the reference are positive, the absolute deformed scalar integrand is bounded by the reference real integrand times \(e^{C\delta k(1+z)}\). For a pointwise bound in uniform labels the reference quantile Jacobian adds at most the fixed per-site constant \(\log(\sup q_*'/T_*)\) to the real variational endpoint bound; alternatively one can integrate the positive real reference directly before applying the tail bound. The real extreme-tail estimate above absorbs this change after shrinking the neighborhood and gives integrable tails uniformly separated from the saddle. The same comparison includes small changes of the real shape and is uniform under compact subrestriction. This argument avoids any assumption of a physical saddle inferred from a formal pressure continuation.

## Strict quadratic descent and the empirical limit

Let \(B_v(z,\nu)\) be the per-label log modulus of the preceding integrand before the uniform-label expectation, and \(e(t)=\nu([t,1])-(1-t)\) modulo endpoint values. At the real reference all site factors on a compact scalar range have a common positive lower bound, uniform in the label probability. Their complex perturbations stay away from zero by the explicit formula there. Weak convergence of label measures gives \(L^1\) convergence of tails, uniform convergence of \(M_\nu,K_{\nu,z}\) and continuity of \(B_v\). Near \(z=1,e=0\), let \({\cal A}_v(z,e)\) denote the complex log action. It is analytic with a uniform cubic Taylor remainder in \(|z-1|+\|e\|_\infty\). Indeed \(M_\nu\) is a bounded linear integral of \(e\). For the remaining integral of the log site factor against \(\nu\), use \(\int f\,d(\nu-dr)=\int e f'\). The displayed Volterra formulas, the \(C^2\) regularity of \(q_*\), and the positive lower bound on \(K\) give bounded derivatives of all orders locally. The first variations in \(z,e\) vanish: for real parameters the uniform law and unit scalar maximize \(B-D(\nu\|dr)\) and entropy has zero linear variation there. Smooth bridge directions test the full spatial derivative, which acts by bounded integral kernels, and continuation in \(v\) gives the cancellations for complex nearby marks. Its half Hessian \(Q_v(w,H)\) is a bounded quadratic functional of the real scalar and evaluations of the bridge against finite measures, by the same differentiation of ordinary integrals.

At the real reference the pair \((z,\nu)=(1,dr)\) uniquely maximizes \(B_v-D(\nu\|dr)\). Indeed the physical measure is the pushforward under \(zq_*\); the log Jacobian in \(B_v\) gives exactly its Lebesgue entropy in this combination. This identifies the maximization with that already proved, including the cutoff \(zT_*\). On any compact scalar range, upper semicontinuity and unique maximization give a strict uniform gap outside every fixed neighborhood of this pair.

For smooth real label-survival perturbation \(\theta H\) with \(H(0)=H(1)=0\) and scalar \(z=1+\theta w\), the physical quantile variation is
\[
                         g=wq_*+q_*'H .
\]
This follows by differentiating the inverse of the label CDF \(r-\theta H(r)\). Since the physical quantile is stationary, the second variation of the objective has no contribution from the acceleration of the quantile. Equivalently this follows by Taylor expansion in its first derivative using stationarity and an \(o(\theta)\) remainder in the first derivative. The label entropy contributes \(-\int |H'|^2\) to the Hessian. Thus
\[
  2\Re Q_v(w,H)-\int |H'|^2
      \le -\int (g'/q_*')^2 \le -c\bigl(w^2+\|H'\|_2^2\bigr)
\]
at the real reference. For the second inequality recover \(w=g(1)/T_*\) and \(H=(g-wq_*)/q_*'\). The slope is bounded away from zero, \(q_*''\) is bounded, and \(g(0)=0\). These estimates control \(|w|+\|H'\|_2\) by \(C\|g'\|_2\). Density extends the estimate to absolutely continuous real bridges with square-integrable derivative. It persists with strict uniform slack for complex nearby parameters since the quadratic form varies continuously in the weaker uniform norm and \(\|H\|_\infty\le\|H'\|_2\).

For completeness the variational gap persists even for nearby measures with nonsmooth densities. If it failed for arbitrarily small parameter changes, compactness away from \((1,dr)\) would first force \(a_n=|z_n-1|+\|e_n\|_\infty\to0\); weak convergence to the continuous uniform law implies uniform convergence of CDFs. Ignore the saddle itself. Failure of a strict gap and the stationary Taylor expansion give \(D_n=D(\nu_n\|dr)=O(a_n^2)\). For densities \(f_n\) use \(\int(\sqrt{f_n}-1)^2\le D_n\). Their normalized signed masses of intervals \(I\) are bounded by \(C\sqrt{|I|}+Ca_n\), by expanding \(f_n-1=2(\sqrt{f_n}-1)+(\sqrt{f_n}-1)^2\). Thus \(e_n/a_n\) has a subsequence converging uniformly to a continuous bridge \(H\); also \((z_n-1)/a_n\to w\) with \(|w|+\|H\|_\infty=1\). The entropy variational inequality tested with \(a_n\varphi\) for smooth mean-zero \(\varphi\) gives
\[
 \liminf D_n/a_n^2 \ \ge\
 \sup_\varphi\left(\int H\varphi'-\tfrac12\int\varphi^2\right)
      =\tfrac12\|H'\|_2^2 .
\]
Here finiteness implies by \(L^2\) duality the existence of that weak derivative, with the endpoints already zero. The sign of its pairing is immaterial to the supremum. The strict Hessian bound now contradicts failure of the gap. This shows, on a sufficiently small closed parameter neighborhood, the two strict descent hypotheses of the [joint empirical saddle lemma](dense-right/dense_right_entropy_lift.md).

Apply that lemma to the displayed exact integrand: the fixed-scale entropy estimate, the moderate-deviation dyadic annulus estimate for uniform empirical bridges, and the finite-variation scalar/bridge Gaussian determinant proof depend only on the action, its uniform cubic remainder and the two strict descent inequalities. They are unchanged by the rectangular coefficients. They give a physical saddle asymptotic with nonzero Gaussian prefactor uniformly bounded away from zero in this neighborhood, so \(F_k(u)\ne0\) there for all sufficiently large \(k\). This uses the finite physical integral itself at the final step.

## Uniformity and endpoints

Given \(\epsilon>0\), use the [full disk at large long-side aspect](UNIFORM_NONSATURATED_LINEAR_DISK.md) to restrict the remaining shapes to a compact subset of \((1,\infty)^2\). The [finite origin disk](FINITE_HORIZON_INVERSE_LOG_DISK.md) and the [uniform first-pole cap](UNIFORM_NONSATURATED_FIRST_POLE_CAP.md) give fixed radii about both endpoints within \(|u|<1\). A finite cover of the remaining compact positive real interval and the compact shape set by the neighborhoods just proved has a uniform positive width and a common large-rank threshold. For the finitely many smaller integer ranks and compact shapes there are only finitely many boards; their transforms are positive along compact real intervals away from the pole, hence each has an open zero-free neighborhood there. A final shrink of the common width handles these boards and the two overlaps with the endpoint disks. At rank one \(F_1(u)=(1-u)^{-1}\). This proves the stated rank-independent positive strip.
