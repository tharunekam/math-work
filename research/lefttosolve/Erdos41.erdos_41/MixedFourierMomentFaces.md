# Sharp mixed Fourier moments for a cubic candidate

Use positive harmonic coefficients on \(M<i\le N\),
\[
 L=\sum_{M<i\le N}1/i,\qquad
 F(t)=\sum_{M<i\le N}e(a_i t)/\sqrt{iL},\qquad L\longrightarrow\infty.
\]
The positive integers \(a_i\) belong to an ordinary \(B_h\) row with fixed \(h\ge2\). Fix nonzero integer vectors \(v_j\in\mathbb Z^d\), indexed by a finite set \(E\), and positive real exponents \(p_j\). For \(J\subset E\) write \(r(J)\) for the rational rank of its vectors and \(p(J)=\sum_{j\in J}p_j\). Define
\[
 \Delta=\max_{J\subset E}\{p(J)-2h r(J)\}.
\]
There is a unique smallest maximizer \(J_0\) under inclusion. Indeed, rank is submodular, so the maximizing subsets are closed under both union and intersection. The empty set is a candidate and \(\Delta\ge0\).

For \(\Delta>0\) on any row with a uniform cap \(a_i\le D i^h\), the full angular moment is
\[
 \int_{\mathbb T^d}\prod_{j\in E}|F(v_j\cdot\theta)|^{p_j}\,d\theta
 \asymp_{D,h,v,p}
 \frac{N^{\Delta/2}}{L^{p(J_0)/2}}.                                      \tag{1}
\]
The same expression is a uniform upper bound on *every* increasing \(B_h\) input even without a height cap. When \(\Delta=0\) the moments are uniformly bounded on every input. Under the cap they are bounded away from zero. Whenever the directions obey the [independent Brownian direction condition](SharpFourierDirections.md), the moments in this entire closed region converge to
\(\prod_j\Gamma(1+p_j/2)\), including its boundary. On arbitrary thin-octave inputs this convergence holds without any cap. The estimates include nonintegral exponents. Outside the bounded region the estimates for positive coefficients describe an escaping angular contribution; weak convergence can still be Gaussian.

For example, take \(h=3\) and the directions \(\theta_1,\theta_2,\theta_1+\theta_2\). At powers \((4,4,4)\) the moment converges to eight. At \((5,5,5)\) all individual moments stay bounded but the product grows as \(N^{3/2}/L^{15/2}\). At \((8,2,4)\) the singleton containing the first direction and the full triple both maximize the excess, and the growth rate is \(N/L^4\). Using the full triple in place of the smallest maximizer would give an incorrect logarithmic power.

### Independent directions and one supercritical lane

If a collection of vectors is rationally independent, the corresponding circle angles are exactly independent Haar variables. The convex hull of the indicators of independent collections consists of the real vectors \(x\ge0\) with \(x(S)\le r(S)\) for all \(S\). To see this, maximize a linear functional, discard nonpositive weights and sort the remaining weights in decreasing order. Summation by parts bounds the maximum by the sum of successive weight differences times ranks of the corresponding initial segments. The greedy independent subset attains each one of those ranks, hence attains that upper bound. Separation of finite-dimensional compact convex sets proves the description. At total mass \(r(E)\) only bases occur in a convex decomposition.

If \(p(S)\le2h r(S)\) for every subset, express \(p/(2h)\) as a convex combination of independent-set indicators. Hölder and exact independence on each such set bound the mixed moment by the corresponding products of ordinary \(2h\)-moment norms. The pairing property bounds \(\mathbb E|F|^{2h}\le h!\). When the octave masses vanish, the marginal \(2h\)-powers are uniformly integrable by the full-circle path CLT. Products over an independent subset are uniformly integrable by exact independence and separate truncation. The convex weighted product is pointwise at most the corresponding convex combination of these independent-subset products. Thus the original full mixed moment is uniformly integrable even on the boundary. Joint weak Gaussian convergence now gives the stated Gaussian value for admissible directions.

For any fixed \(s>2h\), on an arbitrary \(B_h\) row,
\[
 \|F\|_s\le C_{h,s}N^{1/2-h/s}/\sqrt L.                                 \tag{2}
\]
Split the ranks into ordinary dyadic blocks of size comparable to \(b\). Each block polynomial has \(2h\)-norm \(O_h(1/\sqrt L)\) by pairing and supremum \(O(\sqrt{b/L})\) by absolute summation. Interpolate the two bounds and sum the resulting positive geometric powers of \(b\) by Minkowski. This step supplies the logarithmic factor missed by just interpolating the *full* harmonic polynomial between its bounded \(2h\)-norm and its supremum.

### The logarithmic exponent on a critical face

Condition on all angles in \(J_0\). Outside directions project to the rational quotient by their span. For any \(S\subset E\setminus J_0\),
\[
 p(S)\le 2h\big(r(S\cup J_0)-r(J_0)\big)
\]
by maximality. The conditional law is Haar measure on a coset of the kernel of the \(J_0\) direction map. A quotient-independent set of directions maps the identity component of this kernel onto its full torus, since the induced real linear map has full rank. Its angles are therefore conditionally independent Haar for every coset. The preceding Hölder bound on the quotient bounds the conditional moment of all the outside factors uniformly.

On \(J_0\), strict minimality gives
\[
 p(J_0\setminus S)>2h\big(r(J_0)-r(S)\big)\qquad (S\subsetneq J_0).
\]
There are positive numbers \(\alpha_i<p_i\) for which \(\alpha/(2h)\) is in the convex hull of bases of \(J_0\). For details, choose \(\epsilon>0\) small enough that all the strict inequalities persist after replacing every \(p_i\) by \(p_i-\epsilon>0\). Maximize \(x(J_0)\) under the independent-set rank constraints and \(0\le x_i\le(p_i-\epsilon)/(2h)\). The union \(T\) of all tight rank constraints is tight, by submodularity. Every coordinate outside \(T\) is at its upper cap since otherwise it can be increased. If \(T\ne J_0\), the strict inequality for \(T\) gives \(x(J_0)>r(J_0)\), impossible. Consequently the optimum is in the base polytope. Mix it by a sufficiently small amount with an average of bases covering all coordinates (all vectors are nonzero). The resulting positive allocation times \(2h\) has the claimed properties.

Set \(s_i=2h p_i/\alpha_i>2h\). Hölder over the independent-base decomposition and independence of the angles on each basis give
\[
 \mathbb E\prod_{i\in J_0}|F_i|^{p_i}
 \le\prod_{i\in J_0}(\mathbb E|F_i|^{s_i})^{p_i/s_i}.
\]
Using (2), the power of \(N\) is \(p(J_0)/2-\sum_i\alpha_i/2=\Delta/2\), and the power of \(L\) is exactly \(-p(J_0)/2\). This proves the claimed uniform upper estimate.

### The matching physical contribution

For the lower bound it suffices that \(a_N\le DN^h\) and the marginal harmonic polynomials converge weakly to a standard proper Gaussian (the full rank cap ensures this by the thin-octave theorem). In the image torus of the \(J_0\) direction map, take a neighborhood of zero of angular radius \(c_D/N^h\). Its Haar measure is bounded below by a fixed multiple of \(N^{-h r(J_0)}\): a fixed rational basis of its tangent space provides a local chart with constant volume factor. The absolute value in every \(J_0\) lane exceeds a fixed multiple of \(\sqrt{N/L}\) there, since all its terms have real part at least half their absolute value. No direction outside \(J_0\) lies in its rational span; such a positive-exponent direction could be added to increase the excess. Conditioned on the image point, *each* remaining single angle is still Haar. By scalar weak convergence, its modulus exceeds a sufficiently small fixed constant with probability arbitrarily close to one. A finite union bound gives all these lower bounds together with conditional probability at least one half. Multiplication yields (1). For \(\Delta=0\) the same marginal small-ball bound alone suffices for the positive lower estimate.

There is also a concentration statement for the diverging moments. If \(\Delta>0\), reduce any \(p_i\) with \(i\in J_0\) by a sufficiently small fixed \(\gamma>0\). Every old maximizer contains \(J_0\), and there are only finitely many nonmaximizers, so the new excess is \(\Delta-\gamma\) with the same smallest maximizer. On the event \(|F_i|\le\eta\sqrt{N/L}\), factor off \(|F_i|^\gamma\) and apply the upper estimate for the decreased exponent. The contribution is at most \(C\eta^\gamma N^{\Delta/2} L^{-p(J_0)/2}\). Summing over \(i\in J_0\), asymptotically all of the normalized moment, up to a quantity tending to zero with \(\eta\), requires simultaneous macroscopic amplitudes in every core direction. No corresponding condition on the remaining lanes is required.

The cap hypothesis remains conditional in the infinite cubic problem. These estimates give necessary growth rates for every fixed angular test of this form, together with general upper bounds; they do not preclude all \(D\).

[The exact native checker](verify_mixed_fourier_faces.py) verifies 800 rational matroid instances (695 positive-excess cases), the strict allocation and contraction constraints, and three angular moments by two independent integer expansions. See the [finite receipt](receipts/mixed-fourier-faces.json). These computations concern the finite identities. The moment asymptotics are proved above on paper.
