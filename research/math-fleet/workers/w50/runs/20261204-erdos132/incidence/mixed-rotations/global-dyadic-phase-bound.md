# Deciding bounded marked charts modulo a fixed dyadic direction

Put \(h=(1+\sqrt{-15})/4\), and \(H=\mu_\infty\langle h\rangle\). If \(u\ne0\) is an integral sum of at most \(L\) signed roots of unity and \(u/\bar u=\xi h^k\) with \(\xi\) torsion, then
\[
                     2^{|k|}\le L^2 .
\]
This is independent of the orders of the individual summands, even allowing unbounded ambient conductor. Indeed \(h\) has primitive minimal polynomial \(2X^2-X+2\), both roots on the unit circle and absolute logarithmic height \(\log(2)/2\). In a cyclotomic field containing all the data, \(u/\bar u\) has absolute value one at every infinite place. At every finite place its negative valuation is at most the valuation of the integral \(\bar u\). Therefore
\[
 |k|h_{\mathrm{Weil}}(h)=h_{\mathrm{Weil}}(u/\bar u)
 \le \frac{\log|N(\bar u)|}{[K:\mathbb Q]}\le\log L .
\]
The last inequality uses the triangle inequality at every embedding. For two words \(a,b\) compare \(u=a\bar b\); its length bound is \(L_aL_b\). Two three-step differences admit only \(|k|\le6\), and an individual three-step difference admits only \(|k|\le3\). This factor-of-two improvement over the elementary quotient height bound uses integrality at all finite places.

If \(u/\bar u\) belongs to a cyclotomic field \(F\) and \(k\ne0\), then \(F\) contains \(\mathbb Q(\sqrt{-15})\). Otherwise, in a common abelian cyclotomic overfield choose an automorphism fixing \(F\) and reversing the quadratic square root. Then \(h\mapsto h^{-1}\) and \(h^{2k}\) is a quotient of two roots of unity, impossible. In particular the conductor of \(F\) includes both 3 and 5: if either is absent, the compositum with the third and fifth roots admits a Galois action flipping exactly the corresponding quadratic character and fixing \(F\).

## An arbitrary-conductor lookup for each fixed local graph

Under a unique-rare assumption choose a shortest inverse norm among displacements with doubled direction outside \(H\), breaking ties by largest physical length. The old marked graph argument applies since \(H\) is a group containing all roots. In a normalized relative chart every nonzero difference \(w\) between sites is an integral sum of steps. An integral unit has torsion doubled direction and must have length at most one. If \(w\) is a nonunit the original displacement has strictly smaller inverse norm, so \(w/\bar w\) belongs to one common coset of \(H\) disjoint from \(H\). In particular \((w/\bar w)\in H\setminus\mu_\infty\) is forbidden. Any displacement with torsion doubled direction must be a unit; the relaxed test below requires its physical length at most one, without trying to decide integrality of its inverse in unbounded fields.

Consider a fixed finite graph with a specified rooted spanning tree. Assign a unit phase \(Z_i\in\mu_\infty\) to each oriented tree step, and write site differences as signed Laurent polynomials \(w\) in these phases. Extra required unit edges are imposed by giving them root phases and equating the appropriate displacement. Include distinctness and any physically required wedge conditions. Remaining feasibility under the following local tests is decidable with no bound on the orders of any phases:

* All differences classified as torsion must satisfy the length cap.
* All other differences must be outside \(H\) and in a single common doubled-direction coset modulo \(H\).

For one difference \(w\), membership of \(w/\bar w\) in \(H\) is the finite disjunction over the exponent interval above of \(\exists \xi\in\mu_\infty: w=\xi h^k\bar w\). The same test for a ratio of two differences uses \(w=a\bar b\). Torsion membership simply uses \(k=0\). For torsion inputs each such equality has a solution set which is a finite union of explicitly computable torsion translates of subtori. Expand the fixed coefficient \(h^k\) in the rational basis of \(\mathbb Q(\zeta_{30})\), then use the minimal-block enumeration and Smith normal form in ../../certificates/rotation-divisibility/uniform-conductor/rank-one-torsion-specialization.md. Auxiliary torsion variables are projected out by a monomial map. Images of torsion cosets are torsion cosets, and every torsion image point lifts to a torsion point (use diagonal reduction on the free parameters). On the torsion inputs, negated membership is therefore a finite Boolean combination of ordinary algebraic inequations. Intersect the remaining equality cosets and impose real polynomial strict inequalities. On each compact connected coset, a nonempty relatively open semialgebraic set contains a torsion tuple. Real closed field decision followed by exact torsion enumeration constructs one. Weak inequalities are split into an equality part and a strict part. For equalities on the unit torus the real and imaginary variables again give Laurent polynomials with rational cyclotomic coefficients.

This is a finite decision procedure for each fixed depth, graph and choice of local tests. It does not supply a uniform depth that excludes every one-rare graph, and a feasible relaxed chart does not by itself extend to an actual one-rare configuration.

## A local dyadic obstruction

Write \(U=1-q-b,\ V=1-q-c\) at a trivalent star as in the universal arm search. At a prime over two, simultaneous vanishing of \(U,V\) would make \(b,c\) congruent; the quotient \(b/c\) would have two-power order. Distinct marked rays forbid a prime-power chord. Hence these two integral words have disjoint dyadic prime support. If \(U,\bar V\) instead vanish at the same prime, reduction gives \(b=1+q,\ c^{-1}=1+q^{-1}\), so \(bc=q\) there. The prime-to-two part of \(bc/q\) is therefore trivial since reduction is injective on roots of unity of odd order. These are extra incidence tests for the possible \(h^k\)-rows, again independent of the ambient field.
