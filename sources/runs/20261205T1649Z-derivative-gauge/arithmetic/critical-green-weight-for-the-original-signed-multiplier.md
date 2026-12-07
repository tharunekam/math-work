# Critical Green weight for the original signed multiplier

Keep the W28 original arithmetic notation, \(0<x<1\) with finite positive derivative \(d\), \(a=7/10,\rho=21/10\), \(h=\log n/\log T_n\), \(V_0=T_n/(n\log^2T_n)\). The arithmetic comparison used here is in “Bounded-error full raw signed comparison”. In particular keep the original, fully clipped real short rows with *parent* horizon \(X\); write \(B_f(X)\) for the real long spill whose parent time is at most \(X\) and whose terminal time exceeds \(X\). In the definition of \(B_f\) one may equivalently use the ideal long kernel with the same parent and terminal times, by the bounded-error estimate below. It is nonnegative.

**The critical test.** On \(h\ge1\) put
\[
 Kf(h)=\int_{1/(1+h)}^1[1+(\rho-1){\bf1}_{u<a}]f(u(1+h))\,du,\qquad
 f=\sum_{j\ge0}K^j1.
\]
The series is finite and \(f-Kf=1\). Precisely,
\[
 f(h)\asymp(1+h)^\alpha,\quad |f'(h)|\ll(1+h)^{\alpha-1},\qquad
 \alpha=(\rho-1)a^{1+\alpha}=0.617735179928\ldots . \tag{1}
\]
There is no nonnegative \(o(h^\alpha)\) test with a uniform unit drift. The Green test is unique among solutions of unit drift of \(O(1+h)\) growth.

Write \(b=1+h,\ e=\rho-1,\ U=h+1/4\). Direct integration gives
\[
 KU=(1+e a^2)b/2+(1+e a)/4-3\rho/(4b).
\]
Thus \((199/200)U-KU=(.2255)b-1.18875+1.575/b\) (use \(U=b-3/4\)). This is positive for \(b>0\) since \(1.18875^2<4(.2255)(1.575)\). Positivity yields geometric convergence in the weighted supremum norm dominated by \(U\), uniqueness in that space, and continuity of \(f\). Iterating a nonnegative unit-drift supersolution gives its pointwise domination of \(f\).

The homogeneous coefficient on \(g(h)=h^\alpha\) is \((1+e a^{1+\alpha})/(1+\alpha)\). It equals 1 at a unique \(\alpha\) in \((0,1)\) since the left side of \(\alpha=e a^{1+\alpha}\) increases and the right side decreases. Direct calculation yields \(g-Kg=h^\alpha-b^\alpha+\rho/[(1+\alpha)b]\), which tends to zero and is bounded. Iterating and using \(K^ng\to0\) gives \(g\ll f\). For the converse choose a constant \(D\) with \(e aD>1\) and set \(v=\max(1,g-D)\). The alteration from \(g-D\) has bounded compact height support, so its image under \(K\) is \(O(1/b)\) for large \(b\). Since \(K1=1+ea-\rho/b\), \(v-Kv\to eaD>1\). Choose \(H\) after which this drift is at least 1. On \(h>H\) let \(T\phi=K({\bf1}_{>H}\phi)\); then \(v-Tv\ge1+K{\bf1}_{\le H}\). Consequently the sum of all iterates \(T^j(1+K{\bf1}_{\le H})\) is at most \(v\). The compact part of \(f\) is bounded, while \(T^n f\le K^nf\to0\), and the stopped equation \(f=1+K({\bf1}_{\le H}f)+Tf\) proves \(f\ll v\). Finally
\[
 Kf=b^{-1}\left(\int_1^b f(y)\,dy+e\int_1^{ab} f(y)\,dy\right).
\]
Differentiation and (1)'s growth bound give the derivative estimate. More generally the homogeneous coefficient is strictly decreasing in every nonnegative power exponent, proving uniqueness of the critical power for this cancellation.

**Arithmetic transfer with a bounded error.** With the same true and original real rows at horizon as above,
\[
 D_f(X)-\rho J_f(X)-B_f(X)=S_0(X)+O_x(1). \tag{2}
\]
Here \(S_0\) is the entire eligible raw terminal mass. Extend the test to \(h<1\) by freezing it at 1. The estimates below also apply to any fixed test with \(|F(h)|\ll(1+h)^\theta,\ |F'(h)|\ll(1+h)^{\theta-1}\) a.e., \(0\le\theta<1\); its right side is \(\sum V_0(n)(F-KF)(h_n)\), allowing the small-height boundary error detailed below.

Here are the uniformity points in the transfer. Write \(z=\log s,\ s=T_n\). Finite differentiation gives total eligible raw mass \(O_x(1/z)\) per ordinary dyad in \(s\); enlarging \(P^+(n)\le s\) to the fixed multiple needed for true long/short parent deletion adds \(O_x(1/z^2)\) on each such dyad, or the corresponding summable bound after shifting to a bounded number of neighboring dyads. For the exact cutoff comparison these are the calibrated pool and the fixed-multiple stopping estimate in “Bounded-error full raw signed comparison”. With \(h\le Kz/\log(2+z)\), all errors \(O((1+h)^\theta\log(2+z)/z)\) per unit parent mass are summable, as are the additional parent weights \(O((1+z)^\theta/z^2)\). Replacing the exact geometric lower endpoint by \(1/(1+h)\) has length \(O_x(\log(2+z)/z)\); the matched endpoint when \(h<1\) is treated by the same error since \(h\ge1-O_x(\log(2+z)/z)\) by the individual finite-density bound. Likewise in the test one replaces the exact child height \(u(h+\log p/z)\) by \(u(h+1)\). For \(p\asymp_x s\), \(\log p/z=1+O_x(1/z)\); the subunit endpoint in the *real* row is handled by monotone substitution, not a prime count. The full long interval can be compared with the exact real row on the Guth–Maynard shrinking mesh of the bounded-error note. The weight change across one bin is \(O((1+h)^\theta/z^2)\) from the first derivative estimate. Partial bins at the sharp time, rank cutoff, and the near-proportional endpoints are absorbed by the long error bound there. Fixed rank-order and initial exceptions are finite in this summation.

The exceptional pool \(h>Kz/\log(2+z)\) is absolutely summable even against \(V_0 e^{A h}\) for every fixed \(A\), by the ordinary reciprocal Euler bound in “Large terminal heights and sharply aligned successor primes”. The exact real row has bounded total \(V_0\)-ratio and child height \(O(h+1)\), so oversized real parents contribute absolutely. True **long** children have terminal log-time between \(z-O_x(1)\) and \(3z\), and height at least \(h/3\) for all large parents. Summing their weights at the actual children, each of which has a unique ordered predecessor, therefore also gives an absolutely finite exceptional measure on increasing the constant \(K\). True short rows are retained exactly on the left of (2) and require no estimated prime counts. The finite-density individual lower bound on \(h\) changes \(F-KF\) at most by the already summable geometric error at 1. The terminal decomposition is the total minus true long, whereas the original \(J\) has full real short rows up to the parent horizon; the matching long integral is the full real long *minus* its positive spill. This proves (2), including its sign.

**The multiplier 1 and logarithmic height.** For \(K_1\), the Green potential \(f_1\) obeys
\[
 \log h+2\le f_1(h)\le\log h+1+2\log2 .
\]
Indeed \(K_1 1=1-1/b\), \(K_1\log h=\log b-1+1/b\). The drift of \(\log h+c\) equals \(1+\log(1-1/b)+(c-1)/b\); the quantity \(-b\log(1-1/b)\) decreases from \(2\log2\) to 1 on \(b\ge2\). Iteration, using \(K_1^n U\le K^nU\to0\), sandwiches its Green function. Testing this drift directly, with \(\ell=\log^+ h\) and the bounded raw comparison \(E_0=D_0-J_0=\sum V_0/b+O_x(1)\), yields
\[
 S_0-(1+2\log2)E_0-O_x(1)\le
 D_\ell-J_\ell-B_\ell\le S_0-2E_0+O_x(1).
\]
The test \(\ell\) is covered by any exponent \(0<\theta<1\). Thus \(E_0=o(S_0)\) forces the signed logarithmic-height discrepancy, after subtraction of its nonnegative long spill, to equal \(S_0+o(S_0)\).

A separate upper on a bounded truncation is available under that same cumulative escape alternative. For fixed \(M\), \(f_M=\min(f,M)\) is eventually constant and has the preceding estimates. Then \(f_M-Kf_M\to-(\rho-1)aM\) as \(h\to\infty\) by dominated convergence in \(u\). Raw mass at bounded heights is \(o(S_0)\). The bounded-test long spill is \(O_M(1)\) by the raw bounded-error note. Hence \((D_{f_M}-\rho J_{f_M})/S_0\to-(\rho-1)aM\), while the complementary signed height tail has lower bound \([1+(\rho-1)aM-o(1)]S_0\) by (2). All the results here concern the signed comparison necessary at a finite positive derivative; ruling out the compensating arithmetic tail is separate.
