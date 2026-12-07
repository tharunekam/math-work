# Exact analytic profiles in the curved degree-budget regime

Let \(q=1/2\), \(b_0=125T/4\) and \(D_\lambda=\int(2/5+\lambda b_0^2-d(v))_+\). Assume fixed \(\lambda\in\mathbb R\), \(e\ge0\) with
\[
 t=\min\{1/25,\ e,\ (e-\lambda-3/5)/2\}\in(0,1/25),
 \qquad \lambda+3/5+t\ne0 .
\]
For sufficiently small positive \(T\), the sharp graphon half cost under \(D_\lambda\le e b_0^2\) is exactly the analytic value specified below. The sole extremal graphon is the balanced complete five-cycle on mass \(1-b\), a clique of mass \(b\), and a constant cross density \(p\). Every finite loopless weighted graph has strictly smaller cost at its measured \(T\). Even-order finite graphs obeying the budget can approach each extremal graphon in cut distance, cost and triangle mass. This strengthens the [second-order budget theorem](Mean-degree-deficit-second-order.md) on its two open curved regimes. The proof also gives sharp quantitative stability for the separate [unrestricted analytic extremum](Exact-small-triangle-sparse-profile.md).

## Solving the original measured constraints

Write \(a=1-b,\ p=2/5+kb,\ d_*=2/5+\lambda b_0^2\). The two model degrees are \(d_U=2a/5+bp\), \(d_B=ap+b\). Set \(T_m=B_T(b,p)\) and \(B_m=B_H(b,p)\) using the actual triangle and half functions (1) of the [unrestricted analytic profile](Exact-small-triangle-sparse-profile.md). For prescribed \(T\), first solve \(T_m=T\) for \(b=b(T,k)\). Then solve the appropriate scalar equation
\[
 \begin{array}{ll}
 C_B=b(d_*-d_B)-e b_0^2=0,& \lambda+3/5+t<0,\\
 C_A=d_*-a d_U-b d_B-e b_0^2=0,& \lambda+3/5+t>0 .
 \end{array}                                                       \tag{1}
\]
The resulting \(B_m\) is the claimed constrained optimum \({\cal F}_{\lambda,e}(T)\). Indeed set \(k_0=-3/5-t\). The marked degree is \(2/5-tb+O(b^2)\), so all marked vertices are deficient in the model. Whether the unmarked degree is strictly above or below its floor is determined by the nonzero sign of \(\lambda+3/5+t\) at order \(b^2\). Thus (1) computes the actual positive-part integral. After division by \(b_0^2\) the two equations have analytic extensions at zero, with leading values \(-3/5-k-e\) and \(\lambda-e-3/5-2k\), respectively. Each vanishes at \(k_0\) in its specified regime, and the derivatives in \(k\) are \(-1,-2\). The implicit function theorem supplies the required analytic \(k(T)=k_0+O(T)\). The minimizing marked occupancy is interior, tending to \(c=1/2+5t/2\).

For example at the original floor \(2/5\) and budget \(e=13/20\), the actual curve has
\[
 {\cal F}_{0,13/20}(T)=\tfrac1{50}+\tfrac{15}8T
    +\tfrac{366875}{8192}T^2+\tfrac{286015625}{65536}T^3
    -\tfrac{200742470703125}{50331648}T^4+O(T^5).
\]
The two-degree block solution obeys the prescribed budget at every \(T\) in its interval of definition. The [rational verifier](endpoint/verify_curved_analytic_profile.mjs) recovers both physical degrees, the prespecified triangle mass, the exact degree budget to the computed series order, the sharp quadratic coefficient and two further Taylor coefficients in examples on each branch.

## The multiplier and the physical defects

Fix the target measured triangle mass \(T\) and keep its floor \(d_*\) and budget \(e b_0^2\) fixed in what follows. Write \(C_m=C_B\) or \(C_A\) for its defining signed expression on the model family. At the solution of (1), let
\[
 \gamma=\frac{\partial_k B_m(T,k)}{\partial_k C_m(T,k)}
\]
where derivatives hold triangle mass fixed. With \(h=1/20-5t/4>0\), we have \(\gamma=h+O(T)\) on the marked-only branch and \(\gamma=h/2+O(T)\) on the both-deficient branch. In fact the leading half coefficient per \(b_0^2\) in the clique model at variable \(k\) is \(23/500-(5/8)(k+16/25)^2\), whose derivative at \(k_0\) is \(-h\). In particular the multiplier is positive. The normalized second derivative in \(k\) of \(B_m\) tends to \(-5/4\), whereas that of \(C_m\) is \(O(T)\); hence the model Lagrangian \(B_m-\gamma C_m\) is strictly concave in \(k\) on a fixed neighborhood of \(k_0\) for small \(T\), with curvature comparable to \(T^2\).

Let \(G_\gamma(s)\) be the local maximum of this Lagrangian at measured triangle mass \(s\) near \(T\), with floor, budget and \(\gamma\) fixed. At \(s=T\) this is \(B_m(T,k(T))\). For \(s=T+O(T^2)\) it is smooth with \(G'_\gamma(s)=15/8+O(T)\), by the strictly negative \(k\)-Hessian, stationarity, and (1). To check uniformity even on the marked-only branch, its floor displacement contributes \(b\lambda b_0(T)^2\) to the price, which is \(O(T^3)\) with \(s\)-derivative \(O(T^2)\). All remaining nonconstant terms of \(C_m\) are \(O(s^2)\) with derivative \(O(s)\). The both-deficient branch has only a constant offset from the fixed floor and budget. The zero-triangle linear term of \(B_m\) is always \((15/8)s\).

We need consider only original graphs with \(\beta\ge1/50+(15/8)T+b_0^2 H(\lambda,e)-O(T^3)\), where \(H\) is (1) of the [second-order theorem](Mean-degree-deficit-second-order.md). Otherwise the attained model itself gives the requested inequality. By the [curved stability result](Curved-mean-deficit-cut-stability.md) their measured \((b,p)\) automatically satisfies \(b=b_0+O(T^2)\) and \(k=k_0+O(T)\). Their physical fixed-\(x_m\) and corrected selectors can therefore be compared to this measured model by the same zero-marginal procedure as in the [exact unrestricted proof](Exact-small-triangle-sparse-profile.md). Three details of the price change matter here.

1. For the actual graph take \(C_{\rm phys}=b d_*-\int_B d(v)-e b_0^2\) on the marked-only branch, or \(C_{\rm phys}=d_*-\int d(v)-e b_0^2\) on the both-deficient branch. Each expression is at most \(D_\lambda-e b_0^2\le0\), regardless of which individual vertices in the actual graph are deficient. The lower constructions realize equality. Since the measured model has the same \(b,p\), one has \(C_{\rm phys}-C_m=2M_B\) on the first branch. On the second it equals \(-2(F-M)+2M_B+O(V^2)\). Here \(F,M\) are the unordered unmarked extra/missing masses, \(M_B\) the missing clique mass, and \(V\) the largest unmarked site-mass bias. The \(V^2\) error follows from the cancellation of the linear terms in the total five-cycle edge mass.
2. In the physical comparison for \(\beta-B_m-\sigma(T-T_m)-\gamma(C_{\rm phys}-C_m)\), take \(\sigma=15/8+O(T)\). The unmarked wedge loses at least \(3F/40+M/16-o(1)(F+M)\). The additional positive \(2\gamma F\) occurs only on the both-deficient branch, where \(2\gamma=h+O(T)<1/20+O(T)\). Hence the unmarked margin remains strict. The coefficient paying the missing clique is now \(x_m^2-\sigma a p^2+2\gamma\). Its limit is \(1/20+25t^2/4\) in the first case, and \(5t/4+25t^2/4\) in the second; both are strictly positive. This additional degree charge is needed because the unpriced clique margin can have the opposite sign here.
3. The limiting interior occupancy is now \(c=1/2+5t/2\) instead of \(3/5\). The entire physical improvement inequality holds with a strict marked-domain margin for \(c\in[1/2,3/5]\) by the [tilted five-variable certificate](Minimum-degree-second-order.md). Thus its actual centered variance can be paid with an additional positive multiple of the marked square error just as in (7)–(8) of the unrestricted proof. The exact vanishing of the clique/base marginal is unchanged, since \(x_m\) optimizes the selected mass on the measured model. The same eight-row inverse and independent pivot/marked perturbations bound \(V+J\) by the fixed-selector suboptimality and the edit masses, where \(J\) is the full cross cut discrepancy.

Accordingly (10) of the exact unrestricted proof holds for the new Lagrangian:
\[
 \beta-B_m-\sigma(T-T_m)-\gamma(C_{\rm phys}-C_m)
       \le -c_0(F+M+M_B+H_{\rm row}+S),
\]
where \(H_{\rm row}\) is the integrated centered marked-row square and \(S\) is the mean fixed-selector suboptimality. The new \(V^2\) error is absorbed by the same inverse bound, since \(V=O(b^2)\). Use the secant slope of \(G_\gamma\) between the observed \(T\) and measured \(T_m\) for \(\sigma\), taking the derivative at coincident arguments. The measured model lies in the strictly concave neighborhood, so that \(B_m-\gamma C_m\le G_\gamma(T_m)\). The displayed inequality and \(C_{\rm phys}\le0\) now give \(\beta\le G_\gamma(T)={\cal F}_{\lambda,e}(T)\). At equality every physical defect vanishes, \(C_{\rm phys}=0\), and strict model concavity forces the unique parameters from (1). As in the unrestricted proof, a finite loopless marked set has positive missing clique mass.

For finite lower approximation, slightly increase the cross density at fixed model triangle mass, decreasing the binding deficit since its fixed-\(T\) derivative in \(k\) is strictly negative. This creates a strict budget margin with arbitrarily small change in cost. Then take an even-order block-biregular approximation as fine as needed. This also controls the observed floor and budget, which vary continuously with \(T\). Graphon equality follows either directly or by the sampling stability argument of the unrestricted proof. For sampling a graphon with \(D_\lambda=e b_0^2\), small sampling overshoots do not obstruct the bound: use the same comparison with \(C_{\rm phys}\le o(1)\) and \(\gamma\) uniformly bounded, or budgets \(e+o(1)\) tending to \(e\) on this open parameter regime.

## Optimal cut-distance stability to the unrestricted analytic model

For arbitrary \(q\in I\) let \(\Delta={\cal F}_q(T)-\beta_q\) in the [unrestricted theorem](Exact-small-triangle-sparse-profile.md), with its mean one-third shortfall hypothesis. Whenever \(T\) is sufficiently small and \(\Delta=O(T^3)\),
\[
 d_\square(W,W_{q,T}^{\rm opt})\le C\bigl(\Delta+T\sqrt{\Delta}\bigr).
\]
The exact secant comparison gives both \(S+F+M+M_B+H_{\rm row}=O(\Delta)\) and \({\cal F}_q(T_m)-B_m=O(\Delta)\) for the measured \(b,p\). Its selector inverse and cross tests hence already put the original graph within \(O(\Delta)\) of the measured two-block model; all original degrees agree with its two-valued degree function in weighted \(L^1\) to the same order. Its triangle difference from \(T\) is \(O(\Delta)\). By the strictly negative curvature in normalized slope \(k\), the measured slope differs from the optimal slope at \(T_m\) by \(O(\sqrt{\Delta}/T)\). At fixed triangle mass \(\partial_k b=O(T^2)\) and \(\partial_k p=O(T)\), by differentiating (1) of the unrestricted theorem. The associated changes in block mass and in integrated cross density are consequently \(O(T\sqrt{\Delta})\). Finally varying the model triangle parameter from \(T_m\) to \(T\) changes cut distance by \(O(\Delta)\) by analyticity.

The exponent and factor \(T\) are sharp. At a fixed sufficiently small \(T\), perturb the stationary slope \(k\) by \(\epsilon\), solving for the block mass to retain that exact \(T\). The loss in half cost is \(\Theta(T^2\epsilon^2)\) by the same strict curvature. The measured normalized unordered edge count of this graphon is \(a^2/5+abp+b^2/2\). At fixed triangle mass its \(k\)-derivative is \(((4/5)/p_0-1)b^2+O(b^3)\), uniformly bounded away from zero in units of \(b^2\). Indeed \(\partial_k b=-2b^2/p_0+O(b^3)\), \(\partial_k p=b+O(b^2)\). The total edge counts therefore differ by \(\Theta(T^2|\epsilon|)=\Theta(T\sqrt{\Delta})\), a cut-observable lower bound under every relabeling. Taking \(\epsilon\to0\) inside the cubic neighborhood proves the asserted modulus.

[Exact rational series on both degree-budget branches and edge-count derivative](endpoint/verify_curved_analytic_profile.mjs) · [Replay](endpoint/curved-analytic-profile-replay.json).
