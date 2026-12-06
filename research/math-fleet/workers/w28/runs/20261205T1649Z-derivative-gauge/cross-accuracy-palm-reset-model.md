# The Euler cross-accuracy Palm identity and a scale-consistent point-cloud test

## An actual Euler identity

Let \(Y=\sum_p B_p w(p)\), with \(w(p)=\log(p/(p-1))\) and independent \(\Pr(B_p=1)=1/p\). Assume \(\Pr(|Y-y|\le u)=O_y(u)\). Fix \(30/43<\theta<1\), \(H=1/h\), \(Q=H^\theta\), a fixed bounded interval \(I\) of positive length and a nonzero smooth nonnegative \(\beta\) supported in \((1,c)\), \(1<c<\infty\). Write \(K(s)=\beta(1/s)/s\) for \(s>0\) and zero otherwise. Let \(\omega^{(-p)}\) be the entire configuration with its \(p\)-bit cleared. Uniformly over **all** configuration tests \(|A_H|\le1\),
\[
 {\log Q\over h}\,
 \mathbb E\!\left[{\boldsymbol1}_{Y\in y+hI}\sum_p\beta(p/Q)B_p A_H(\omega^{(-p)})\right]
 =
 |I|Q\,\mathbb E[A_H(\omega) K(Q(y-Y))]+o(1).                                      \tag{1}
\]
For a finite positive CDF derivative \(L\) at \(y\), both sides at \(A_H=1\) tend to \(L|I|\int\beta(v)\,dv/v>0\). After division, (1) gives total-variation convergence between the **entire residual configuration** after deleting the distinguished prime in the size-biased fine-window law and the configuration in the smooth coarse-window law. It allows tests varying with \(H\), including arbitrary lower-bit configurations.

Indeed, delete the selected \(p\) using its odds \(o_p=1/(p-1)\). On the resulting zero-bit event the test is precisely \(A_H(\omega)\), independent of which prime is subsequently reinserted. Dropping the resulting zero-bit restriction costs at most \((\max_{p\asymp Q}o_p)\sum_{p\asymp Q}o_p\Pr(Y+2w(p)\in y+hI)=O(h/(Q\log Q))\). For this bound and the main term use the inverse-prime kernel: conditional on \(s=Q(y-Y)\) in its fixed positive support, the allowed prime interval has length \(\asymp hQ^2\), exceeding \(Q^{17/30+\delta}\) for some \(\delta>0\). The uniform short-interval prime number theorem, \(d w(p)/dp=-1/[p(p-1)]\), and the smooth cutoff give
\[
 \sum_p\beta(p/Q)o_p{\boldsymbol1}_{w(p)-s/Q\in hI}
 ={hQ\over\log Q}\{|I|K(s)+o(1)\}
\]
uniformly, also at clipped support endpoints by smooth extension. For the doubled jump the same argument gives the asserted upper bound after integration. The support in \(s\) has \(O(1/Q)\) underlying probability. This establishes the uniform error in (1). See [the single-prime kernel](conditional-poisson-marks.md).

## A coupled point model for all coarse and fine scales

The following continuum family satisfies the rational denominator floor and the limiting insertion rule corresponding to (1). It has no escaped weighted mass at exponent zero. Work on one ordinary Poisson point process \(\Pi\) of intensity \(dv/v\) on \((0,\infty)\). Scales \(t,v\) here are in the physical log-prime coordinate. Normalized exponents at terminal scale \(t\) are \(v/t\). Define \(S(u-)=\sum_{z\in\Pi,z<u}z\), and for each \(t>0\) put
\[
 D_t=\max_{0<u\le t}(u-S(u-)),\qquad
 L_t=\min\{u\le t:u-S(u-)=D_t\}.
\]
Almost surely \(0<D_t\le L_t\le t\) for every \(t>0\). Indeed the function tends to zero at zero, is upper semicontinuous (downward jumps occur to the right of its left-limit values), and so attains its positive maximum. Positivity at arbitrarily small scales follows, for example, on \(u_j=2^{-j}\). The variables \(S(u_j-)/u_j\) form a stationary ergodic sequence, being the one-sided shift of the same summable functional of the iid rescaled dyadic Poisson cells. They have probability at least \(1/8\) of being at most \(1/2\): impose a void on \((u_j/4,u_j]\) and use Markov on the independent smaller sum of mean \(u_j/4\).

**Reset.** Given a finite set of distinct positive labelled positions \(V\), let \(v=\min V\le t\). If
\[
 s-\sum_{w\in V,\ w<s}w\le v\qquad(v\le s\le t),                       \tag{2}
\]
then
\[
 (D_t,L_t)(\Pi+V)=(D_v,L_v)(\Pi).
\]
Up to and including \(v\) the left-limit deficits are unchanged. At any \(s>v\) the new deficit is at most \(v-S(v-)\le D_v\). Choosing the earliest maximizer handles equality. Equation (2) holds for one \(v\ge t/2\). It also holds for a tuple in \([a,b]\) with \(b/a<1.1\) and at least \(\lceil2t/a\rceil\) marks: after the first mark a scale up to \(b\) is less than \(2v\), and above \(b\) the total inserted weight already exceeds \(t\). Additional higher marks preserve the inequality. The two-band detections with \(v>\alpha w,\ w>\alpha t,\ \alpha=30/43\), also satisfy it.

Fix \(0<\eta<\alpha^2/4\). For each \(t\) modify \(\Pi\) only far below \(L=L_t\), using \(D=D_t\) and data below \(L/2\). Choose the first sufficiently large \(j\) for which \(\epsilon=L2^{-j}<\min(D/100,\eta L/4,L/100)\), \(S(\epsilon)<L/100\), \(\Pi([\epsilon,4\epsilon])=0\), and every interval \([a,b]\) of ratio below 1.1 meeting \((0,\epsilon]\) has fewer than \(L/a\) original points. These tests can equivalently be enforced with triple neighboring \(L\)-relative dyadic cells, so the choice is measurable and scale equivariant. For instance require each triple at index \(i\ge j-2\) to have at most \(2^i/100\) points. The conditions inspect only data below \(L/2\) if \(j\ge7\). They hold somewhere for every \(L>0\) simultaneously: on the absolute dyadic cells neighboring triple counts are \(o(2^i)\) almost surely by Borel–Cantelli, which gives the relative-cell bound for any \(L\); and independent disjoint multiplicative annuli of ratio 64 have positive void probability \(1/64\) and occur empty arbitrarily near zero. Each such sufficiently small empty annulus contains a whole \([L2^{-j},4L2^{-j}]\).

Use one independent random \(U\) uniform in \((1/12,1/10)\), common to all scales, and put \(\sigma=U\epsilon\). Remove points through \(\epsilon\), insert \(\lceil(D+S(\epsilon))/\sigma\rceil\) distinct evenly spaced interior points in \([\sigma,1.005\sigma]\), and add the points \(1.02\sigma\,2^{-j}\), \(j\ge1\). Denote the resulting process on \((0,\infty)\) by \(T_t(\Pi)\). Above \(\epsilon\) its weighted partial sum is at least \(S(u)+D_t\), hence at least \(u\) for \(\epsilon\le u\le t\). The geometric mesh supplies at least \(u\) up to \(1.02\sigma\). The cluster then supplies at least \(D>\epsilon\). Thus for \(0<u\le t\)
\[
 \int_{(0,u]}z\,T_t(\Pi)(dz)\ge u .
\]
At zero the integral tends to zero. At \(u=t\) it is bounded by \(S(t)+1.1t\). Scale equivariance \(T_{ct}(c\Pi)=cT_t(\Pi)\) gives uniform integrability and uniform negligible early mass in the normalized laws.

Every narrow rich band, with threshold \(K_t(a,b)\ge\lceil2t/a\rceil\) and \(0<a<b\le t\), remains pathwise rich on exactly the same realizations; on that sector all points at or above \(a\) are untouched. The inserted cluster has fewer than \(2L/(1.005\sigma)\) points, because \(D\le L\), \(S(\epsilon)<.01L\) and \(\sigma<L/1000\). A narrow band meeting it cannot meet the mesh or retained points. Bands crossing \(\epsilon\) only lose points and were originally sparse. Ordinary upper-only process and void statements above \(\eta t\) also hold unchanged.

**Palm consistency across scales.** For every inserted \(V\) satisfying (2), use the reset and the *same* \(U\). Since \(L\le v\), the data used to choose \(\epsilon\) and construct the replacement lie below \(v\) and are identical. Consequently the exact pathwise identity is
\[
                   T_t(\Pi+V)=T_v(\Pi)+V.                                \tag{3}
\]
For a tagged single exponent in \((\alpha t,t)\), or for a specified rich narrow tuple with any additional higher labelled points, the applicable label tuples in \(T_t(\Pi)\) are precisely the original ones in \(\Pi\) at the same locations. The same is true of the indicated macroscopic two-band tuples. By the Poisson Mecke identity, summing an arbitrary bounded measurable outside-configuration test over ordered distinct such labels in \(T_t(\Pi)\) equals integrating that test on \(T_{\min V}(\Pi)\) against the ordinary product intensity \(\prod_{w\in V}dw/w\). This statement applies on bounded exponent ranges away from zero; the integrals are finite. A Lebesgue coordinate independent of the configuration can supply the limit's uniform signed window position. The minimum-scale residual law rescales to the same normalized law, as in the occupied fine/coarse comparison.

Thus a common, scale-equivariant, ghost-free family can respect the logical Palm reset as well as all the previously listed ordinary high sectors. This resolves neither the actual distribution of the undetected low-count sector nor the derivative problem. Equation (1) is a theorem about genuine Bernoulli bits, finite-scale Euler outputs and arbitrary varying lower-bit tests. Equations (2)–(3) are an exact continuum point-process model for its insertion hierarchy. They do not produce an additive Euler observable, identify a finite-prime residual at its actual translated ordinate, or furnish the microscopic finite-\(H\) estimates for every bit test asserted in (1). In the Euler identity the coarse location \(s=Q(y-Y)\) fixes the tagged dyadic mantissa \(p/Q=1/s+o(1)\); a cloud of logarithmic exponents alone discards that linkage.