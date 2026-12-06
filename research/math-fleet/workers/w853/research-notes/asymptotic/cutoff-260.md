# Unrestricted integer path-band permanent comparison from order 260

For \(260\le n\le314\) the original \(n\) by \(n\) matrices obey \(\log(\operatorname{per}A/\operatorname{per}D)\ge q/256\), \(q=n^{-2}\sum_d(f(d)-d)^2\). As before, \(f(0)=0\) and \(f\) permutes \(1,\ldots,n-1\). This extends cutoff-315.md. Three new ingredients give the estimates below.

## Natural entry moments and deleted minors

Let \(S_0\) be the natural doubly stochastic scaling, \(B_0=J-S_0\succeq0\), and \(\mu_j=n^{-2}\sum_{i,l}(nB_{0,il})^j\). The finite calibration gives \(\operatorname{tr} B_0^2\in[.31087,.31094]\), \(\operatorname{tr} B_0^4\in[.06519,.06523]\), and \(a_{\rm edge}\le1.087\). All 55 true scale vectors are bounded by their certified integer proposals times or divided by 1.000001. Enclose each real \(nB_{0,il}=1-(|i-l|/n)a_i a_l\) by rounding out to one millionth. For odd \(j\), its \(j\)-th power increases on the whole real line; for even \(j\) take the larger absolute endpoint. Summing gives \(\mu_3,\mu_4,\mu_5,\mu_6\) at most .066,.160,.074,.104, respectively. For \(j\ge6\), \(|nB_{0,il}|\le1\) by positive semidefiniteness and \(B_{0,ii}=1/n\), hence \(\mu_j\le\mu_6\). These are **entrywise** moments; the earlier even trace bounds concern matrix powers.

In natural-omitted-wick.md and the natural permanent upper bound, replace \(\sqrt\sigma\) in the coefficient of \(c_{k-j}\) by \(\sqrt{\mu_{j,\rm upper}}\) for \(j\ge3\). This follows from the exact Wick identity \(\|p_j\|_2^2=j!n^{-(j-2)}\mu_j\). The pure paired upper bound continues to use its previous matrix traces, and the high-degree geometric tail still uses \(\sqrt\sigma\). The order-four *nonpaired* correction in the natural upper can be dropped because it is nonpositive, as shown below. The resulting natural upper is 1.195101241. The degree-22 natural lower bound is 1.1784734. The omitted-coordinate estimates applied with the conservative lower 1.17 give \(n|M_1-1|\le5.159,\ n|M_2-1|\le17.216\), and \(n\) times the full half-range of a changed deleted row at most 6.922.

## Scale motion along the entire interpolation

Natural-even-resolvent.md proves the improved scale bounds used here, including the hypothesis on the reflection-even natural spectral norm and the signed raw row-mass estimate. The exact calibration checks \(.272^2+(754/1546)^2\ge.31094\). Each small and medium cell starts from the existing uniform raw overlap and then intersects it with four successive even-resolvent bounds. These give a uniform \(D_2\ge\sum(v_i-1)^2\). In the medium squared-scale, Fourier perturbation, and covariance formulas, use the smaller available upper bounds for the mean absolute movement, squared movement and variance. The finite domain in the absolute movement bound is \(n\le314\). The positive paired coefficient multipliers use 314, and the adverse and natural upper multipliers use 260. The endpoint mixed capacity ladder uses the same interpolation enclosure when its hypotheses hold; when its initial resolvent check fails, the earlier raw ratio enclosure still applies. It retains the minimum between direct and resolvent upper bounds on absolute and squared scale masses. All threshold comparisons use outward rational enclosures.

## Low-order Taylor remainders on the actual stochastic path

Let \(G=B-B_0\) and \(B(z)=B_0+zG\), where \(z\) is the comparison parameter between stochastic endpoints. Write \(A_k=n^k/(n)_k\); the signed degree refers to the coefficient multiplying \(A_k\) in the expansion by the number of matrix entries. In degree three the entire signed contribution is \(-\tfrac23 A_3\sum B(z)_{ij}^3\). In degree four the difference between the full Wick coefficient and the previously retained pure-pair coefficient is
\[
 \tfrac32 A_4\left[\sum_{ij}B(z)_{ij}^4-\sum_i\Big(\sum_j B(z)_{ij}^2\Big)^2\right].
\]
Indeed \(e_3=p_3/3,\ e_4=p_2^2/8-p_4/4\), and the two mixed Wick contractions each give \(4!\sum_i(\sum_jB_{ij}^2)^2\). These polynomial identities extend from positive covariance matrices to all real symmetric matrices with zero row sums because the positive definite cone on \(\mathbf1^\perp\) is relatively open. The bracket is always nonpositive, which also justifies the preceding natural upper modification.

Let \(g_F\ge\|G\|_F,\ g_\infty\ge n\max|G_{ij}|,\ g_2\ge n\max_i\sum_jG_{ij}^2\). Use the existing scale, signed Frobenius, entry and row-square increment bounds. The downward Taylor cost after the linear term for the cubic contribution is at most
\[
 A_3(2+2g_\infty/3)g_F^2/n.
\]
Here \(n|B_{0,ij}|\le1\). For the quartic correction, the first sum is convex along the real path and costs zero. Write \(s_i=\sum_jB_{0,ij}^2,\ t_i=\sum_jB_{0,ij}G_{ij},\ u_i=\sum_jG_{ij}^2\). The remaining term has row square \((s_i+2zt_i+z^2u_i)^2\). After its constant and linear parts, its value at 1 is \(2s_i u_i+4t_i^2+4t_i u_i+u_i^2\). Use \(t_i^2\le s_i u_i,\ n s_i\le r_0=.391\) and \(\sum u_i\le g_F^2\). The downward cost is at most
\[
 \tfrac32 A_4[6r_0+4\sqrt{r_0g_2}+g_2]g_F^2/n.
\]
The natural first-variation formula for the **entire** permanent is still used once. The convex pure paired coefficients are retained throughout.

For each nonpaired degree \(5\le k\le22\) separately use Cauchy's integral estimate for its tail past first order. On a circle of radius \(R>1\), an absolute bound \(M_k(R)\) gives \(M_k(R)/[R(R-1)]\). Take the minimum over the five radii given by .24,.30,.38,.50,.72 divided by \(\sqrt{q_+}\) and rounded down. Apply the same minimum separately to the signed tail beyond degree 22. Since only finite positive upper bounds are compared, each degree may use a different circle. The feature estimates on the circle use the even/odd sector bound and \(D_2\) just described. The final burden is divided by the proven natural permanent lower and by the lower cell endpoint. In the medium comparison use the centered row and sector moment estimates of cutoff-315.md with the new scale enclosure.

## Numerical conclusion

The full 304-cell small comparison covers \([.000010,.020]\), with least slack .1247424. For nonidentity, \(q\ge2/314^2>.000010\). The signed medium comparison covers [.020,.155] in 165 cells; its least adjusted lower is 1.196895. The capacity ladder covers \(q\ge.155\), through intermediate thresholds .160,.190,.240,.325,.470, with the universal scale inequality above .470. The natural upper throughout is less than 1.19511. In particular a nonidentity permutation strictly increases the permanent at every order in this window.

Run `node cutoff-260.js natural-profile/profile.json` from the asymptotic directory. All assertions about relocated dimensions have been evaluated anew. The remaining unsolved unrestricted finite interval is 22–259, since order 21 now has a complete disjoint certificate.
