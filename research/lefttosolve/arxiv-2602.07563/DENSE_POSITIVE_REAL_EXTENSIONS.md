# Continuation of the dense balanced real interval toward both endpoints

Fix \(m=n=2k\) and \(v=2u\). On any compact real subset of
\[
                   (0,1]\ \cup\ (3/2,2),
\]
the physical transform is nonzero in a complex neighborhood of fixed positive width, uniformly in all k. With the separate middle-interval argument for \(1\le v\le3/2\), the positive origin radius, and the fixed first-pole cap, this gives a fixed-width tube inside the natural disk along its positive real radius. The present estimates concern this balanced family.

Use the notation, bounded-spin conditional recursion and scalar saddle in [the interior proof](DENSE_INTERIOR_FIXED_DISK.md), and the quantitative cube Prékopa lemma of [the variance proof](DENSE_INTERIOR_VARIANCE_TUBE.md). Those arguments apply at any real reference \(v_0>0\) provided the real cutoff has an exponentially localized peak on a fixed compact interval of positive T, the complex conditional recursion contracts there, and the scalar tails are exponentially smaller than the peak. The one-site positive weights and their local complex relative log bounds are uniform near each reference with \(v_0>0\). The real integrated V density is log-concave with bounded coordinatewise log-Lipschitz constants also at every such v. All results below follow using the full transform on the positive real reference, then the same nonlinear scalar saddle.

## Toward zero

Multiply the site integral by v for convenience. With \(d=v-1\), the bounds \(0\le R\le\sum_i\min(U_i,V_i)\) give exactly
\[
 \left[\int_0^T e^{d h}dh\right]^k\le v^k Z(T,v)\le
 \left[T+v\int_0^T \frac{e^{dh}-1}{d}\,dh\right]^k .
\]
The limits at d=0 are continuous. For \(0<v\le1\), the lower mass at T=1 is at least \(1-e^{-1}\); the upper one is at most \(T+T^2/2\). Set \(a=1/10,A=399/100<4\). At the two ends the upper exponent \(\log(T+T^2/2)-T\) is strictly below \(\log(1-e^{-1})-1\): at a it is less than −2.3, at A less than −1.50, while the latter number is greater than −1.46. These inequalities can also be read directly by exponentiation. The upper exponent is increasing before a and strictly decreasing with derivative bounded away from zero after A. All inequalities persist near each positive real reference. For complex v on the real integration line use the absolute real bound with \(\Re v\) (and absorb the harmless factor \((|v|/\Re v)^k\) when using the normalized comparison). The peak therefore stays away from the ends and any fixed shrinkage in the inequalities preserves exponential tails. Since \(A/4<1\), the original complex recursion and scalar saddle apply. Compactness gives the stated uniform neighborhoods including v=1. The positive radius about zero on this aspect ratio handles the limit \(v\downarrow0\).

## A conditional contraction independent of the size of the cutoff

Fix a reference \(3/2<v_0<2\), with \(d=v_0-1>1/2\). Use unscaled real U,V coordinates at a fixed T for the reference only. The same argument works for any choice of exterior fields and their real probability mixtures in the recursion. Exterior pairs are averages of concave min functions and thus preserve joint log-concavity on \([0,T]^S\times\mathbb R_+^S\), using the unscaled half-line V representation before clipping. All pair weights remain monotone in each U. For any active site, the marginal U density divided by \(e^{dU}\) is nondecreasing: the integrand after pulling out this exponential is nondecreasing pointwise in U. As a consequence \(\Pr(T-U>h)\le e^{-d h}\) by translating the U integral to the right by h. The marginal V density multiplied by \(e^{dV}\) is nonincreasing: the total reward's V slope is at most one, including mixtures from exterior sites. Indeed its one-site term contributes at most \(1/2+1/(2k)\), and each of the \(k-1\) pairs contributes at most \(1/(2k)\) through a min involving this V. Translation similarly gives \(\Pr(V>h)\le e^{-dh}\).

Both \(B=T-U\) and \(M=\min(U,V)\) have log-concave survival functions. Each survival is the marginal of a jointly log-concave integrand restricted by affine inequalities in the site coordinates and the threshold. Moreover \(\mathbb EB\le1/d\) and \(\mathbb EM\le\mathbb EV\le1/d\). A positive variable X with log-concave survival S and \(S(0)=1\) obeys \(S(x+y)\le S(x)S(y)\); integrate this over the positive quadrant to obtain \(\mathbb EX^2\le2(\mathbb EX)^2\). Thus in every such real marginal
\[
              \operatorname{sd}(U),\operatorname{sd}(M)\le 1/d .
\]

When an external spin is changed, the difference \(f_j^0\) of its two real pair fields at j has the form \((2k)^{-1}[g_1(U_j)+g_2(M_j)]\), where each g is a real 1-Lipschitz difference \(\min(b,x)-\min(a,x)\). The standard independent-copy variance identity for a Lipschitz function and the triangle inequality in centered \(L^2\) give \(\operatorname{sd}(f_j^0)\le1/(kd)\). For a complex log likelihood H with oscillation at most \(\eta\), (1) of the interior proof now admits the refinement
\[
 |P_c(f)-P(f)|\le \frac{e^\eta}{2-e^\eta}\frac{\eta}{2}\operatorname{sd}_{P}(f)
 \qquad (f\text{ real}).
\]
Project \(e^H\) to a real phase in the covariance and use its oscillation to bound its standard deviation by \(e^\eta\eta/2\). The conditional log-likelihood induction therefore contracts with coefficient at most \(e^\eta/[(2-e^\eta)2d]<1\) for small \(\eta\), uniformly in T. On any fixed compact positive T interval all complex site and pair perturbation errors are still \(O(\delta)\) after summation. The improved argument hence supplies the same conditional nonvanishing and bounded analytic derivatives.

For each fixed reference, the real cutoff can indeed be localized on some such compact interval. In the preceding exact site upper comparison its logarithm minus T tends to \(-\infty\) as \(T\downarrow0\) and at infinity is \(-(1-d)T+O(1)\). The lower value at T=1 is positive before taking logarithms. Choose a,A so the outside upper exponent lies strictly below the lower exponent at 1 with a fixed negative linear slope on the far tail. The same inequalities persist for v near the reference. Strong cube concavity and the scalar saddle now prove a fixed complex neighborhood there. Compactness gives the result for each compact high-v range. The existing fixed first-pole cap at this aspect ratio handles the endpoint within the open disk.
