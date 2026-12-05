# A signed quadratic certificate for real empirical and scalar fluctuations

Let \(J\) be the uniform-label reference age at scalar one on the complex physical saddle contour with density \(\beta\). Write \(A=1-r, X=(1+A)/2, x=X-v, \ell=\beta X/J,\ g=\beta(1/J-1)/2,\ a=\beta(X/J-x)\), and define the terminal adjoint \(Z'=\ell Z-1, Z(1)=0\). All derivatives in this note use the spatial parameter \(r\). For scalar direction \(w\) and real survival bridge \(h\in H^1_0\), set
\[
 L'=-\ell L+aw+gh,\qquad L(0)=0 .
\]
The half second variation of the real physical action, with the uniform-label entropy subtracted, equals
\[
 -\frac{w^2}2+\int_0^1\left\{
 \Re\left[-\tfrac12L^2-Z\beta(wx+h/2)L+
 (Zg-\tfrac12\beta(1-2A))wh+\tfrac12\beta h^2\right]
 -h'\Re L-\frac{(h')^2}2\right\}dr.                                      \tag{1}
\]
Indeed the relative age is \(1+\theta L+\theta^2D+O(\theta^3)\) along scalar \(1+\theta w\) and empirical survival \(A+\theta h\). Its second-order equation is \(D'=-\ell D-\beta(wx+h/2)L+gwh\). Multiplying by the terminal adjoint eliminates its integral. The spatial density is \(1-\theta h'\), accounting for the mixed label and age term. The entropy expansion for smooth bounded directions gives the last negative square; continuity extends (1) to all Dirichlet directions.

Let the real state be \(y=(w,h,\Re L,\Im L)\) and let \(u=h'\). Then \(y'=My+bu\) with \(b=(0,1,0,0)^\top\) and matrix \(M\) from the displayed equation for \(L\). Write the running integrand before the control penalty as \(y^\top C y+2u d^\top y\), so \(d=(0,0,-1/2,0)^\top\) and \(C\) is the symmetric matrix read directly from (1). To retain a density debit \(c>0\), choose a real symmetric piecewise affine matrix \(P\) satisfying
\[
 -P'\succeq M^\top P+PM+C+\frac{(Pb+d)(Pb+d)^\top}{1/2-c}.
\]
At the terminal boundary allow \(y^\top P(1)y=-\lambda h(1)^2+2\eta wh(1)\), identically zero for bridges. Integrating the derivative of \(y^\top P y\) and maximizing the scalar control gives
\[
 \Re Q_v(w,h)-\tfrac12\|h'\|_2^2
 \le -(1/2-P_{00}(0))w^2-c\|h'\|_2^2 .
\]
Thus any positive scalar gap and positive density debit give the full signed Cameron–Martin criterion for the joint Gaussian. The terminal cross term is a free multiplier for the known endpoint constraint.

The checker constructs a trial slope by a midpoint predictor, enclosing all field quantities on whole closed spatial cells. It then inflates only the four diagonal slopes until the symmetric residual of the displayed matrix inequality is certified nonnegative by diagonal dominance. For a trial pair of exact binary64 endpoints the actual slope is recomputed by guarded subtraction and division; the trial numerical midpoint has no proof burden. Affinity puts the true matrix throughout each closed cell in the entrywise hull of its endpoints. The reference age follows from its integrated equation after subtracting \(X/(X-v)\), whose derivative is \(v/[2(X-v)^2]\). The terminal adjoint uses an enclosing disk for the entire partial-step variation-of-constants exponential. All pressure data are evaluated on the actual graded mesh. Each pressure solution is identified at the local parameter center with the previous anchored uniform or graded pressure BVP, using the IVP inclusion lemma. Thus this calculation applies to the canonical profile even when the local proof uses a different spatial mesh.

For the upper natural-circle arc from \(t=27/32\) through \(63/64\) the accompanying exact tiling runs fix \(c=1/1024\) and check every full parameter cell, including its two endpoints. The complete run exited zero on exactly 896 closed cells. The smallest certified scalar gap is 0.0184521577175, and the minimum pressure-branch inclusion margin is 2.07728484224e-07. Complex conjugation supplies the lower arc. This is a local fluctuation statement. Exponentially small contributions of macroscopic empirical and scalar configurations require additional estimates to conclude physical nonvanishing in the middle interval.

## Uniform separation in a fixed local neighborhood

On this compact arc the analytic real part of the local action in the scalar coordinate and uniform survival norm has expansion \(H_*+\Re Q_v(w,h)+O(r^3)\), uniformly for \(r=|w|+\|h\|_\infty\) small. Here \(h=A_\mu-A\). There are constants \(r_0,c'>0\), independent of the spectral cell, such that
\[
 B_v(1+w,\mu)-D(\mu\|dr)\le H_*-c'(w^2+D(\mu\|dr)),\qquad r\le r_0 .
\]
Indeed if the entropy exceeds \(2K r^2\), where \(K\) bounds the local analytic action increment divided by \(r^2\), the conclusion follows immediately. Otherwise write \(p=d\mu/dr\) and \(D=D(\mu\|dr)\). Measures of infinite entropy are irrelevant. For fixed \(0<\delta<1/1024\), clip \(p-1\) to \([-\delta,\delta]\), subtract the spatial mean, and let \(g\) be the survival bridge whose negative derivative is this bounded centered function. With \(L(p)=p\log p-p+1\), Taylor's inequality on the clipped interval and monotonicity beyond it give
\[
 \|g'\|_2^2\le 2(1+\delta)D.
\]
Convexity gives \((|p-1|-\delta)_+\le L(p)/\log(1+\delta)\), including the lower tail. Therefore \(\|h-g\|_\infty\le2D/\log(1+\delta)=O(r^2)\). In the quadratic form, replacing \(h\) by \(g\) costs \(O(rD)\) by continuity of its bilinear polarization in the scalar and uniform survival norms. Substitution in the certified Riccati inequality leaves a strictly negative multiple of both \(w^2\) and \(D\), since \((1-2/1024)(1+\delta)<1\). Pinsker's inequality gives \(r^2\le2w^2+D\); choosing a sufficiently small fixed \(r_0\) absorbs the cubic remainder and the clipping error. All constants are uniform on the finite cover. This gives the local fixed-scale entropy gap as well as the Gaussian criterion. Larger scalar or empirical deviations remain a distinct condition.

~~~sh
g++ -pipe -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_riccati_canonical.cpp -o dense_right_riccati_canonical
python dense_right_riccati_cover.py > dense_right_riccati_cover.out
~~~
