# The exact spectral quotient as differentiation of physical density modes

Use \(J,q,c=J^{-1}q,\ell,g=\ell J^k c\) and the quotient \(C_{\rm sp}\) of [SPECTRAL_REDUCTION.md](SPECTRAL_REDUCTION.md). Put \(V=\bigcap_{r=0}^{k-1}\ker(\ell J^r)\) and \(H=J-q\ell J^k/g\), so \(H|_V\) is similar to \(C_{\rm sp}^{-1}\). Here \(k\ge2\) and \(Y=(mn/k)C_{k,m,n}\) is the normalized physical cost.

For every column \(v\) define the scalar function and map
\[
 f_v(y)=\ell J e^{-yJ}v,\qquad \mathcal O:v\longmapsto f_v,\qquad p=f_c .
\]
They are exponential polynomials, and \(p\) is the physical density of \(Y\). In fact for \(s\ge0\),
\(\int e^{-sy}p(y)\,dy=\ell(J+sI)^{-1}q=\mathbb E e^{-sY}\), and uniqueness identifies the finite measures. Every eigenvalue of \(J\) is real and at least one. The exact state-space identities are
\[
 \int_0^\infty f_v=\ell v,\qquad f_{Jv}=-f_v',\qquad
 f_{J^{-1}v}(y)=\int_y^\infty f_v(t)\,dt .
\]
In particular the rank-one map \(B=(I-c\ell)J^{-1}\) becomes a centered backward integral with the physical density as its centering vector. Nilpotent chain elements \(J^rc\) go to \((-1)^rp^{(r)}\).

On \(V\), \(f_v=O(y^{k-1})\) at zero, and \(p^{(k-1)}(0)=(-1)^{k-1}g>0\) with all preceding derivatives zero. Thus \(h_v=f_v/p\) has a finite value \(h_v(0)=\ell J^kv/g\). The density is positive for \(y>0\) by the positive physical exponential-path representation. The calibrated action of the **original feedback** is
\[
 \boxed{f_{Hv}=-(f_v-h_v(0)p)',\qquad
 h_{Hv}=-h_v'-(\log p)'(h_v-h_v(0)).} \tag{1}
\]
The kernel of \(\mathcal O\) equals \(\bigcap_{r\ge0}\ker(\ell J^r)\), by power series and invertibility of \(J\). It is contained in \(V\) and invariant under \(J,J^{-1},H\). On this kernel \(H=J\), so its reciprocal eigenvalues already have modulus at most one. Hence proving an expanding metric for (1) on its image suffices for the full eigenvalue bound. This retains the original quotient even when the physical rational function has pole cancellations.

One natural dense Gram is \(G_{\rm phys}(v,w)=\int f_v\overline{f_w}/p\). It is positive definite modulo \(\ker\mathcal O\). Finiteness at zero follows above; at infinity \(p(y)\ge c e^{-y}\) for sufficiently large \(y\) on each fixed board, since a positive-probability trajectory reaches the unit-scale holding at \((k,0)\). All density modes decay as a polynomial times \(e^{-y}\). The [added-row identity](added-row-beta-gram.md) represents this physical expectation by the base-board tilt \(e^{-aT}\). It is a specific testable metric, with no proved expansion. A 96-node numerical Gauss--Laguerre evaluation at \((k,m,n)=(3,4,5)\) gave a minimum generalized eigenvalue near \(-0.63536\) for \(H^*G_{\rm phys}H-G_{\rm phys}\) relative to \(G_{\rm phys}\). This diagnostic does not certify a sign exactly.

## An energy estimate with one exceptional direction

For \(0<\tau<1\) define the dense Gram on the observable image
\[
 G_\tau(v,w)=\int_0^\infty e^{2\tau y}f_v(y)\overline{f_w(y)}\,dy .
\]
In the full state space its real matrix is the solution of
\((J-\tau I)^*G_\tau+G_\tau(J-\tau I)=(\ell J)^*\ell J\), restricted afterwards to \(V\). On the hyperplane \(h_v(0)=0\), equation (1) and integration by parts give
\[
 (H^*G_\tau H-\tau^2G_\tau)[v,v]
  =\int_0^\infty |(e^{\tau y}f_v)'|^2\,dy .
\]
Both boundary terms vanish, because \(k\ge2\) and \(\tau<1\). The right side is strictly positive on every nonzero observable vector in that hyperplane. The defect therefore has at most one negative direction.

For this particular Gram the remaining direction genuinely fails near \(\tau=1\), already at \((k,m,n)=(3,4,5)\). Write the physical Laplace transform \(F(-s)=P(s)/D(s)\), where
\[
 P=(40s^3+243s^2+495s+324)/324,\qquad
 D=(s+1)(2s+3)(5s+6)(5s+9)^2(8s+9)/13122 .
\]
In the exact ordering of the old \(J\) take
\[
 v=(-19/4,\,59/16,\,529/12,\,-139/64,\,-3535/144,\,-571/12)^T .
\]
Direct rational multiplication gives \(v\in V\), \(h_v(0)=1\), and
\[
 \mathcal L f_v=(P-1-s)/D,\qquad
 \mathcal L f_{Hv}=s(1+s)/D .
\]
Here \(P(-1)=8/81\). The first mode has a nonzero simple pole at \(s=-1\), while the second has that pole canceled and all its poles strictly further left. Thus \(G_\tau(v,v)\to\infty\) as \(\tau\uparrow1\) but \(G_\tau(Hv,Hv)\) stays bounded. This is an exact obstruction for this exponential-density metric; it does not determine the sign of a different dense Gram.

## What the added-row contraction intertwines

On the base \(k\)-by-\(n\) board let \(S=nC/k\) and take the physical threshold \(T\ge S\). On the open disk, \(P_u=\exp(-T+uS)\) is a scalar Schur multiplier for almost every board. For any real \(a\ge0\) define \(h_a(u)=\exp[-aT+(k/2+a)uS]\). Then \(h_{a+1}(u)=P_u h_a(u)\). These vectors are square integrable throughout the disk: for \(2a\) an integer the norm follows immediately from the added-row law evaluated at the real mark \(\Re u\), and general \(a\ge0\) follows for the present purpose by interpolation or by the bound \(T\ge S\) and the integrability of the base transform. In particular
\[
 K_{(a,u),(b,v)}
 =\frac{\langle h_a(u),h_b(v)\rangle-\langle h_{a+1}(u),h_{b+1}(v)\rangle}
 {1-u\bar v}
\]
is positive semidefinite. This follows by integrating the disk Schur kernel of each scalar \(P_\bullet\) against the diagonal multipliers \(h_a(u),h_b(v)\). Take the convention that the first argument of the inner product is linear. When \(2a\) is an integer the actual normalized surplus transform is
\[
 \frac{F_{2a}(R_{2a}u)}{\binom{k+2a}{k}}=\langle h_a(u),h_a(\bar u)\rangle .
\]
At a nonreal \(u\) this is a bilinear square on the complexification of a real Hilbert space and can vanish for a nonzero vector. The proved Schur kernel governs surplus shifts, whereas (1) governs the exact matrix quotient at fixed surplus. No operator identifying these two actions, or full physical disk conclusion, is asserted.
