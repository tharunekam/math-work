# An actual finite-palette bound at house two in mixed-signature norm windows

Let \(K/F\) be quadratic, \(d=[F:\mathbb Q]\), with \(r\ge1\) complexified real, \(s\) split real and \(c\) complex base places. Thus \(d=r+s+2c\). Fix one complexified real place as physical. Let \(I\) be a nonzero fractional ideal of \(K\) and put \(\mu=N_{K/\mathbb Q}(I)^{1/(2d)}\). Use a common translated copy of \(I\) and the same translate as the window center. Subtracting that translate at the outset lets us work in \(I\). At each base place choose \(\lambda_v>0\). At real or complex split places also choose a reciprocal stretch \(h_v>0\). The window is
\[
 |x_v|\le2\lambda_v \quad (v\ \text{complexified real}),\qquad
 |x_{v,+}|/h_v+h_v|x_{v,-}|\le2\lambda_v
        \quad(v\ \text{real split or complex}).
\]
Complex places are counted twice in \(\bar\lambda=(\prod_v\lambda_v^{[F_v:\mathbb R]})^{1/d}\), with local weights \(1\) at real places and \(2\) at complex places.

There are universal constants \(\eta,c_0>0\) such that if \(\bar\lambda/\mu\le1+\eta\), then any disjoint finite equal-sized \(A,B\) in this window have at least \(c_0|A|\) actual cross distances. The result is uniform in the field, signature, individual stretches and radii, and does not require lattice-point asymptotics. No numerical size for \(\eta\) or \(c_0\) is claimed. The isotropic unscaled case includes radius two at every place.

## A local gap for a split complex place

In normalized coordinates let \(|z|+|w|\le2,\ |b|+|c|\le2\) in \(\mathbb C^2\). Fix \(\delta=(z-b)(w-c)\) with \(|\delta|\ge e>0\). The feasible values \(\alpha=zw\) form a compact subset of the closed unit disk. Its intersection with the unit circle always misses a nonempty open arc.

Indeed \(|\alpha|=1\) forces \(|z|=|w|=1\). Since \(\delta\ne0\), \(z\ne b\) and \(w=(cz+t)/(z-b)\), where \(t=\delta-bc\). Unless the equality \(|cz+t|=|z-b|\) holds identically for \(|z|=1\), its Fourier polynomial has degree at most one and has at most two solutions. In the identity case comparison of coefficients gives
\[
 b=-t\bar c,\qquad |c|^2+|t|^2=1+|b|^2,
 \qquad (1-|c|^2)(1-|t|^2)=0.
\]
If \(|c|=1\), then \(t=-bc\) and \(\delta=0\), excluded. Hence \(|t|=1\) and \(|c|=|b|<1\), using the pin bound. In this case
\[
 \frac{\alpha}{t}=
 \frac{1+(c/t)z}{\overline{1+(c/t)z}}.
\]
The angle of \(1+(c/t)z\) lies in \([-\arcsin|c|,\arcsin|c|]\), an interval strictly shorter than \(\pi\). Doubling it still misses an open arc on the circle. This includes \(c=0\).

For \(m\) distinct complex numbers set
\[
 G_m(z_1,\ldots,z_m)=\prod_{i<j}|z_i-z_j|^{2/(m(m-1))}.
\]
There exist \(m_e<\infty,\ k_e>0\), depending only on \(e\), such that \(G_m\le1-k_e\) for \(m\ge m_e\) values in any one feasible set as above. The uniformity in \(b,c,\delta\) matters here.

We prove the gap directly. For any \(m\) points in the unit disk, the Vandermonde determinant and Hadamard's inequality give \(G_m\le m^{1/(m-1)}\). If the asserted gap fails, take a sequence \(m\to\infty\) with \(G_m\to1\). Pass to convergent parameters \((b,c,\delta)\), using \(|\delta|\le4\), and to a weak limit \(\nu\) of the empirical probability measures. The incidence graph, including the witnesses \(z,w\), is compact. Thus the support of \(\nu\) belongs to the feasible set of the limiting parameters, which still have \(|\delta|\ge e\).

For completeness we show that \(\nu\) must be Haar probability on the whole unit circle. For \(0<\rho<1\),
\[
 \rho|z-w|\le |1-\rho^2z\bar w|\qquad(|z|,|w|\le1).
\]
If both points have modulus \(<a<1\), the ratio of the left side to the right is bounded above by \(C_a=2a/(1+a^2)<1\). This follows from
\(
 1-|(\xi-\zeta)/(1-\xi\bar\zeta)|^2
 =(1-|\xi|^2)(1-|\zeta|^2)/|1-\xi\bar\zeta|^2
\)
at \(\xi=\rho z,\ \zeta=\rho w\). The power series of the logarithm gives the exact identity
\[
 \frac1{m^2}\sum_{i,j}\log|1-\rho^2 z_i\bar z_j|
 =-\sum_{k\ge1}\frac{\rho^{2k}}k
       \left|\frac1m\sum_i z_i^k\right|^2.
\]
Removing the diagonal costs \(O_\rho(1/m)\). Sum the preceding two-point inequalities over \(i\ne j\); the tighter factor contributes \(\log C_a\) for ordered distinct pairs inside \(|z|<a\). Take a limit and use the lower limit of the fraction of points in this open disk. For each fixed positive integer \(k\) this gives
\[
 0\le-\log\rho-\frac{\rho^{2k}}k\left|\int z^k\,d\nu\right|^2+
             \nu(\{|z|<a\})^2\log C_a.
\]
Let \(\rho\uparrow1\). Both nonpositive terms have to vanish. Thus \(\nu\) has no mass inside the unit disk and all its nonconstant Fourier coefficients vanish, including the negative coefficients by complex conjugation. Trigonometric polynomial approximation gives Haar probability. Its support is the whole unit circle, contradicting the missing arc at the limiting parameters. This proves the local gap.

## Combining the places

For a physical pin \(b\in B\) and a fixed cross distance, set \(\beta=N_{K/F}b,\ \delta=N_{K/F}(a-b)\) for any endpoint \(a\) at that distance. Injectivity of the physical embedding of \(F\) makes \(\delta\) the same for the whole pinned fiber. Disjointness implies \(\delta\ne0\). We first treat \(\delta\ne\beta\). Suppose its endpoints have \(m\) distinct origin norms \(\alpha_i=N_{K/F}a_i\). They are distinct at every embedding.

At each embedding normalize by dividing \(\sigma\alpha_i,\sigma\delta,\sigma\beta\) by \(\lambda_v^2\). The inputs at a split place are normalized by dividing their first coordinate by \(h_v\lambda_v\) and multiplying their second by \(h_v/\lambda_v\). Suppress primes on the resulting normalized symbols below.

* At a complexified real place, all \(\alpha_i\) belong to \([0,4]\). The triangle inequality also gives \(\alpha_i\ge(\sqrt\delta-\sqrt\beta)^2\). Thus if \(|\delta-\beta|\ge e\), the enclosing interval has length at most \(4-e^2/36\), since \(\sqrt\delta+\sqrt\beta\le6\).
* At a real split place, \(|\alpha_i|\le1\) by AM–GM, so the enclosing interval has length at most \(2\).
* At a complex base place, \(|\alpha_i|\le1\), and the local gap applies whenever \(|\delta|\ge e\). The conjugate embedding of the same place has the same bound.

For points in a real interval of length \(L\), a Chebyshev Vandermonde bound gives
\[
 G_m\le(L/4)C_m,\qquad
 C_m=\exp(\log(m)/(m-1)+2\log 2/m)\longrightarrow1.
\]
Indeed use monic Chebyshev polynomials as the determinant columns, bounded by \(2(L/4)^j\) for \(j\ge1\), and use Hadamard. The unit-disk bound in the preceding section is also at most \(C_m\). Consequently all embeddings satisfy \(G_m\le C_m\). Each of the favorable cases listed above gives \(G_m\le(1-k)C_m\) for \(m\ge m_e\), with \(k=\min(1/2,e^2/144,k_e)>0\).

Put \(J=N_{K/F}(I)\). For \(a,b\in I\), all unnormalized origin and difference norms belong to \(J\), as is seen by the fractional-ideal norm. For nonzero \(\xi\in J\) one has \(|N_{F/\mathbb Q}\xi|\ge N_{F/\mathbb Q}J=N_{K/\mathbb Q}I=\mu^{2d}\). Thus the two arrays of normalized magnitudes \(|\delta|\) and \(|\delta-\beta|\) both have embedding geometric mean at least \(\mu^2/\bar\lambda^2\). They are bounded above by \(32\) because \(|\beta|\le4,\ |\delta|\le16\) everywhere. Initially require only \(\bar\lambda/\mu\le2\), so the geometric mean is at least \(1/4\). For either array, the fraction of its entries smaller than \(e=2^{-40}\) is at most \(7/45<1/6\), by comparing the product to \(32^{d}(e/32)^{fd}\).

One of \(r,s,2c\) is at least \(d/3\). If this is \(r\), at least \(d/6\) embeddings of this type have \(|\delta-\beta|\ge e\). If it is \(s\), every embedding of that type is favorable. If it is \(2c\), at least \(d/6\) complex embeddings have \(|\delta|\ge e\). In every case the geometric mean of the normalized \(G_m\) is at most \(C_m(1-k)^{1/6}\).

Conversely each unnormalized \(\alpha_i-\alpha_j\) is a nonzero element of \(J\). Taking absolute field norms pair by pair shows that the normalized \(G_m\) has embedding geometric mean at least \(\mu^2/\bar\lambda^2\). It follows that
\[
 1\le (\bar\lambda/\mu)^2 C_m(1-k)^{1/6}.
\]
Choose a universal \(0<\eta<1\) with \((1+\eta)^2(1-k)^{1/6}<1\). For \(\bar\lambda/\mu\le1+\eta\), the inequality fails for every \(m\) above a fixed absolute integer \(M\). This bounds the number of origin norms on every nonexceptional pin fiber.

## Recovering the physical palette

For a nonzero pin \(b\), a circle centered at \(b\) meets a given origin-centered circle in at most two points, including tangencies and radius zero. Every nonexceptional pin fiber therefore has at most \(2M\) actual endpoints. If \(n=|A|=|B|\ge3\), choose two distinct nonzero pins in \(B\). Their exceptional circles, with squared radii \(\beta=N b\) from their respective centers, are distinct circles through the origin and have at most two common points, even for collinear centers. Every remaining endpoint is nonexceptional for at least one of the pins. If \(D\) is the full number of cross distances, then \(n\le4M D+2\). Also \(D\ge1\) whenever \(n>0\), so \(D\ge n/(4M+2)\) in all cases, including \(n=0,1,2\).

This argument uses the complete incidence relation in the local split complex fiber and integral absolute norms across embeddings. A volume estimate for an output window alone would not imply this finite statement.