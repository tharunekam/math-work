# Infinite-order flatness at a zero of a smooth midpoint-jet field

Let \(C\) be a smooth field of symmetric real cubic tensors on an open subset of a finite-dimensional real Euclidean space. Suppose it satisfies JD Jones's fourth- and sixth-order midpoint jet equations. At every point \(p\) with \(C(p)=0\), all derivatives of \(C\) vanish.

Consequently, a real-analytic field satisfying both jets on a connected open set and vanishing at one point is identically zero.

The proof uses the actual seven terms of the sixth jet involving second or third derivatives. The twenty terms containing \(C^3DC\) enter at a higher order near a zero.

## The seven-term calculation

First let \(C\) be homogeneous of positive degree \(k\). Fix a base point \(x\), and use \(h=x\) as the jet's input. Write
\[
 F=C(x)(x,x),\qquad Lw=C(x)(x,w),\qquad
 Bw=DC(x)[w](x,x).
\]
Euler's identities give
\[
\begin{aligned}
 DC[x]&=kC,&
 D^2C[x,x]&=k(k-1)C,&
 D^3C[x,x,x]&=k(k-1)(k-2)C,\\
 D^2C[x,u]&=(k-1)DC[u],&
 D^3C[x,x,u]&=(k-1)(k-2)DC[u].
\end{aligned}
\]
All tensors are evaluated at the fixed base point.

The table gives the contributions of the seven derivative terms in their literal order in the sixth jet. Let
\(t=DC[x](x,x)\),
\(v=D^2C[x,x](x,x)\),
\(w=D^3C[x,x,x](x,x)\), and write \(J,H,T\) for the first, second, and third derivatives of \(C\).

| Term | Coefficient of \(LF\) | Coefficient of \(BF\) |
| --- | ---: | ---: |
| \(C(x,w)/90\) | \(k(k-1)(k-2)/90\) | \(0\) |
| \(-J_x(x,v)/45\) | \(-k^2(k-1)/45\) | \(0\) |
| \(7J_v(x,x)/180\) | \(0\) | \(7k(k-1)/180\) |
| \(-H_{x,x}(x,t)/180\) | \(-k^2(k-1)/180\) | \(0\) |
| \(H_{x,t}(x,x)/60\) | \(0\) | \(k(k-1)/60\) |
| \(-T_{x,x,x}(x,F)/45\) | \(-k(k-1)(k-2)/45\) | \(0\) |
| \(T_{x,x,F}(x,x)/40\) | \(0\) | \((k-1)(k-2)/40\) |

Thus their sum is
\[
 \frac{k-1}{360}\bigl((29k-18)BF-2k(7k-4)LF\bigr).       \tag{1}
\]
The quartic at input \(h=x\) gives \(5BF=2kLF\). Substituting this into (1) yields
\[
 -\frac{k(k-1)(3k-1)}{450}LF.                            \tag{2}
\]
For every integer \(k\ge2\), the coefficient in (2) is nonzero. If the seven-term sum vanishes, then \(LF=0\). Since
\[
 \langle x,LF\rangle=\langle C(x)(x,x),F\rangle=\|F\|^2,
\]
we obtain \(F=0\) at every base point.

The fixed-base coefficient argument in `HomogeneousDegree.md` now applies. For any positive degree \(k\), a homogeneous quartic solution with \(C(x)(x,x)=0\) is zero. Its two decisive coefficients are \(-4(k+6)L^2u\) and \(-2(k+5)C(x)(u,C(x)(u,u))\).

## Apply the calculation to the first nonzero Taylor term

Translate \(p\) to zero. If some derivative is nonzero, let \(k\ge1\) be its smallest order and let \(C_k\) be the nonzero homogeneous Taylor component of that degree.

For \(t>0\) define the rescaled field on its expanding domain by
\[
 C_t(y)=t^{-k}C(p+ty).
\]
Finite-order Taylor expansion gives \(C_t\to C_k\) in \(C^3\) on compact subsets. For \(k\ge3\), this follows by applying Taylor expansion to the first three derivatives. At \(k=2\), the third derivative is
\[
 D^3C_t(y)=t\,D^3C(p+ty)\longrightarrow0=D^3C_k(y)
\]
uniformly on compact sets by local boundedness.

The rescaled quartic is \(Q_{C_t}(DC_t)=0\) exactly, after dividing by \(t^{2k-1}\). Passing to the limit gives the homogeneous quartic for \(C_k\). If \(k=1\), the linear-field theorem already gives \(C_k=0\), a contradiction.

Suppose \(k\ge2\). Write \(\mathcal L\) for the seven derivative terms and \(\mathcal A\) for the twenty \(C^3DC\) terms including their common factor \(1/180\). The sixth equation rescales exactly to
\[
 \mathcal L(C_t)+t^{2k+2}\mathcal A(C_t)=0.
\]
Each term of \(\mathcal L\) contains two field factors with three total derivatives, so its original scale is \(t^{2k-3}\). Each term of \(\mathcal A\) has four field factors with one total derivative, so its original scale is \(t^{4k-1}\).

The \(C^3\) convergence makes \(\mathcal A(C_t)\) bounded on compact sets. Passing to the limit therefore gives \(\mathcal L(C_k)=0\).

For \(k=2\), formula (1) gives \((BF-LF)/9\), and the quartic reduces this to \(-LF/45\). For every \(k\ge2\), equations (1) and (2) give \(C_k(x)(x,x)=0\). The homogeneous quartic argument then gives \(C_k=0\), a contradiction. Therefore every Taylor coefficient of \(C\) at \(p\) vanishes.

This rescaling argument was independently checked in all three W100 research lanes, including the \(k=2\) third-derivative limit and the \(k=3\) constant third-derivative limit.

## The analytic consequence

If \(C\) is real analytic, the vanishing Taylor series implies \(C=0\) on a neighborhood of \(p\). The real-analytic identity principle, applied to the finitely many tensor components on the connected domain, gives \(C=0\) throughout.

For smooth fields the established conclusion is infinite-order vanishing at every zero value.

## Provenance and verification

The fourth and sixth jet formulas come from JD Jones's Euclidean midpoint-rigidity development, donor commit `4929a3c843e8b8c2905581575d9d5644694e0c79`. [JD Jones’s source](https://github.com/JD-Jones-ASES/EuclideanMidpointRigidity/tree/4929a3c843e8b8c2905581575d9d5644694e0c79) The lower-order specialization above was independently expanded in the parent and fleet W100 lanes. Its seven rational coefficients, common denominator 360, and substitution of the quartic were checked exactly. The dimension-independent proof is displayed above. Lean verification of this flatness theorem remains pending.
