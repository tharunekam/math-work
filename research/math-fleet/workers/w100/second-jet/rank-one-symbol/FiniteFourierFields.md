# Every finite real Fourier field in dimension three satisfying the quartic is constant

Let \(E\) be a finite-dimensional real Euclidean space and \(C(x)=\sum_{k\in S}e^{i k\cdot x}B_k\) a finite real Fourier sum of symmetric cubic tensors, with \(B_{-k}=\overline{B_k}\). The frequencies may be arbitrary real covectors. Suppose that JD Jones's fourth midpoint equation \(Q_C(DC)=0\) holds on a nonempty open set.

**Theorem.** For \(\dim E\le3\), the field is constant. The dimension-four case is also constant by the [binary normal classification](FiniteFourierDimensionFour.md) below. In dimensions five through seven there are strong restrictions on any potential example. Every exposed coefficient has totally isotropic complex image orthogonal to the entire real frequency span. The [binary normal theorem](BinaryNormalCubic.md) excludes frequency codimension two in every dimension under that vertex condition. The necessary conditions derived here in dimension four supply the two-plane reduction used in that classification.

The coefficient argument is a W100 addition. The W403 worker independently reviewed the mixed coefficients, the cubic symmetry step and the selection of adjacent occupied frequencies. No sixth-order identity is needed here.

## Extremal coefficients

Analytic continuation and independence of finitely many distinct real frequencies let us compare the coefficients of the quartic identity. At an exposed vertex \(k\ne0\) of the convex hull of the frequency support, the coefficient of \(2k\) yields \(Q_{B_k}(k\otimes B_k)=0\), after cancelling \(i\). The complex self-symbol calculation in *CharacterFields.md* proves
\[
 B_k(k,\cdot)=0,\qquad B_k(v,B_k(v,v))=0 .
\]
In dimension three this restricts the nonzero coefficient to a null cube \(B_k=a^3\) on the complexified plane \(k^\perp\), with \(a\cdot a=a\cdot k=0\). Indeed its trace vanishes and hence the binary cubic is harmonic. Writing it as a sum of the two cubes of \(x+iy,x-iy\), the zero squared gradient forces one coefficient to vanish. A scalar can be absorbed into \(a\). In dimensions at most two even this nonzero cube is impossible.

For a support of dimension at least two, take an edge of its convex hull, an endpoint \(k\) and the closest other occupied point \(l\) on the edge. Central symmetry puts the origin in the relative interior. The edge lies in a supporting hyperplane of positive height and thus \(k,l\) are not collinear. Any pair of frequencies with sum \(k+l\) must lie on that edge, by its exposing functional. Distance from \(k\) along the edge then shows the two ordered pairs are \((k,l),(l,k)\). This remains valid with interior frequencies on the edge.

## The mixed coefficient in dimension three

Put \(D=B_l\), \(\theta=k,\eta=l\), and \(A(v)=a\cdot v\). Let \(S(v)=D(a,v,v)\) and \(G(v)=D(v,v)\). The real and imaginary parts of \(a\) span the real plane \(k^\perp\), since they are orthogonal of equal positive length. As \(l\) is not parallel to \(k\), \(\eta(a)\ne0\).

Substituting the pure cube into \(Q_{B_k}(\eta\otimes D)+Q_D(\theta\otimes B_k)=0\) and cancelling the common scalar factor \(A\) gives
\[
 2(\eta-2\theta)(v)S(v)a +5\eta(a)A(v)G(v)
 +2(\theta-2\eta)(v)A(v)D(v,a)+5D(k,v,v)A(v)a=0 .
\]
The real nonzero covector \(\eta-2\theta\) cannot be proportional to the nonreal null covector \(a\). Restriction to \(A=0\) therefore gives \(S=A L\) for a linear form \(L\). Use the same symbol for its representing vector. Polarization yields \(2D(v,a)=A(v)L+L(v)a\). Substitution and a second cancellation of \(A\) give
\[
 5\eta(a)G(v)+(\theta-2\eta)(v)A(v)L+
       [5D(k,v,v)-3\theta(v)L(v)]a=0 .
\]
Pairing with \(a\) and cancelling \(A\) gives \(5\eta(a)L+(a\cdot L)(\theta-2\eta)=0\). Evaluation on \(a\) gives \(3\eta(a)(a\cdot L)=0\), and hence \(L=0\). Thus \(G(v)\) lies on the line of \(a\). Total trilinear symmetry places \(D\) on that line in every slot, so \(D=s a^3\). This gives \(D(k,v,v)=0\), and the preceding vector identity forces \(D=0\). This contradicts the fact that \(l\) is occupied.

The frequency support must therefore lie on a line. Then \(DC\) has rank at most one everywhere. The real symbol and constant-rank-stratum argument of *RankOneSymbol.md* proves that a connected quartic field with that derivative rank is constant. This completes the dimension-three theorem.

## General two-step extremal coefficients

For a complex cubic \(B=B_k\) write \(W=\operatorname{span}_{\mathbb C} B(E_{\mathbb C},E_{\mathbb C})\). Total symmetry gives \(\operatorname{rad}B=W^\perp\). Suppose \(W\) is totally isotropic. Then \(W\subset\operatorname{rad}B\) and \(W\) contains no nonzero real vector. We show that every adjacent frequency \(l\), in the sense used above, annihilates \(W\).

Suppose instead \(\eta|_W\ne0\). The real covector \(m=2\eta-\theta\) is nonzero and lies outside \(W\). With \(F=B(v,v)\), the scalar polynomial \(\eta(F)\) is nonzero, since the values \(B(v,v)\) span \(W\). It depends only on the linear coordinates in \(W\), so it remains nonzero modulo \(m(v)\). The equation at \(k+l\), reduced modulo the vector space \(W\), is
\[
 2m(v)D(v,F)=5\eta(F)G(v)\pmod W .
\]
Thus \(G(v)=m(v)L(v)\pmod W\) for a linear map \(L:E_{\mathbb C}\to E_{\mathbb C}/W\). Polarizing and using \(m(F)=2\eta(F)\) gives \(m(v)L(F)=3\eta(F)L(v)\). Reduce this once more on \(m=0\): \(L=m\,b\) for a constant vector class \(b\). Substitution then gives \(2\eta(F)b=3\eta(F)b\), hence \(b=0\). So \(D\) takes values in \(W\). By symmetry both \(B\) and \(D\) vanish when an input lies in \(W^\perp\), which contains \(W\). Since \(\theta|_W=0\), the full mixed equation reduces to \(5\eta(F)G=0\), contradicting \(D\ne0\).

It follows that \(W\) annihilates \(k\) and the directions of all incident edges of the support polytope. Those directions span its affine direction space, which is the real frequency span by central symmetry. In particular \(W\) is in the complexification of the common orthogonal complement of all frequencies.

## Low-dimensional null algebras

For a nondegenerate symmetric bilinear form over \(\mathbb C\), the smallest dimension of a commutative metrized algebra satisfying \(x(x^2)=0\) but having a nonzero product of three elements is seven. Here “metrized” means \(\langle xy,z\rangle=\langle x,yz\rangle\); no associativity is assumed.

Write \(L_xy=xy\). Polarization gives \(L_{x^2}=-2L_x^2\) and \(L_x^3=0\), as in *CharacterFields.md*. If some triple product is nonzero then some \(L_x^2\ne0\), by polarization of \(L_{x^2}\). As \(L_x^2\) is self-adjoint, there is \(y\) with \(h=\langle xy,xy\rangle\ne0\). Set
\[
 a=x^2,\quad b=y^2,\quad c=xy,\quad t=xc,\quad s=yc,\quad d=ab .
\]
The polarized identities give \(xb=-2s,\ ya=-2t,\ xt=ys=0,\ xs=yt=d/4,\ c^2=-d/2,\ ac=bc=0\). For instance \(ab=-2x(xb)=4xs\), and \(c^2=-x(yc)-y(xc)\) follows from the full polarization.

The Gram form on \(D=\operatorname{span}(a,b,c)\) has only \(\langle a,b\rangle=-2h,\ \langle c,c\rangle=h\) and their transposes nonzero. Thus \(D\) is nondegenerate of dimension three. Also \(d\) is perpendicular to \(x,y,c\), by moving \(a\) or \(b\) onto that argument. Consequently
\[
 t,s\in D^\perp,\qquad
 \langle t,t\rangle=\langle s,s\rangle=\langle t,s\rangle=0,\qquad
 \langle t,y\rangle=\langle s,x\rangle=h,\quad
 \langle t,x\rangle=\langle s,y\rangle=0.
\]
For example \(\langle t,b\rangle=-2\langle c,s\rangle=\langle d,y\rangle\) and \(\langle t,s\rangle=\langle c,d\rangle/4\). The projections of \(x,y\) to \(D^\perp\) therefore pair nondegenerately with the totally isotropic plane spanned by \(s,t\), giving \(\dim D^\perp\ge4\).

Equality is attained on the seven vectors \(x,y,a,b,c,t,s\). Take the products \(x^2=a,\ y^2=b,\ xy=c,\ xc=t,\ yc=s,\ xb=-2s,\ ya=-2t\), their symmetric counterparts and zero elsewhere. Set the symmetric form by \(\langle a,b\rangle=-2,\ \langle c,c\rangle=\langle x,s\rangle=\langle y,t\rangle=1\), with all other entries zero. The table has nondegenerate invariant form, satisfies the polarized identity on every basis triple, and \(x(xy)=t\ne0\). This proves sharpness of the algebraic bound. It supplies no Fourier field counterexample.

For a Fourier vertex, the real frequency \(k\ne0\) is perpendicular to the image and lies in the radical. The nondegenerate space \(k^\perp_{\mathbb C}\) thus carries the entire product. If its dimension is at most six, the argument proves \(L_x^2=0\) for every \(x\), hence every product lies in the radical. The vertex image is totally isotropic.

[Exact seven-dimensional multiplication and Gram replay](verify-null-algebra.mjs)

For ambient dimensions four through seven there must be room for a nonzero isotropic line in the complexification of the common frequency orthogonal complement, so the frequency span has codimension at least two. A one-dimensional span already forces a constant field. In dimension four only a two-dimensional frequency span could remain, and its normal two-plane contains only one-dimensional totally isotropic subspaces. This proves the stated necessary restrictions.

## A transport constraint in the common frequency complement

Write \(U=\operatorname{span}_{\mathbb R} S\) and \(N=U^\perp\). Suppose that the quadratic vector map \(n\mapsto B_k(n,n)\) on \(N\) is nonzero for each exposed vertex \(k\). This holds in particular in dimensions four through seven after the preceding extremal-image result. Then on the whole domain
\[
 C(x)(u,n,n')=0 \qquad(u\in U,\ n,n'\in N).
\]
To prove it, fix \(n\in N\) and put \(f_n(x)=C(x)(n,n)\), \(u_n=P_U f_n\). Every derivative in \(N\) is zero, since the field depends only on the frequency coordinates in \(U\). Inserting \(v=n\) in the fourth equation leaves \(D f_n[u_n]=0\), which also implies \(D u_n[u_n]=0\). On a local integral curve of \(u_n\) its value is therefore frozen, so \(f_n(x+t u_n(x))\) is constant for a real interval of \(t\).

Here is the Fourier transport observation used at this point. Let \(f=\sum b_k e^{ik\cdot x}\) be any finite Fourier sum, and suppose \(f(x+t u(x))=f(x)\) on such intervals for a real-analytic vector field \(u\) on a connected open set. Put \(H=\operatorname{span}_{\mathbb R}\{u(x)\}\), and partition frequencies by their restrictions to \(H\). For a nonzero restriction, its evaluation on \(u(x)\) is a nonidentically-zero analytic function. The same holds for the difference of any two distinct restrictions. On a nonempty open set every such value and difference is therefore nonzero. At each point of this set the distinct restriction classes have distinct frequencies along the line \(x+t u(x)\). One-variable Fourier independence forces every class of nonzero frequency to satisfy \(\sum_{k\ \mathrm{in\ class}}b_k e^{ik\cdot x}=0\). As this holds on an open set, independence in \(x\) forces all its individual coefficients to be zero. Thus \(u(x)\) annihilates every frequency of \(f\).

For a dense open set of real \(n\in N\), all vertex coefficients of \(f_n\) are nonzero by the assumption on their quadratic restrictions. Their span is \(U\), so \(u_n=0\) by the observation. Polynomial dependence on \(n\) and polarization give the displayed identity for every \(n,n'\in N\). In particular the common frequency complement is a subalgebra of each pointwise cubic.

In the remaining dimension-four configuration, both \(N\) and \(U\) are planes. The induced normal cubic cannot be harmonic everywhere. To verify this, let \(F=C|_{N^3}\), write \(D_u=\partial_u F\), and let \(T_n:U\to U\) be the self-adjoint map \(u\mapsto C(n,u)\). These products lie in \(U\) by the identity above. Pair the coefficient of \(t^1\) at \(v=n+t u\) with \(N\). Using \(J_n=0\) gives
\[
 F(n,D_u(n,n))+5D_{T_n u}(n,n)-2D_u(n,F(n,n))=0.
\]
If the normal cubic is harmonic, take a complex null basis \(a,b\) of \(N_{\mathbb C}\) normalized by \(a\cdot b=1,\ b=\overline a\). Then \(F(a,a)=A b,\ F(b,b)=\overline A a,\ F(a,b)=0\). Substitute \(n=a+s b\). In the output \(a\) component the term with \(T_n\) has order at least two in \(s\). Its order-one equation is therefore \(\overline A\,\partial_u A-2A\,\partial_u\overline A=0\). Together with complex conjugation this gives \(\partial_u A=0\) wherever \(A\ne0\), and analyticity yields a constant normal cubic. But its vertex coefficients are nonzero. Thus a dimension-four candidate must have a normal binary cubic that is traceful somewhere, although its extreme-frequency coefficients are harmonic.

## Trigonometric polynomials with polynomial amplitudes

In dimensions at most three let \(C(x)=\sum_{k\in S} e^{ik\cdot x}P_k(x)\), where the coefficients are polynomial tensor fields with \(P_{-k}=\overline{P_k}\). Under the fourth equation alone the maximal degree of a polynomial amplitude is at most three. If both the fourth and sixth equations hold, \(C\) is constant.

Let \(M\) be the greatest amplitude degree and let \(P_{k,M}\) be the homogeneous component of that degree, allowing zero components. Distinct exponential frequencies are independent over polynomials on an open set. This follows by restriction to generic parallel lines and the linear independence of one-variable exponential polynomials (or by applying the operators \((d/dt-i k\cdot w)^{M+1}\) that kill the unwanted frequencies). In the quartic, comparing degree \(2M\) separately at every frequency gives, for each fixed real \(y\),
\[
 Q_{G_y(x)}(D_xG_y(x))=0,\qquad
 G_y(x)=\sum_k e^{ik\cdot x}P_{k,M}(y).
\]
Only the derivative of the character can enter at this degree, and derivatives of the polynomial prefactors have lower degree. The coefficients obey conjugation, hence \(G_y\) is a real finite Fourier sum. The ternary theorem makes it constant. Therefore every nonzero frequency has degree at most \(M-1\); the leading component of the zero frequency is a nonzero real ordinary homogeneous field \(P=P_{0,M}\).

If \(M>0\), compare zero frequency at degree \(2M-1\) in the quartic. Any pair of nonzero frequencies has total degree at most \(2M-2\). The surviving identity is \(Q_P(DP)=0\), so the homogeneous-degree theorem gives \(M\le3\). Under the sixth equation the twenty affine terms contain three value coefficients and one first derivative. Their highest possible degree is \(4M-1\). To attain this at zero frequency all three values must come from \(P\), and the derivative coefficient is then \(DP\). The seven higher-derivative terms have degree at most \(2M-1\), because every positive-order derivative of the whole field has degree at most \(M-1\). Consequently the homogeneous affine sixth form also vanishes on \(P,DP\). The leading-term proof in *PolynomialFields.md* excludes every nonzero homogeneous \(P\) of positive degree satisfying these two identities. Thus \(M=0\), where the finite Fourier theorem already gives constancy.

[Homogeneous degree calculation](../HomogeneousDegree.md) · [Twenty-term leading sixth calculation](../PolynomialFields.md)

The verifier expands the direct mixed equation and the reduced pure-cube equation separately on 3,500 inputs and basis columns over \(\mathbb F_{1009}\). The incompatible-edge maps have full ranks \(10,10,20,35\), including a rank-two totally isotropic example in dimension five. A parallel-frequency control has rank \(8/10\). These are coefficient controls accompanying the characteristic-zero proof. Its full Lean formalization is pending.

[Self-symbol and character equations](CharacterFields.md) · [Rank-one field classification](RankOneSymbol.md)
