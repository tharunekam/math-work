# A binary normal cubic in any number of frequency variables

Let a Euclidean space be split orthogonally as \(U\oplus N\), with \(\dim N=2\). Suppose a real smooth symmetric cubic field is independent of the normal variables, satisfies \(C(U,N,N)=0\), and obeys the fourth midpoint identity. Write \(F=C|_{N^3}\). Wherever \(dF\) has locally constant rank at least two, a nonempty smaller open set has a fixed orthonormal frame in which \(F=\lambda e^3+\mu n^3\). In particular rank three and rank four are impossible on any open set.

For a finite real Fourier solution whose real frequency span is \(U\), suppose every nonzero vertex coefficient has totally isotropic image orthogonal to \(U\). The extremal transport argument gives \(C(U,N,N)=0\); each vertex coefficient is a pure complex null cube in \(N\). The edge argument of the dimension-four proof gives \(\operatorname{rank}dF\ge2\) somewhere, and a fixed real frame for the normal cubic on any open set is incompatible with the null-cube vertex coefficients. Therefore no such nonconstant Fourier solution exists, in any dimension. In dimensions at most seven the algebra bound proved in the earlier paper makes the vertex hypothesis automatic whenever the frequency span has codimension two. A nonconstant finite Fourier quartic field in dimensions five through seven would require frequency codimension at least three. The original result in dimensions at most four remains full constancy.

The proof extends the rank-two binary calculation. The self-adjoint maps \(T_n\), the four gradient columns \(G\), and the two \(4\times4\) coefficient matrices \(M,Q\) obey exactly the equations derived in that calculation, regardless of the number of frequency variables. If \(B\) vanishes on an open set, the harmonic calculation makes \(F\) constant there. We therefore work where \(B\ne0\) and normalize to \(B=D=1\) at the particular point under consideration, always differentiating in fixed coordinates.

[Binary coefficient matrices, rank-two calculation and fixed-axis conclusion](FiniteFourierDimensionFour.md) · [Exact coefficient and elimination verifier](verify-binary-normal.mjs) · [Vertex and transport arguments](FiniteFourierFields.md)

## Three independent derivatives

If \(G\) has rank three, its one-dimensional kernel is invariant under \(M,Q\). The commutator kills this line. In normalized coordinates its determinant is
\[
 \det[M,Q]=-1215(AE-1)^2 k,\qquad
 k=729(AE)^2-594AE-64(A+E)-7 .
\]
The branch \(AE=1\) is the orthogonally decomposable case. Its fixed-axis proof uses self-adjointness of \(T_n\) and applies with arbitrary \(\dim U\). This already bounds \(dF\) by rank two there.

On an open subset of the second branch the unnormalized polynomial
\[
 K=729(AE)^2-594(AE)(BD)-64(AD^3+B^3E)-7(BD)^2
\]
vanishes. Its gradient \(w\) in the four coefficient variables lies in \(\ker G\). Hence \(w,Mw,Qw\) are collinear, including the case \(w=0\). In the normalization, \(w\) has entries
\[
 (1458AE-594)E-64,\quad -594AE-192E-14,\quad
 -594AE-192A-14,\quad (1458AE-594)A-64 .
\]
Take \(u=(AE-1)/8\). The polynomial \(k=0\) gives \(A+E=2+108u+729u^2,\ AE=1+8u\). For each of the 18 two-row minors of the four-by-three matrix, reduce to \(p(u)+q(u)A\) and take its quadratic norm as in the rank-two argument. Their exact primitive gcd equals
\[
 u(81u+10)^4 .
\]
Consequently \(A=E=1\) or \(A=E=-1/9\). The latter is one of the two fixed trace shapes shown in the preceding paper to force \(dF=0\). The former is the orthogonally decomposable case. A finite union of closed conditions covering an open set contains a condition with nonempty interior, so rank three is impossible on an open set.

## Four independent derivatives

Assume \(G\) has full rank four and \(F\ne0\). Use real orthonormal coordinates in \(N\), and choose a unit vector \(e\) maximizing the scalar cubic on the circle. A positive constant rescaling gives \(F_{111}=1\), and stationarity gives \(F_{112}=0\). Write \(F_{122}=\mu,\ F_{222}=\delta\). The second derivative test gives \(\mu\le1/2\). Average the values at \(e/2\pm\sqrt3\,n/2\). This gives \((1+9\mu)/8\ge-1\), hence \(-1\le\mu\le1/2\).

In the real gradient-column basis \(111,112,122,222\), the two scaled coefficient maps are
\[
 M_1=\begin{pmatrix}
 3&0&-4\mu&0\\
 0&6-3\mu&-4\delta&-12\mu\\
 0&0&5+2\mu&-12\delta\\
 0&0&0&15\mu
 \end{pmatrix},\qquad
 M_2=\begin{pmatrix}
 0&5\mu&0&0\\
 -12+15\mu&5\delta&6\mu&0\\
 0&-4+2\mu&6\delta&3\mu\\
 0&0&-3\mu&3\delta
 \end{pmatrix}.
\]
The certificate independently expands the four cubic monomials and both output components in the real frame as well as in the complex null frame. The identities \(GM_i=15T_iG\) show both maps are self-adjoint for the positive definite real Gram matrix \(H=G^tG\).

Index \(H\) from zero. The first two columns of \(M_1\) have distinct eigenvalues, hence \(H_{01}=0\). Its third column tested against the first gives
\((1+\mu)H_{02}=2\mu H_{00}\). This already excludes \(\mu=-1\). Self-adjointness of \(M_2\) on the first two columns now gives
\[
 \frac{H_{11}}{H_{00}}=
 \frac{\mu(3\mu-1)}{(1+\mu)(5\mu-4)} .
\]
Positivity forces \(0<\mu<1/3\).

For two self-adjoint real operators on a four-dimensional inner product space, \(q(X,Y)=4\operatorname{tr}(XY)-\operatorname{tr}(X)\operatorname{tr}(Y)\) is the positive semidefinite Gram form of their traceless parts, up to a positive factor. Thus the determinant of their \(2\times2\) matrix of \(q\)-pairings is nonnegative. For the displayed operators put \(a=q(M_1,M_1)=756\mu^2-456\mu+84\). The distinct first two eigenvalues give \(a>0\); this also follows directly from the quadratic. The exact determinant is
\[
 a\,48\mu(13\mu-14)+
 \delta^2[56448\mu(\mu-1)-4608] .
\]
It is strictly negative throughout \(0<\mu<1/3\). This contradiction excludes full rank. If \(F=0\) at a point of putative rank four, a nearby nonzero point retains rank four by openness. This exhausts all differential ranks and proves the assertion.

These are written characteristic-zero arguments with executable integer certificates. Their Lean formalization is pending.
