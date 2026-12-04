# Three explicit alternative degree-two presentations

Each row gives a new integral binary quartic over the degree-15 pair field \(K\). The original residual matching covers are the three integral quartics in the parent directory. The new equations represent the same smooth projective curves. A nontrivial conic norm witness makes each change of presentation explicit.

| Original matching mask | Point on the Jacobian defining the pencil | Largest absolute integral-basis coefficient in the new quartic |
|---|---:|---:|
| 8404992 | \(H_2\) | 4,095,870 |
| 10649644 | \(H_5\) | 66,903,488 |
| 2277420 | \(H_2\) | 9,492,302,952 |

The \(H_i\) are the signed points in the adjacent field36-work halves certificate. The algebraic numbers in models.json are expressed as a denominator and 15 numerator coordinates in the PARI integral basis of the pair field. The four entries of the change in the degree-two parameter are row-major. The five new quartic coefficients are ordered by increasing degree.

Use the notation \(a,b,c,d,e,\lambda,\eta\) from the split-quadric pencil certificate. Set
\[
\beta=\lambda^2-4ae,\qquad
n=2b\lambda-4ad,\qquad
m=b^2-4a(c-\lambda).
\]
The exact identity \(n^2-4m\beta=16a\eta^2\) gives
\[
C=C_0+C_1\sqrt a=(n+4\eta\sqrt a)/(2\beta),\qquad
\beta N(l+Ck)=m k^2+nkl+\beta l^2 .
\]
The plane witness \((U,V,Z)\) in each row is nonzero and satisfies \(U^2-aV^2=\beta Z^2\), with \(Z\ne0\). This equation is checked using just arithmetic in \(K\). Relative class-group computations were used to discover the points. The proof uses their actual coordinates.

On the split quadric isolating the ratio of two equal norms gives the pencil of lines
\[
 J+2w\sqrt a
 =\frac{(r+s\sqrt a)^2 (U+V\sqrt a)(l+Ck)}
             {Z(r^2-a s^2)},\qquad
 J=2aj+bk+\lambda l.
\]
On the chart \(s=1\), put \(t=r\), \(D=t^2-a\), and \(R_0+R_1\sqrt a=(t+\sqrt a)^2(U+V\sqrt a)\). Then \(jl=k^2\) becomes
\[
 A l^2+Bkl+C'k^2=0,\qquad
 A=R_0-\lambda ZD,\quad B=R_0C_0+aR_1C_1-bZD,\quad C'=-2aZD.
\]
The quartic in this degree-two parameter is
\[
 v^2=h(t)=B^2-4AC'.
\]
Recover \(k=v-B,\ l=2C'\), obtain \(j,w\) from the split-quadric equation above, and recover the original affine parameter and ordinate as \(k/l,\ w/l\). Conversely the quotient
\[
 \zeta=\frac{Z(J+2w\sqrt a)}{(U+V\sqrt a)(l+Ck)}
       =\zeta_0+\zeta_1\sqrt a
\]
has norm one. On the generic point \(t=(\zeta_0+1)/\zeta_1\) and \(v=2C'k/l+B\). These mutually inverse formulas identify the two function fields. They induce an isomorphism of the smooth projective models.

The last parameter matrix \(M\) and ordinate scaling \(u\) in each row satisfy
\[
  g_{\mathrm{new}}(x,z)=u^2 h(M_{11}x+M_{12}z,M_{21}x+M_{22}z),
\]
where the right side uses the homogeneous quartic attached to \(h\). The verifier checks the identity exactly with \(\det M\ne0,\ u\ne0\), checks the exact generic inverse and forward maps, verifies all three original plane norm witnesses, and confirms integrality. Reproduce the result by running the Python verifier with --gp /path/to/gp in the existing PARI/GP 2.17.2 environment. The stdout should equal replay.json.

These presentations give new search coordinates for finding \(K\)-points of the genus-one curves. The computed plane norm witnesses lie on the containing smooth quadrics. The rank lower bound for the elliptic curve remains five.
