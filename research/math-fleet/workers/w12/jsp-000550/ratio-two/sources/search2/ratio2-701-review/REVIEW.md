# Ratio-two elliptic subgroup exhaustion at 701

For twist 4 the saturation of three explicit generators has six
points with rational direction \(t\), with values \(-2,-1/2,-16/5\).
For twist 7 the saturation of five explicit generators has ten such
points, with values \(2,1/2,-4,8/7,-10/13\). Neither saturation
contributes a disjoint length-five collision. This is unconditional
for the two stated subgroups. To apply it to all points on either
curve, one still needs a global rank upper bound of respectively
three or five, or another means of excluding points outside the
relevant saturation.

## Exact models, points and charts

Over the degree-15 pair field \(K\), the independent number-field
script reconstructs the monic sextic \(H(T)\) and checks \(H=QV\)
for the recorded quadratic and quartic factors. Write \(T=9t\).
For \(T_0=-18,18\) the script confirms \(\delta=Q(T_0)\),
\(z=T-T_0\), and
\[
 w^2=g(z)=V(T_0+z)/\delta=az^4+bz^3+cz^2+dz+q^2 .
\]
The given smooth elliptic curve is exactly
\[
 Y^2=X^3+cX^2+(bd-4q^2a)X+(q^2b^2+ad^2-4q^2ac).
\]
For \(z\ne0\) the map has
\[
 X=(2q(w+q)+dz)/z^2,\qquad
 Y=((X^2-4q^2a)z-dX-2q^2b)/(2q).
\]
It has generic rational inverse \(z=(2qY+dX+2q^2b)/(X^2-4q^2a)\).
Thus it induces an isomorphism of the smooth complete curves. The
checks below enumerate the projective quartic directly, so any
exceptional denominator of this generic inverse does not remove
points from consideration.

At \(z=0,w=q\) the map gives the elliptic origin. At \(z=0,w=-q\)
expansion gives the finite anchor
\(A=(X_A,(-dX_A-2q^2b)/(2q))\), \(X_A=d^2/(4q^2)-c\).
The involution \(w\mapsto-w\) on the quartic becomes \(P\mapsto A-P\).
Indeed the divisors of all fibers of the degree-two function \(T\)
are linearly equivalent to the base fiber \(O+A\). On the
listed controls we verified this again by exact elliptic addition
of the two explicitly mapped points. The first generator of each
subgroup is its anchor. All other listed generators satisfy the
given equation in \(K\) and map to the signed quartic controls
with the indicated rational directions. At infinity write
\(u=1/T,\ W=w/T^2\); the two geometric points have \(W^2=a\).
Neither curve has a \(K\)-rational infinity point, as verified by
exact number-field root extraction. We also test the infinity
chart in the projective local enumeration.

## Seven places, local logarithms and the finite sieve

There are seven simple linear residues of the degree-15 field
polynomial at \(p=701\), giving the seven embeddings in the
receipt. A global point with rational \(T\) has equal directions
under these seven embeddings, regardless of the other places.
All seven quartic and elliptic curves have good reduction. We
checked the elliptic discriminants and the units \(a,q\). A
repeated root in the quartic is also impossible by the discriminant
identity of its smooth Jacobian, or by the unit discriminant of
the original sextic at 701 and the unit scaling \(\delta\).
For each embedding its reduction group order \(N_i\) is prime to
\(p\), and we use
\(\ell_i(B)=\log([N_i]B)/(pN_i)\).

The independent checker lifts each defining root, counts all
elliptic reduction points and recomputes every logarithm with
elliptic chords modulo \(p^3\). For unit \(Y\), take \(d\) to be
the reduced order of \(B=(x,y)\). All additions until \((d-1)B\)
use unit denominators. On the last chord the reciprocal slope
\(s=(X((d-1)B)-x)/(Y((d-1)B)-y)\) lies in \(p\mathbb Z_p\).
The addition formulas give the parameter \(-X(dB)/Y(dB)\equiv
s\bmod p^3\). If \(y\equiv0\bmod p\), the reduced order is two
and the tangent formula gives \(s=2y/f'(x)\) instead. Exact
torsion giving \(dB=O\) has \(s=0\). Since \(d\mid N_i\),
the normalized logarithm is \(s/(pd)\bmod p^2\): the formal
logarithm starts \(z+O(z^3)\) on this model with \(a_1=a_3=0\).
Integration loses at most \(v_p(k)\) at degree \(k\ge3\), which
preserves the indicated precision.

For \(\omega=dX/(2Y)\), substitution and differentiation of the
displayed map using \(w^2=g(z)\) give \(dT/\omega=-2w\). For
translation by an element with formal logarithm \(v\in p\mathbb Z_p\)
one obtains
\[
 T(B+v)=T(B)-2w(B)v+g'(z(B))v^2+O(p^3).
\]
At infinity use \(u\); its linear coefficient is \(2W\) and its
quadratic coefficient is \(b-4aT_0\), obtained from the linear
term of \(u^4g(1/u-T_0)\). The smooth integral local parameter can
be substituted for \(v\) through degree two since they agree
modulo \(p^3\). At a finite branch point, we Hensel lift its simple
quartic root and use \(w=0\). The normalized logarithm at such a
branch also satisfies \(2\ell_i(B)=\ell_i(A)\bmod p^2\).

The checker ranges over all \(p+1\) residues of the projective
target and every square root in each surviving residue in all
seven embeddings. It regenerates the signed ordinates, coefficients
and base logarithms for all cells, then uses an independent
seven-equation intersection. If \(L_i\) is the row of the global
generator logarithms and \(\mu_i\) the base logarithm, the
scaled direction digit at coefficient vector \(m\) is
\(c_i+d_i(L_im-\mu_i)+p e_i(L_im-\mu_i)^2\bmod p^2\).
Subtracting the first row from all other rows eliminates the common
direction digit. Complete elimination modulo \(p\) gives all first
coefficients. For each, divisibility of the six differences by \(p\)
allows solving the linear equations for the next coefficients.
No residue tuple was skipped and no rank-deficient consistent
tuple was assumed impossible.

| Twist | Local Taylor rows | Projective directions | Residue tuples | First coefficients | Candidates through \(701^3\) |
|---:|---:|---:|---:|---:|---:|
| 4 | 664 | 48 | 5,904 | 24 | 6 |
| 7 | 644 | 46 | 5,888 | 20 | 10 |

Every survivor matches both the exact signed quartic ordinate of a
known point and its entire coefficient vector. These are \(O,A\)
and the pairs \(G_j,A-G_j\) for the remaining generators. The
independent receipt lists a nonzero maximal minor for every survivor.

## Why this proves the full saturations

An element of a saturation has one common rational coefficient
vector at all seven embeddings by applying the logarithm to the
integer multiple in the generating subgroup. The matrices of
generator logarithms have unit minors \(325\bmod701\) and
\(29\bmod701\), proving integrality of the respective three or five
coefficients in \(\mathbb Z_{701}\), even if the multiple was
divisible by 701. The same nonzero minors certify independence of
the named generators.

Compare an admitted point with the known point in its signed
residue tuple. Their coefficient difference \(a\) is zero modulo
\(p\). If it is nonzero, put \(h=\min_jv_p(a_j)\). Each local
difference lies in the formal group at depth at least \(h+1\);
the normalized leading direction differences give the same six
row-difference equations on \(a/p^h\bmod p\). The verified
maximal minor at that tuple forces this vector to vanish, a
contradiction. If \(a=0\), zero formal logarithm and equal
reduction imply equality. This includes torsion translates and
all finite-index cosets in each saturation.

For positive disjoint centers the required range is
\(1<t<2^{1/5}\). Among the control directions only \(t=8/7\)
lies there. At centers \(7g,8g\) the exact product difference is
\[
 F(8g)-2F(7g)=-6g(g-1)(g+1)(141g^2-4).
\]
The only positive integer scale is \(g=1\); the two intervals then
overlap.

## Replay

Run from this directory with the published relative lane layout.

    python3 verify.py --gp /path/to/gp | cmp - verify.json

The exact algebraic checks use PARI/GP 2.17.2 in number-field
mode. The chord, chart, and matrix verifications use the Python
standard library. File hashes record the precise source inputs.
