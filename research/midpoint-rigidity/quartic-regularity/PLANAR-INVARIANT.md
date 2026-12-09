# A scalar tangency obstruction on the singular planar cubics

Let $C$ be a continuously differentiable symmetric cubic field on a connected open subset of the Euclidean plane. Assume its quartic obstruction vanishes in every test direction. Use the coordinates and the order of the eight derivative components from the [planar classification](PLANAR.md). JD Jones proved the midpoint-to-quartic implication.

Write $T(C)$ for the trace vector obtained by contracting two cubic slots against the Euclidean metric. In a fixed oriented orthonormal frame let $S$ denote counterclockwise rotation through a right angle. For $(a,b,c,d)=(C_{111},C_{112},C_{122},C_{222})$, set $u=a+c$ and $v=b+d$. The quartic polynomial

$$
G(C)=C(ST(C),ST(C),ST(C))=-av^3+3bv^2u-3cvu^2+du^3
$$

vanishes on every cubic whose symbol has deficient rank. The trace-free minor excludes a nonzero trace-free cubic of deficient rank. Rotate the nonzero trace to the first coordinate and rescale it to unit length. The normalized cubic is $(1-x,y,x,-y)$, where the first minor combination gives $y=0$. On this slice $T=(1,0)$ and $G=d=-y$. Also $G(0)=0$.

The normalization preserves this zero set. For an orthogonal map $O$, use $(O\cdot C)(h,k,l)=C(O^{-1}h,O^{-1}k,O^{-1}l)$. Metric contraction gives $T(\lambda O\cdot C)=\lambda OT(C)$, and $SO=(\det O)OS$. Consequently

$$
G(\lambda O\cdot C)=\lambda^4(\det O)G(C).
$$

For a field, change the spatial derivative slot and the cubic slots in the same fixed orthonormal coordinates. The rotation and scale used to normalize the value at a chosen point stay fixed while taking derivatives there.

If some field value has full symbol rank, the quartic equation gives zero derivative on the inverse image of the open full-rank set. The [regular-value fiber argument](README.md) gives constancy. Otherwise all field values have deficient rank, so $G(C)=0$ throughout the domain. At any chosen point with nonzero cubic, the second minor combination gives $x(x-1)=0$ in the normalized frame. The possibilities are $Q=(1,0,0,0)$ and $R=(0,0,1,0)$.

At either value $u=1$, $v=0$, and $b=d=0$. For a cubic variation $h=(h_a,h_b,h_c,h_d)$,

$$
dG_C(h)=h_d-3c(h_b+h_d).
$$

At $Q$ the second spatial part of the symbol null generator is $(0,0,0,1)$, giving $1$. At $R$ it is $(0,-1,0,8)$, giving $8-3(-1+8)=-13$. Along the corresponding affine lines the polynomials in the increment $t$ are $t-t^3$ and $-13t-147t^3$.

The null generator spans the kernel at each value. For a direct check of rank seven, zero-based rows $(0,1,2,3,5,6,7)$ and columns $(0,1,2,3,4,5,6)$ at $Q$ give determinant $1680$. Rows $(1,2,3,4,5,8,9)$ and columns $(0,1,3,4,5,6,7)$ at $R$ give determinant $10880$. The nonzero null generators give rank at most seven.

The actual spatial jet is a scalar multiple of the null generator. Differentiating $G(C)=0$ in the second normalized spatial direction gives either $\lambda=0$ or $-13\lambda=0$ for this multiple. Thus the entire derivative vanishes at each point with $C\ne0$. If the field takes a nonzero value, its derivative vanishes throughout the inverse image of the open set of nonzero cubics. The regular-value fiber argument gives constancy on the connected domain. A field taking only the zero value is constant as well.

The [Lean calculation](PlanarInvariant.lean) certifies the two integer directional coefficients by first-order polynomial multiplication. The minor classification, rank arguments, differentiation of a real field, and the connectedness argument appear above and in the linked planar proof.
