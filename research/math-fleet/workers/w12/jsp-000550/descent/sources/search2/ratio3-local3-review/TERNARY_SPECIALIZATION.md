# The complete 2-primary specialization at 3 for coefficient three

On \(C: Z^2=D(t)=9t^6+48t^5-150t^3+48t+81\), let \(O_\pm\) be the points with \(Z/t^3=\pm3\) at infinity. Define \(G_i=[P_i-O_+]\) for \(P_i=(-1,12),(1,6),(-2,15)\) in that order, and \(G_4=[O_--O_+]\). These are the signed generators used for the good-prime sieve. For the local Jacobian at three the entire maximal 2-primary quotient is
\[
 J(\mathbb Q_3)^{(2)}=\mathbb Z/4\mathbb Z\oplus\mathbb Z/4\mathbb Z,
 \qquad (G_1,G_2,G_3,G_4)\mapsto ((1,0),(0,1),(0,1),(0,0))
\]
with suitable coordinates. Every possible coefficient-three LCM collision gives \([P-O_+]\) mapping to zero there. Its generator coefficients must satisfy
\[
 m_1=0,\quad m_2+m_3=0\pmod4 .
\]
The argument verifies the ternary specialization proposed by the coefficient-three cover producer. The 2-primary group computation additionally shows that taking further powers of two at this one local place cannot strengthen this condition.

## Regular model and components

Over \(L=\mathbb Q_3(\pi)\), \(\pi^2=3\), put \(Y=Z/\pi\). Then \(Y^2=F(t)=D(t)/3\), whose reduction is \(Y^2=t(t^2-1)^2\). The normalization of the reduced curve is rational, with coordinate \(w=Y/(t^2-1)\) satisfying \(w^2=t\). The only singularities of the original special fiber are its two nodes at \(r=\pm1\). In the infinity chart \(s=1/t, U=Y/t^3\), the right side \(s^6 F(1/s)\) has constant term 3 and linear coefficient 16, so \((s,U)=(0,0)\) is the unique smooth point at infinity after reduction. Both rational infinity sections specialize there.

At each node the constant \(F(r)/3\) is a unit congruent to one, \(F'(r)=-36\), and the coefficient of \((t-r)^2\) is \(r\bmod3\). In the surface coordinates \((t-r,Y,\pi)\), the initial quadratic cone is therefore \(Y^2=r(t-r)^2+\pi^2\) over the residue field, with nondegenerate quadratic form. Its blowup at the vertex has a smooth exceptional conic. In the \(\pi\) chart the conic has coordinates \(u=(t-r)/\pi,v=Y/\pi=Z/3\) and equation \(v^2=1+ru^2\). Its two attachments to the strict-transform normalization are the distinct geometric points at infinity with tangent slopes \(\pm\sqrt r\). The blown-up surface is regular: smoothness of the projective tangent cone gives regularity along the exceptional curve, and the two branches of its intersection with the strict-transform special fiber are transverse since the tangent directions differ. The multiplicity of each of these three special-fiber components is one.

Over the algebraic residue field the dual graph thus consists of a central normalization vertex and two exceptional vertices, each joined to the central vertex by two parallel edges. Its reduced Laplacian with the central vertex removed is \(\operatorname{diag}(2,2)\). Raynaud's description of the Jacobian component group gives \((\mathbb Z/2)^2\). A difference between a section on an exceptional component and a section on the main component gives the corresponding coordinate vector. The identity component is the generalized Jacobian of this reduced curve. All normalized components are rational, so multidegree-zero bundles are specified by their two gluing ratios around these cycles. Both descriptions may be checked after residue-field extension, which handles the two conjugate attachments over \(r=-1\). [Amini, Baker, Brugallé and Rabinoff, Theorem 8.2](https://omid.amini.perso.math.cnrs.fr/Publications/hmmcI.pdf) · [Dokchitser et al., *Arithmetic of hyperelliptic curves over local fields*](https://link.springer.com/article/10.1007/s00208-021-02319-y)

## The four specialized divisors

The reductions of \(P_1,P_2,P_3\) in the exceptional conic charts \((r,u,v)\) are \((-1,0,1),(1,0,-1),(1,0,-1)\). Therefore \(G_1,G_2\) have independent component vectors. The classes \(G_3-G_2\) and \(G_4\) reduce to the identity because the corresponding sections meet exactly the same smooth point on the special fiber.

Write \(P_i'\) for the hyperelliptic conjugate of \(P_i\). The fiber relation gives \(2G_i=[P_i-P_i']+G_4\). The reduction of the first difference has multidegree zero. On its own exceptional conic, use the parameter \(s=v+\sqrt r\,u\); its reciprocal is \(v-\sqrt r\,u\). The two attachments are \(s=0,\infty\). If \(P_i\) has residue \(v_0\), then the difference of the two conjugate points is the divisor of \((s-v_0)/(s+v_0)\). This function takes values \(-1,1\) at the attachments, giving gluing ratio \(-1\) on its own cycle and 1 on the other. Taking the inverse ratio gives the same order-two class. Thus the reductions of \(2G_1,2G_2\) are independent nonzero order-two torus classes. Each of \(G_1,G_2\) has order four in the specialization and together they generate \((\mathbb Z/4)^2\).

The kernel of reduction on \(J(L)\) is pro-3 by smoothness of its Néron model. Its intersection with \(J(\mathbb Q_3)\) is a closed pro-3 group, so the 2-primary quotient of \(J(\mathbb Q_3)\) embeds in the 2-primary part of its reduction over \(L\). Equivalently, unique division by every power of two on this formal kernel is Galois compatible. The two exceptional component coordinates give independent characters of \(J(\mathbb Q_3)/2J(\mathbb Q_3)\) on \(G_1,G_2\). Meanwhile the local sextic factor degrees are 1, 1, 2, 2, as independently verified by the global descent packet. The branch-root-pair formula gives \(\#J[2](\mathbb Q_3)=1+1+2=4\), and since 3 is odd the same is the order of \(J(\mathbb Q_3)/2J(\mathbb Q_3)\). Thus \(G_1,G_2\) generate this quotient. Their images generate the full finite 2-primary quotient by the elementary generation criterion for finite abelian 2-groups. Their orders and independence computed above determine its entire structure.

## Collision specialization and global coefficients

For five consecutive terms centered at \(c\), the 3-adic valuation of product divided by LCM is zero if \(3\mid c\), and one otherwise. Only divisibility by 3 can occur in two terms of the interval. Equal LCM and later-to-earlier product ratio three therefore require \(3\mid x\), \(3\nmid y\). In particular \(v_3(t)<0\). The point of the discriminant curve above \(t\) thus specializes at \(s=0\) and hence to the same smooth point as \(O_+\). This proves the zero specialization for either square-root sign.

For the global generator statement, finite odd index can be used directly: write \(d[P-O_+]=\sum n_iG_i\) with \(d\) odd. This is possible because the signed divisors form a basis modulo two. Indeed replacing the finite basepoint \((0,81)\) on the monic sextic in the sibling rank proof by \(O_+\) adds the same zero-fake-image class to all three generators: by the monic model's infinity evaluation the fake class of \([(0,81)-O_+]\) is \(-\theta\), a field square. The remaining global fake kernel is generated by \(G_4\). Consequently the change of basepoint preserves independence together with \(G_4\), and the index stays odd. Reducing the integer relation gives \(n_1=n_2+n_3=0\bmod4\). Inverting \(d\bmod4\) gives the asserted condition on the 2-adically integral coefficients. Intersecting it with the existing fake-class-8 parities leaves eight of the 256 vectors modulo four. It alone supplies no contradiction.

## Replay

Run `python3 verify.py | cmp - verify.json` and `sha256sum -c REVIEW_SHA256SUMS`. The arithmetic verifier checks polynomial expansions, node coefficients, exact point reductions, attachment ratios, local rational 2-torsion and all 256 coefficient vectors. The Néron model and specialization argument above supplies its geometric interpretation.
