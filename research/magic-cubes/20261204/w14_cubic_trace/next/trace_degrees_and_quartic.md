# Generic trace degrees and the fourth elliptic quotient

Work over a characteristic-zero field, with nonzero distinct row gaps $A,B$. The column curve $C$ has genus ten. In its degree-nine projection onto the $k$-line there are six geometric branch points, each with three points of index three, and no ramification at infinity. Riemann–Hurwitz gives $2g-2=-18+36=18$.

## Four orthogonal elliptic quotients

The three pair projections have degree three. The fourth projection forgets $w$ and lands on the diagonal plane cubic
$$
 E_4:\qquad h^3=vj^3+(1-v)k^3,\qquad v=B/(B-A).
$$
It has the rational origin $O_4=(1:1:1)$ and has degree three as a quotient of the column curve. Under the coordinate action $(h,j,k)\mapsto(\omega^a h,\omega^b j,\omega^c k)$ the pulled-back elliptic differentials of the three pairs have characters $a+b,a+c,b+c$, in exponent notation. The fourth differential $d(j/h)/(k/h)^2$ pulls back to $-A\,dh/(j^2k^2)$ on $w=1$, and has character $a+b+c$.

Choose any $s$ among these four quotient maps, with pairwise distinct targets indexed by subset $I$, and form the joint sum map from $\operatorname{Sym}^s C$ to their product. Its **generic geometric degree is $3^s$**, including 27 for the three direct projections and 81 for all four. To see this, embed the finitely generated field of definition in the complex numbers, and normalize an invariant differential $\eta_i$ on each elliptic target to have integral norm squared one. The pullbacks $f_i^*\eta_i$ have norm squared 3 and are pairwise orthogonal because they have distinct characters under the finite coordinate phase group acting unitarily on $C$. On the ordered product $C^s$, the pullback of the wedge of the target differentials is the determinant of the matrix with entries $\operatorname{pr}_j^*f_i^*\eta_i$. Expand its squared norm integral over $C^s$. Each off-diagonal permutation pair has a vanishing inner product in at least one variable. Each matched permutation pair gives $3^s$, so the total integral is $s!3^s$ times the target volume. A positive integral implies dominance, hence generic finiteness for equal dimensions, and its ratio to target volume is the degree of the holomorphic proper map. The quotient $C^s\to\operatorname{Sym}^s C$ divides the ordered degree by $s!$. The mixed terms have been integrated here, not discarded on the basis of a numerical divisor-class assumption. Special fibers may have components of positive dimension.

Up to constant scalings the simultaneous tangent map is
$$
 [h:j:k:w]\longmapsto [k^2:j^2:h^2:w^2].
$$
Over the algebraic closure this map is injective on geometric points. Normalize $w=1$ on the affine chart. Two points with the same squared projective coordinates then differ by signs. The differences of their three root cubes must be constant across coordinates, as both columns have the given gaps. A positive sign forces that constant to vanish and any changed sign then acts on a zero root. Three minus signs would require three identical root cubes, impossible. At infinity the normalized ratios are cube roots of unity, which squaring permutes. This determines the rank test on four distinct points by coplanarity of the four squared coordinate images. On a repeated divisor one uses the jets of the elliptic one-forms. The vanishing at every coordinate hyperplane matters in such a jet test.

## The fourth old group and all-degree trace bounds

Now specialize to the moving $(1,4,16)$ family. Put $D=v(1-v)$ and write $E':Y^2=X^3+16D^2$. The fourth quotient maps to $E'$ by
$$
 \tau([h:j:k])=(-4Djk/h^2,\ 4D(2v j^3/h^3-1)).
$$
This rational map extends on the smooth projective curve. It has degree three: its ordinate degree is 9 because $j/h$ has degree three, whereas $Y$ on $E'$ has degree three. Its value at $O_4$ is the weighted pivot $P$. Therefore $\psi=\tau-P$ is a degree-three isogeny. Its kernel is $\mu_3$: its deck transformations on projective roots are $(h:j:k)\mapsto(h:\omega j:\omega^2 k)$ and its powers. These act freely and interchange under conjugation. In particular the kernel over $K=\mathbb Q(u)$ is trivial.

Write $P,Q_1,Q_2,T$ for the saturated basis and rational flex on $E'$ from the natural weighted theorem. The exact rational image of $\psi$ is
$$
 \mathbb Z(3P)+\mathbb Z(Q_1-P)+\mathbb Z(Q_2-P).
$$
Indeed the two finite seed columns furnish the two differences. The dual isogeny furnishes $3P$. Conversely the flex descent homomorphism $\alpha$ with ordinary value $[Y+4D]$ takes $\tau(R)$ to $[8Dv]$, the pivot class, for any ordinary point with $h\ne0$. This identity is of cube classes by the formula for $\tau$ and extends to all $K$-points, e.g. by translating an arbitrary point by a multiple of a nontorsion seed to avoid all exceptional coordinates and using the homomorphism law for $\alpha\psi$. The classes $\alpha(P)$ and $\alpha(T)$ are independent in $K^*/K^{*3}$ by the two characteristic-43 character rows in the prior natural group proof. Since $\alpha(Q_i)=\alpha(P)$, the kernel of $\alpha$ on the full group is exactly the displayed lattice. Thus $E_4(K)$ is free of rank three with basis the unique preimages of $3P,Q_1-P,Q_2-P$.

For any positive degree $d$ of a rational parameter change, the weighted constant cover remains geometrically connected: its function field is cyclic cubic after extending constants, and its positive genus precludes containment in the rational parameter field. The same argument applies to each direct pair cover. Riemann–Hurwitz gives $g'\le1350d-2$ on the pulled-back weighted cover, since the base map has ramification deficit $2d-2$ and contributes at most $3(2d-2)$ on the weighted cover. The previously proved ordinate-difference bound and norm bound on the common Galois cover give
$$
 d_{\rm weighted}\le8280d-12,\qquad
 d_{\rm raw\ ratio}\le3000d-4,
$$
$$
 d_{\rm direct\ trace}\le d(3000d-4),\qquad
 d_{\rm weighted\ trace}\le d(8280d-12).
$$
Here $d$ is the degree of the parameter change, and a section with a smaller field of definition gives its conjugate divisor with the appropriate repetitions. The direct trace coefficients are in the disks from the cubic report with the new degree bound. For the weighted trace write $S=nP+aQ_1+bQ_2+tT$. Since the trace of $d$ new weighted columns differs from $dP$ by the image of a rational trace on $E_4$, the exact image calculation forces $t=0$ and $n+a+b\equiv d\pmod3$. Its remaining bound is
$$
 765(n^2+a^2+b^2)-45(n+a+b)^2\le d(8280d-12).
$$

At $d=4$ the weighted and direct trace bounds are 132432 and 47984. The three direct coefficient disks contain 10037, 593, and 621 vectors. The weighted congruence and ellipsoid leave 3501 triples. The fourth projection using $E_4$ has degree three, whereas the composite $\tau\circ f_4$ has degree nine. Replacing the fourth projection by that composite changes the generic joint degree from 81 to 243. This provides the finite search framework without claiming that all quartic covers are excluded.

Finally $C$ has no geometric linear pencil of degree at most four. If a map to the rational line had degree $d\le4$, combine it with a degree-three pair projection to an elliptic curve. The product map is birational onto its image unless both maps share a degree-three intermediate factor; that would force $d=3$ and identify a rational and an elliptic curve birationally. A birational image in $E\times\mathbb P^1$ has arithmetic genus $2d+1$ by adjunction, since its intersection numbers with the two factors are $d$ and 3 and the Néron-Severi group here is the sum of the two factor classes. For $d\le4$ this contradicts $g(C)=10$. Consequently the Abel map on $\operatorname{Sym}^4 C$ has point fibers and that symmetric product contains no rational curve. This concerns the fixed geometric column curve, not its moving surface over the parameter.
