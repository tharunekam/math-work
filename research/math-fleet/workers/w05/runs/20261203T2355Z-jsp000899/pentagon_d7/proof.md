# A sharp seven-distance bound for sets containing a regular pentagon

**Theorem.** If a finite set in the real Euclidean plane contains the five vertices of a regular pentagon, has no three collinear points, and determines at most seven distinct positive distances, then it has at most 15 points. A regular 15-gon attains the bound. The proof uses finite computations with exact polynomial root isolation and outward-rounded interval arithmetic. All distances below are squared.

Assume there are at least 16 points and retain the pentagon and any eleven others. Normalize the pentagon to the fifth roots of unity, with vertices $s_j=\zeta^j$. Write $a=(5-\sqrt5)/2$, $b=(5+\sqrt5)/2$, and $A=\{a,b\}$ for its squared chords. There are at most five further values in the global distance set. Pad these to a set $E$ of five distinct values outside $A$ if necessary.

## Seed geometry and pinned distances

The perpendicular bisectors of all ten seed chords are the five symmetry axes. Each axis already contains a seed vertex and therefore can contain at most one added point. This gives at most five added points on axes, including any center. At least six added points are off the axes. Call these points generic. Each sees five distinct distances to the seeds. Its pinned spectrum is the unordered set of these five distances.

No admissible new point sees both $a$ and $b$ among its pinned values. By pentagon symmetry normalize the $a$-center to $s_0$ and the $b$-center to $s_j$, where $j=1,2$. The simultaneous intersections are $s_4$ and its reflection in the line $s_0s_j$. The latter is $1+\zeta^j-\zeta^{j+1}$. It is on line $s_0s_3$ for $j=1$ and line $s_1s_2$ for $j=2$. These exact incidences and radii are checked by `foundations.py`. Hence each generic point has zero or one pinned distance in $A$.

Put $R=|q|^2$ for a possible point $q$. The first four power sums of its pinned spectrum are

$$
5(R+1),\quad 5(R^2+4R+1),\quad 5(R^3+9R^2+9R+1),\quad 5(R^4+16R^3+36R^2+16R+1).
$$

For degree at most four, expanding $|q-s_j|^{2k}$ and summing over $j$ removes all nonconstant angular Fourier modes. The fifth power sum has angular term $-10R^{5/2}\cos(5\arg q)$, with its remaining terms depending only on $R$. Equality of two pinned spectra therefore implies equal radii and, for nonzero radius, that the two points lie in a common dihedral $D_5$ orbit. Each generic orbit has ten points.

Suppose distinct pinned spectra differ by replacing a single value $c$ with $d$. Write $u=(c+d)/2$, $v=(d-c)/2\ne0$. The first two power sums give the radii squared $u-2-v/5$ and $u-2+v/5$. On these radii the third power-sum equation gives $50u-8v^2-125=0$. Substitution into the fourth gives $27-10u=0$. Thus $\{c,d\}=\{27/10-\sqrt5/2,27/10+\sqrt5/2\}$. Neither value is in $A$. `foundations.py` verifies the two identities symbolically. A zero-old generic point uses all five values of $E$. A one-old generic point uses four of $E$ and one of $A$. Their spectra would differ by a prohibited replacement. Thus all the generic points have the same number of old values.

## All generic points have zero old values

Their spectrum is $E$, so all lie in a single ten-point orbit of $D_5$. Because at least six are selected, every distance $|q-gq|^2$ for $g\in D_5$ occurs between selected points. Indeed, if $B$ is the set of selected group elements, $|B|>5$ implies $B\cap B g^{-1}\ne\varnothing$. The full orbit distances and all its distances to the seed therefore belong to $A\cup E$.

In particular, both rotation distances $aR,bR$ must occur. For $R\ne1$, at most one of them can belong to $A$. If one belongs to $A$, then $R=a/b$ or $b/a$. Normalize the seed whose pinned distance equals the other rotation value to $1$ and solve a linear equation for $\operatorname{Re}q$; reflection covers the two signs of $\operatorname{Im}q$. If neither is old, normalize the seed seeing $aR$ to $1$ and the distinct seed seeing $bR$ to $e^{2\pi i j/5}$ with $j=1$ or $2$. Then $2\operatorname{Re}q=1+(1-a)R$ and $2\operatorname{Re}(q e^{-2\pi i j/5})=1+(1-b)R$. Substitution into $|q|^2=R$ gives a quadratic over $\mathbb Q(\sqrt5)$. `generic_zero.py` covers these equations in the positive physical embedding. Exactly three nonunit branches are physical and each has at least twelve pairwise disjoint squared-distance enclosures from seed, pinned and orbit lengths. Roots equal to one are certified by exact polynomial evaluation and separation of the other quadratic root.

For $R=1$, let $q=e^{i\theta}$. Its reflected orbit gives $2-2\cos(2\theta)$. Equality to an old chord puts $q$ on a seed symmetry axis. Equality to a pinned length gives $2\theta\equiv\pm(\theta-2\pi j/5)\pmod{2\pi}$, so a generic $q$ has $\theta=2\pi k/15$ with $3\nmid k$. Its orbit and the seeds give all 15th roots of unity. The seven global values must be precisely the seven squared chords of this regular 15-gon.

Every axial added point can be written as $r s_j$ with $r$ real. Its distances to the seeds are $(1-r)^2+r d$, for $d\in\{0,a,b\}$. The difference $ra$ of two such values forces $r\in L=\mathbb Q(\zeta_{15}+\zeta_{15}^{-1})$. For a new point $r\ne1$, $(1-r)^2$ must be a nonzero 15-gon squared chord, but none is a square in $L$. Indeed, write $\eta=e^{\pi i/15}\in\mathbb Q(\zeta_{15})$; the negative of each chord is $(\eta^j-\eta^{-j})^2$. A square root in $L$ would then give $i\in\mathbb Q(\zeta_{15})$, contradicting $[\mathbb Q(\zeta_{60}):\mathbb Q(\zeta_{15})]=2$. Thus there are no axial extras. Five seeds and at most ten generic points cannot give 16.

## All generic points have one old value

There is at most one generic pinned spectrum for each fixed old value $c\in A$. Two distinct such spectra have four fresh entries each taken from a common five, so differ by one replacement. The moment calculation gives radii squared $7/10\mp\sqrt5/10$ and replacement values $27/10\mp\sqrt5/2$. Independently rotate each orbit to put its old hit at $1$. Its real coordinate is $(1+R-c)/2$; the two signs of its imaginary coordinate give identical pinned spectra. For $c=b$ the lower-radius branch is nonphysical. For $c=a$ the two resulting spectra fail the required replacement: append the higher replacement value to the lower-radius spectrum and the lower replacement value to the higher-radius spectrum. Their six-entry lists have no perfect matching of intersecting interval enclosures (`same_old.py`). Consequently there are at most two generic orbits.

Some generic orbit contains at least three selected points. Any three points of this orbit determine at least two different distances. Two lie in the same rotation pentagon and subtend a central angle of $72^\circ$ or $144^\circ$; an equilateral inscribed triangle subtends $120^\circ$. The two old values and the five pinned values of this orbit give six different values. At most one further value is allowed, so some nonidentity orbit distance equals an old or pinned value.

Normalize a selected representative $q$ so its old distance $c$ is to $1$. Its possible orbit distances are $a|q|^2,b|q|^2$ and the five $|q-\zeta^k\overline q|^2$, $k=0,\ldots,4$. Compare each with each of $a,b,|q-s_j|^2$, $j=0,\ldots,4$, on the circle $|q-1|^2=c$. No equality is an identity on that circle, as the polynomial enumeration below checks exactly. This gives 98 finite equations, including duplicate descriptions.

### Finite verification

`generic_one.py` uses the real coefficient field $K=\mathbb Q(\sqrt5)$ in the physical embedding $\sqrt5>0$, and writes $q=x+y\zeta$ (real $x,y$). Put $T=(\sqrt5-1)/2$, so the squared norm is $x^2+Txy+y^2$. Each old circle contains the known seed $s_1$ or $s_2$. Projecting in direction $1+t\zeta$ gives rational $x(t),y(t)$ over $K$ with denominator $1+Tt+t^2>0$. Include the missing direction $\zeta$ explicitly. After clearing denominators each comparison gives a nonzero polynomial of degree at most four. The rational norm of that polynomial includes all physical roots. Rational root isolation uses squarefree polynomials; interval evaluation in the physical embedding discards only roots demonstrably belonging solely to the other embedding. Keeping extra roots is harmless.

At each finite anchor, try every pair of other orbit points to form a triple containing $q$. If every triple together with the old and pinned values already requires more than seven distinct lengths, the anchor is impossible. Next remove exact incidences with a seed-pair line or a seed symmetry axis. For a rational irreducible factor $\phi$ specifying the isolated slope, a proposed line evaluates, after clearing denominators, to $A(t)+\sqrt5 B(t)$. Reduce both coefficients modulo $\phi$. If both vanish the line is certified. Otherwise equality requires $A^2-5B^2=0\bmod\phi$ and opposite strictly determined signs at the isolated real root. Vertical-direction cases use $K$ directly. `finish_one.py` records a line witness for every rejection of this type.

Each remaining anchor supplies the four distinct fresh pinned values $F$. An orbit of a different pinned type must have the other old value and at least three matches in $F$, since both pick four values from a common five. Normalize that possible orbit's old center to $1$. Choose a seed seeing one of these matches. Reflection fixing $1$ reduces the seed index to $1$ or $2$. For each of the four matches and each index solve the two-circle intersection, testing both signs including tangency. Each candidate is ruled out if fewer than three members of $F$ can meet any of its five pinned interval enclosures. Double counting a possible match would only retain extra candidates. Once the opposite-old orbit is excluded, at least six generic points must lie in the anchor's orbit. The group argument above then requires its full distance set.

| Verification stage | Count |
| --- | ---: |
| Finite anchor descriptions including both vertical directions | 255 |
| All triples already require more than seven distances | 124 |
| Certified seed line or seed axis | 101 |
| Remaining anchor descriptions | 30 |
| Physical or possibly physical signed intersections for opposite-old orbits | 404 |
| Signed intersections with fewer than three possible fresh matches | 404 |
| Remaining anchors whose full orbit and seed could have at most seven lengths | 0 |

All distance count lower bounds use pairwise disjoint closed enclosures. The greedy right-endpoint algorithm counts such disjoint intervals; equality is never inferred from overlapping intervals. The three redundant shared-old rows in `generic_one_scout.json` belong to the independently excluded same-old replacement branch and do not contribute to the 255 rows above. `generic_one_exact.json` contains the final rowwise certificates and no unresolved description. Interval calculations use mpmath's interval context at 60 decimal places. The absent 16-point set proves the theorem for every finite size by taking a 16-point subset containing the seeds. The vertices of a regular 15-gon lie on a circle, so no line contains three of them, and its step sizes one through seven give exactly seven distances.
