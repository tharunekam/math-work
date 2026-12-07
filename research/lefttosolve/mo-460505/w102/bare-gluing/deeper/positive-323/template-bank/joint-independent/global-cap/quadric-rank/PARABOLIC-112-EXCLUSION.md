# A parabolic quadric of PG(6,3) contains no 112-cap

A cap is a set of projective points with no three on a line. The following proof uses only the field of three elements and incidence in a nonsingular quadric. The two JavaScript programs in this directory exhaust the same local obstruction in different ways. Their complete case lists are in `parabolic-112-receipt.json`.

## The tangent section

Write the quadratic form as $Q(x,z,y)=xz+y\cdot y$, where $y\in\mathbb F_3^5$. Scaling a form or changing basis preserves its projective zero set. The orthogonal group acts transitively on the singular points: splitting off a hyperbolic pair at a chosen singular vector gives this coordinate form there. For a hypothetical cap S of size 112 on Q, fix a member $s=(1,0,0)$.

There are 364 points and 1,120 totally singular planes on Q. Each point lies in 40 such planes. A plane cap over this field has at most four points. Indeed, after three noncollinear points are used as a coordinate triangle, possible further points have three nonzero coordinates. Any two distinct such projective points share a secant through one of the triangle's vertices, after scaling them so two coordinates agree and the third differs. The double count $112\cdot40=1120\cdot4$ makes the intersection with every totally singular plane exactly four. The coordinate incidence numbers can be reproduced by row-reducing all totally isotropic subspaces, or by counting in the residual quadric Q(4,3).

The tangent hyperplane $s^\perp$ is $z=0$. Its 40 singular lines through s are indexed by the points of the five-coordinate parabolic quotient Q(4,3). Each line has at most one further cap point. Each of the 40 quotient lines corresponds to a plane containing s and three further points of the cap. Thus each quotient line has one unoccupied direction. There are ten missing directions, since each of the 40 quotient points lies on four quotient lines. They form an ovoid. The other 30 directions have one lift apiece, giving exactly 31 points of S in the tangent hyperplane. Its affine complement must therefore contain 81 more members of S.

Both programs enumerate the ovoids by an exact cover of the 40 lines of Q(4,3). At each node they take a line with the fewest remaining points and branch over its choices, disallowing points collinear with a previous choice. The 281 nodes yield 36 ovoids. Separately intersecting the quadric with each of the 121 projective hyperplanes produces exactly the same 36 ten-point sets, all elliptic sections. These sections are a single orbit. Their normals have the same nonzero quadratic value up to choice of projective lift, as is checked directly by the five-coordinate form and the 36 explicitly enumerated normals, or by the isometry class of the perpendicular elliptic four-space. If b and c are normals with the same nonzero value, one of b−c and b+c is nonsingular unless b and c already represent the same point. Reflection in that vector sends b to c or −c. This also proves transitivity without using an external classification of ovoids.

Fix one quotient ovoid O. Choose a representative r for each of the 30 directions outside O. The star of s in the cap is determined by the 30 heights $h_r\in\mathbb F_3$ with $(h_r,0,r)\in S$. On a quotient line the three occupied directions r,u,w have one linear dependence $a r+b u+c w=0$, with nonzero coefficients. The lifted points with s form a quadrangle precisely when $a h_r+b h_u+c h_w\ne0$. This gives 40 explicit conditions. Adding any linear functional of r to the heights gives an equivalent star. For $v\in\mathbb F_3^5$, the isometry
$
(x,z,y)\longmapsto(x-2v\cdot y-z\,v\cdot v,\ z,\ y+zv)
$
implements the shift. The 30 occupied directions span all five coordinates, so this action has 243 elements on each star.

## An elliptic tangent at every occupied lift

At every member $t=(h_r,0,r)$ of the star the same ovoid argument applies. In the four-dimensional projective residue $t^\perp/t$, exactly ten singular directions through t have no second cap point and these directions are cut out by a projective hyperplane. In the original ambient space this gives a projective 4-space $T_t\subset t^\perp$ through t that meets S only at t.

For each of the four quotient lines through r there is a totally singular plane containing s and t. It contains exactly two other members of S. Of the four physical lines through t in this plane, precisely one meets S only at t. This tangent line lies in (T_t). The four constructed tangent lines lie in $T_t\cap s^\perp$, of projective dimension three: if $T_t\subseteq s^\perp$, it would equal the projective 4-space $t^\perp\cap s^\perp$, which contains the other cap point s.

The first program computes an explicit linear test on the heights for this dimension restriction. Use r,u,w for the three occupied directions on one quotient line, and take $u=a r+b w$. Among the three lines through t other than ts, two hit the u-fibre at heights $h_u$ and $a h_r+b h_w$. Their heights differ by the quadrangle condition. The missing height is therefore their negative sum. The resulting four tangent lift vectors together with t project onto a rank-four family of five vectors. Their unique projective dependency must also hold in the height coordinate. All 30 such linear restrictions together have rank 10. On their twenty-dimensional kernel, the 40 quadrangle conditions have linear rank 15. An independent basis of the 15 evaluations may take only values 1 or 2. Testing all 32,768 signs leaves 342 possibilities. The remaining five-dimensional kernel consists precisely of the shears described above.

Each resulting star determines the four required empty directions through each t inside $s^\perp$. The independent replay below directly enumerates all compatible elliptic tangent sections; there is exactly one per t in each of the 342 stars. In the first program one can instead solve for its equation in the form $x+b\cdot y+c z=0$, restricted to $t^\perp$. The coefficient of x can be normalized because s does not belong to it. Solving on the four tangent vectors and t determines b modulo the polar equation of t. Of the three values of c, exactly one gives six empty directions outside $s^\perp$; the other candidates give nine and twelve. Six are required because the other four of the ten empty directions through t already lie inside $s^\perp$.

## The affine contradiction and independent enumeration

A singular point outside $s^\perp$ has coordinates $(-y\cdot y,1,y)$ for a unique y among 243 ternary five-tuples. Each of the six exterior tangent directions at t excludes all three affine points of its line. Removing these explicitly identified points for all 30 choices of t leaves the following exhaustive histogram.

| Upper bound on affine cap points | Star representatives |
| ---: | ---: |
| 60 | 90 |
| 65 | 180 |
| 72 | 72 |

All 342 bounds are below 81. Independently, each star has at least 200 affine lines that must contain a cap point and whose three points have all been excluded.

The second verifier discards the 30 linear tangent-height restrictions entirely. The original 40 quadrangle forms alone have rank 24. A meet-in-the-middle test checks all $2^{24}$ nonzero signs of an independent basis against the remaining forms, leaving 51,792 signatures. Six free scalar coordinates remain, five of which are the shears. Explicitly setting the heights on five independent directions to zero and branching over the last coordinate produces **155,376** stars. At each of the 90 potential occupied lifts (30 bases at three heights), the verifier constructs its 40 singular lines from all 364 original parabolic points and all four points of each candidate line. It intersects them directly with the 1,093 ambient projective linear equations. The 36 distinct sections with ten singular-line directions are exactly the permitted elliptic tangents. Their intersection with the 13 lines of the lift in $s^\perp$ is compared to the actual already selected star points. Exactly 342 stars admit a compatible tangent at all 30 lifts. The forced exterior affine points give the same histogram above without using the linear dimension test or the three candidate c values.

## Consequence for the regular translation model

Every cap on a nonsingular ternary parabolic quadric in PG(6,3) has at most 111 points. The separate proof in `QUADRICS-THROUGH-112-CAPS.md` restricts quadratic zero sets on a full 112-cap to parabolic and rank-six elliptic forms. The additional vector-host incidence assumptions of the regular design exclude the latter case by `ELLIPTIC-CONE-EXCLUSION.md`. Thus the 112-by-28 evaluation matrix of all homogeneous ternary quadratics on the hypothetical regular model’s short directions has **rank 28**. The regular model is a restriction of the registered existence question. Its remaining caps with full quadratic-evaluation rank are still open.

## References and reproducibility

The elementary upper bound 112 on Q(6,3) was already given by covering it with a spread of 28 planes in J. Barát, Y. Edel, R. Hill and L. Storme, *On complete caps in the projective geometries over 𝔽₃. II. New improvements* (see Theorem 7.5, case 1, at https://combinatorialpress.com/article/jcmcc/Volume%20049/vol-049-paper%202.pdf). The finite exclusion here treats equality. The uniqueness up to projectivity of an ovoid in Q(4,3) is also recorded by J. Bamberg, S. Kelly, M. Law and T. Penttila, *Tight sets and m-ovoids of finite polar spaces*, §7.3. The two programs recheck the small local result in full.

From this directory with a recent Node release run `node parabolic-tangent-obstruction.mjs` and `node verify-parabolic-stars.mjs`. The first output enumerates signatures for the 15 linear tangent-star variables. The second output uses the 24 unrestricted slope coordinates and one free height. Each witness index is local to its stated enumeration. The physical histograms and proof totals are recorded together. Neither program imports specimen-specific coordinates, a SAT solver or a cap classification package.
