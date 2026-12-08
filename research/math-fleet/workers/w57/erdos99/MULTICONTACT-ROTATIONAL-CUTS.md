# Multi-contact compensated rotations: feasible centers collapse to a single original site

2026-12-08 UTC, w57 generation 2. Written mathematics only; not Lean-checked. Inputs: MINIMAL-CORE-PARALLEL-CUTS.md and ROTATIONAL-CUT-CENTERS.md. This extends the latter's bridge compensation to arbitrary cuts, including cuts with many nonparallel contacts.

## Theorem

Let H be a minimum-cardinality hereditary local diameter core of an original global one-separated optimizer, with diameter D>1, as in MINIMAL-CORE-PARALLEL-CUTS.md. Fix any nontrivial bipartition H=X disjoint union Y. Orient all cross pairs from X to Y. Let E and W be the cross unit and diameter pairs, respectively. Set m_c(x,y)=det(x-c,y-c), p_c(x,y)=(x-c) dot (y-c), and

    K = conv(H) intersect {c: m_c(e)>=0 (e in E), m_c(w)<=0 (w in W)}.

Then K is either empty or a singleton {c} with c an ORIGINAL site of H. In the latter case form the finite family of signed incident cross displacements

    N_c = {y-x : (x,y) in E, c=x or c=y}
          union {x-y : (x,y) in W, c=x or c=y}.

N_c is nonempty and 0 belongs to conv(N_c). In particular a singleton center c which is not a diameter endpoint must lie in the convex hull of its opposite-block unit neighbors (the family contains only contacts in that case). The corresponding negative-rotation theorem follows by reversing all moment signs.

## 1. Compensation of every zero-moment contact simultaneously

Take c in K with c not in H. If c is outside every closed cross contact segment, rotate Y about c through sufficiently small positive theta, leaving X fixed. The exact squared distance change is

    Delta = 2 sin(theta) m_c + 2 (1-cos(theta)) p_c.

Every nonzero moment has the desired strict sign for small theta. Every zero-moment contact then has p_c>0. Every zero-moment diameter has p_c<0, since c belongs to conv(H), is not either endpoint, and is on its supporting line (the diameter endpoint projections bound all of H along that line). All initially inactive constraints retain slack by continuity. This contradicts the strict-slack partition principle.

It remains to handle c interior to a cross unit segment a b, oriented a in X to b in Y. Write c=a+s u, u=b-a, |u|=1, 0<s<1. Put h=1-cos(theta), lambda=s(1-s), delta=lambda h+h^(3/2), and move Y by

    y -> c + R_theta(y-c) + delta u.

The new squared distance of a,b is

    1 - 2 lambda h + 2 delta (1-(1-s)h) + delta^2 > 1

for small nonzero theta, since the leading residual is 2 h^(3/2). All nonzero moments retain the desired first-order sign, because delta=O(theta^2).

For any other cross contact (x,y) with zero moment, its line contains c. If it has neither endpoint a nor b, the original separation implies for either endpoint z

    |z-c| >= max(s,1-s).

Indeed 1 <= |z-a| <= |z-c|+s and 1 <= |z-b| <= |z-c|+1-s. These inequalities also show that c cannot be interior to this other unit segment: if max(s,1-s)>1/2 then the endpoint distances sum to >1, and if s=1/2, equality would force z,a,c collinear with z beyond c opposite a, hence z=b, a contradiction. If the other contact shares a or b, zero moment puts it on the very same line. It cannot overlap the first unit segment except at that common endpoint by separation and distinctness. In either case the other segment lies to one side of c on its line, and its closest endpoint has distance d>=min(s,1-s)>0 from c. Consequently

    p_c(x,y)=d(d+1) > s(1-s)=lambda.

The compensated squared distance change divided by 2h has limit

    p_c(x,y)+lambda u dot (y-x) >= p_c(x,y)-lambda > 0.

This is the key extension beyond the bridge case: every zero-moment contact other than a,b has enough positive second-order slack to absorb the same compensation, even if it is oriented oppositely or has a different supporting line.

For any zero-moment diameter (x,y), write x=c-t v and y=c+(D-t)v with |v|=1 and 0<t<D. Let alpha=u dot v. The compensated change divided by 2h tends to

    -t(D-t)+lambda D alpha.

This is negative if alpha<=0. Otherwise projecting the original inequalities |y-a|<=D and |x-b|<=D yields t>=s alpha and D-t>=(1-s)alpha. The concave function t(D-t) attains its minimum on [s alpha,D-(1-s)alpha] at an endpoint. At these endpoints the difference t(D-t)-lambda D alpha is respectively s^2 alpha(D-alpha) and (1-s)^2 alpha(D-alpha), both strictly positive since D>1>=alpha. This proves strict shortening of every zero-moment diameter. (The argument is identical to the bridge-pivot calculation, but does not require E to have only one member.)

All finitely many cross constraints now have strict slack for sufficiently small positive theta. The entire motion of Y is rigid and tends to identity. The strict-slack partition principle gives a contradiction. Thus K contains no point outside H. Since K is convex and H finite, K has at most one point.

## 2. Incident-vector certificate at a remaining center

Suppose K={c} and c belongs to H. A zero-moment contact not incident to c has p_c>0: its supporting line contains c and c cannot be in the unit segment by one-separation. A zero-moment diameter not incident to c has p_c<0 by the convex-hull projection argument. Rotating about c with positive theta therefore gives strict slack for every nonincident active pair (and inactive pairs), and preserves exactly the distance of every incident pair.

If N_c is empty there is already strict slack everywhere. If N_c is nonempty and 0 is not in its convex hull, the strict separation theorem for a finite convex hull gives a vector v with n dot v>0 for every n in N_c. After the rotation, add an arbitrarily small positive translation eta v to Y. By continuity all rotated cross contact displacements incident to c have strictly positive dot product with v, and rotated diameter displacements incident to c have strictly negative dot product. Their squared distance changes from this translation are 2 eta (y_rot-x) dot v + eta^2|v|^2. Choose eta>0 sufficiently small to preserve all previously strict inequalities and strictly improve all incident constraints (for diameters the negative linear term dominates). For each sufficiently small theta choose eta tending to zero. This again contradicts the partition principle. Hence N_c is nonempty and 0 belongs to its convex hull. Equivalently, a nonzero nonnegative linear combination of the signed incident cross vectors vanishes, and in the plane it suffices to use at most three of them by Caratheodory's theorem.

For a nonterminal c all vectors of N_c are contacts. If c belongs to X, they are y-c; if c belongs to Y, they are c-x. In either case the certificate says c is in the convex hull of opposite-block unit neighbors. This is stronger than just having a contact segment pass through the proposed center; in particular every pivot strictly inside ANY cross contact is now excluded, even in a multi-contact cut.

## Scope and remaining work

The theorem uses original coordinates and hereditary local minimality; it is not a same-cardinality global comparison at |H|. It is an exact finite cut obstruction, not a proof that a suitable cut exists. It does not exclude all triangle-free local minima, does not control the arithmetic nonunit matching in the original A, and does not prove the unrestricted Erdős 99 root. No native Lean replay or independent external review of this note has been obtained. The next geometric task is to produce a cut with a feasible rotational center away from H, or a singleton site violating the incident-vector certificate, using global near-unit triangle occupancy or the diameter-endpoint arrangement.
