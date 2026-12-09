# Strict translation cones, external rotational pivots, and terminal-only cut flexes

2026-12-08 UTC, w57 generation 2. Written mathematics only; no Lean or independent review. Inputs: MINIMAL-CORE-PARALLEL-CUTS.md and MULTICONTACT-ROTATIONAL-CUTS.md. Work with a minimum-cardinality hereditary local diameter core H of an ORIGINAL global optimizer A, with diameter D>1. In particular arbitrarily small separate rigid motions of proper blocks creating strict slack on every cross pair are impossible, by the strict-slack partition principle in the first input. The core is not assumed globally optimal at its smaller cardinality.

## 1. A strict cone for every translation cut

For any nontrivial bipartition H=X disjoint union Y, orient all cross pairs from X to Y. Write E for unit displacements e=y-x and W for diameter displacements w=y-x. Then

    0 belongs to the ordinary two-dimensional interior of conv(E union (-W)).

Equivalently there is no nonzero v satisfying e dot v >= 0 for every e in E and w dot v <= 0 for every w in W.

Proof. Two distinct unordered diameter pairs cannot be parallel: orient both with the same displacement w of length D. If their initial endpoints differ by d, the two cross distances |w+d| and |w-d| are at most D, so adding their squares gives 2D^2+2|d|^2 <= 2D^2. Thus d=0 and the pairs coincide. For a proposed weak translation v of norm one, at most one diameter displacement w has w dot v=0. If there is none, translation t v, t>0 small, strictly lengthens even zero-derivative unit contacts (the t^2 term), strictly shortens every cross diameter, and preserves all inactive slacks. This contradicts the partition principle.

Otherwise let u=w/D for the unique zero diameter row. Translate Y by

    delta(t) = t v - a t^2 u,     1/(2D) < a < 1/2.

For this diameter, the squared change is t^2(1-2aD)+a^2 t^4<0 for small t. Every zero-derivative contact has squared change t^2(1-2a e dot u)+a^2 t^4 >= t^2(1-2a)>0 (since u perpendicular to v and |e|=1). The nonzero first derivatives keep their strict signs. This again gives strict cross slack. Finite convex separation proves the asserted interior condition, not just a weak convex-hull certificate. The same proof applies to any designated family of unit and diameter pairs from a one-separated diameter-D configuration, whenever the other pairs already have strict slack.

Consequences: every cut has at least three active cross pairs; the mixed unit-and-diameter graph is 3-edge-connected in this sense. Every bridge of the unit graph crosses at least two diameter chords, and every two-edge unit cut crosses at least one. For any nonzero direction v, orient each nonperpendicular unit edge toward the smaller v-projection and each nonperpendicular diameter edge toward the larger projection; discard all perpendicular edges. This directed mixed graph is strongly connected: failure would give a nonempty proper set with no outgoing arc, and its signed cross vectors would have nonnegative dot product with v, contrary to the theorem. (Equivalently apply the theorem to both signs of v.) In particular this assertion holds even at a direction perpendicular to one of the original diameter chords.

## 2. Feasible rotation centers outside the hull are impossible too

Use m_c(x,y)=det(x-c,y-c), p_c(x,y)=(x-c) dot (y-c). A weak feasible positive rotation center satisfies m_c>=0 on E and m_c<=0 on W. The preceding multi-contact note proved that among centers in conv(H) only a single original site can remain. We now exclude *every* c outside conv(H).

All zero-moment unit pairs lie on lines through c, with both endpoints on the same side of c: hence p_c>0. If there is no zero-moment diameter, a small positive rotation of Y about c strictly improves every cross active pair by

    Delta = 2 sin(theta) m_c + 2(1-cos(theta)) p_c.

Otherwise the zero-moment diameter is unique. Indeed every two diameter segments meet (the usual convex-quadrilateral diagonal argument when disjoint), and two distinct supporting lines through c outside the hull cannot meet at a point of H's hull. Coincident lines are excluded by the parallel-pair argument above.

Write the closer endpoint of this diameter as c+t u, the farther as c+(t+D)u, t>0, |u|=1. The oriented cross displacement is w=+D u or -D u. All sites z of H satisfy

    (z-c) dot u >= t,

by projecting the bound on their distance to the farther endpoint. Put h=1-cos(theta), lambda=t(t+D)/D. Rotate Y and then translate it by -h(lambda+eta) w/D, for some fixed small eta>0. The zero diameter's squared change divided by 2h tends to p_c - (lambda+eta)D = -eta D<0.

For any zero-moment unit pair, let its nearer endpoint from c be c+s b and the other c+(s+1)b, |b|=1, s>0. Its oriented displacement is e=+b or -b. Set alpha=b dot u; the projection bound implies 0<alpha<=1 and s>=t/alpha. Its compensated squared change divided by 2h tends to

    s(s+1) - (lambda+eta) e dot (w/D).

At eta=0 this is strictly positive: e dot (w/D) <= alpha, and
    s(s+1) >= t^2/alpha^2 + t/alpha
             > (t^2/D + t) alpha = lambda alpha,
since t>0, D>1 and 0<alpha<=1. Choose eta positive small enough simultaneously over the finite family of zero contacts (arbitrary if none). The nonzero moment signs dominate the O(theta^2) translation. Inactive cross pairs retain strict slack. The compensated rotation therefore contradicts the partition principle. The proof also handles a negative rotation by reversing the first-order signs and taking theta negative.

Consequently the complete feasible-center set in the *entire plane*, for either sign of rotation, is empty or a singleton original site. This strengthens the hull-restricted result, and requires no special position of the original diameter chords.

## 3. The incident certificate is strict, and a nonterminal pivot cannot split a triangle-free core

Let c in H be a surviving feasible center. Rotate Y about c in the feasible sign. As in MULTICONTACT-ROTATIONAL-CUTS.md, all cross active pairs not incident to c acquire strict slack, including the zero-moment pairs (one-separation gives p_c>0 for contacts, and the diameter projection bound gives p_c<0 for diameter pairs). Cross pairs incident to c retain their distances exactly.

Let N_c consist of the signed incident cross vectors, unit rows y-x and diameter rows x-y. Then

    0 belongs to int conv(N_c)

in the full plane. If not, choose a nonzero separating v with nonnegative dot product on every signed row (if the family is empty choose any v). After the rotation the incident family either is rotated as a whole (c in X) or is unchanged (c in Y). So its weak separating direction persists. Apply the strict second-order translation of Section 1 to these incident rows, with the sign as oriented from X to Y. This is legitimate since all incident distances are preserved and the diameter perpendicular row is still unique. Choose translation small enough to retain all other cross slacks. As the rotation tends to zero choose the subsequent translation also tending to zero. The result would contradict the partition principle. Hence the claimed strict incident certificate.

Now suppose both X,Y have at least two sites and c in X. Moving c to Y gives another nontrivial bipartition X minus {c}, Y union {c} with the very same weak feasible rotation about c: nonincident cross constraints are unchanged, all new incident cross moments are zero. Thus both sides of the partition of H minus {c} must separately supply a signed incident family whose convex hull contains zero in its interior. If c is not a diameter endpoint, these are unit neighbors alone. Each side needs at least three distinct unit neighbors, so c has at least six. In a triangle-free one-separated packing there are at most five: any two unit neighbor rays have angular separation strictly greater than pi/3 (equality creates an exact unit triangle). Therefore c cannot be nonterminal in a triangle-free core.

If c is a terminal, it is uniquely exposed: given a diameter partner b, every other z has (z-c) dot (b-c)>0 by |z-b|<=D and |z-c|>0. A signed incident family from only unit neighbors, or only diameter partners, lies in a strict halfplane, irrespective of the common sign determined by the side. Hence each side must supply at least one unit neighbor and one diameter partner, and at least three total active neighbors. Any feasible pivot of a cut with both blocks of size at least two is therefore a terminal with unit degree >=2, diameter degree >=2 and combined active degree >=6. The unit degree at a terminal of a triangle-free core is at most three: all neighbor rays lie in an open semicircle and consecutive gaps are strictly greater than pi/3. In particular the pivot needs diameter degree >=3. No terminal of diameter degree <=2 can be such a pivot. Singleton cuts are intentionally excluded from this conclusion (rotation about the singleton is a global rigid motion up to fixing the other block).

## 4. Full infinitesimal rigid-cut consequence

For each cross unit row use the signed three-vector (y-x, det(x,y)); for each diameter row use its negative. The scalar product with (v,omega) is the signed first variation of half the squared distance under relative velocity v+omega J y (X fixed). Here J is counterclockwise pi/2 rotation. A weak nonzero feasible motion with omega=0 is impossible by Section 1. For omega nonzero, v=-omega J c uniquely specifies a center, and the inequalities are exactly the moment conditions with the sign of omega. Sections 2-3 show that any such weak motion of a nontrivial cut with both blocks of size >=2 in a triangle-free minimum core must rotate about a terminal of the high degrees above, with both strict incident certificates. If there is no such terminal, zero lies in the ordinary three-dimensional interior of the convex hull of the signed three-vectors for EVERY such cut, by finite convex separation. This rules out infinitesimal two-block flexes, not general many-block/site motions.

## Scope

These lemmas use hereditary local optimality in original coordinates and exact second-order motions, not an approximate triangle or a new minimizer. They do not show that the required high-degree terminal or a forbidden cut exists in an arbitrary original optimizer. A high-degree terminal can remain, and a core with no two-block flexes need not contain a triangle. The global arithmetic matching and n/14 packing still concern A, not H. No contradiction of the matching or proof of the unrestricted root is claimed. A useful next question is whether a planar unit core with the diameter-thrackle endpoint arrangement can satisfy the strict directional strong-connectivity condition for all projections together with these terminal-only rigid-cut constraints.
