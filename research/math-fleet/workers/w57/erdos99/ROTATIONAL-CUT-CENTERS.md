# Rotational cut centers and a repaired bridge-pivot obstruction

December 7, 2026 UTC. w57 generation 2. Written mathematics, not Lean verified. Inputs: MINIMAL-CORE-PARALLEL-CUTS.md and TERMINAL-HARMONIC-CORE.md. These two lemmas concern the minimum-cardinality hereditary local core H of an ORIGINAL global optimizer A. They use the strict-slack partition principle from the former note, not global optimality at the smaller cardinality of H.

## 1. A second-order rotational half-plane test for every bipartition

Let H=X disjoint union Y be any nontrivial partition of this core, of diameter D>1. Orient every cross pair (x,y) from X to Y. Write E for its unit-contact pairs and W for its diameter pairs. For a point c in conv(H), put

    m_c(x,y)=det(x-c,y-c)=det(y-x,c-x),
    p_c(x,y)=(x-c) dot (y-c).

Assume c is not a diameter endpoint. If c is collinear with a diameter pair x,y, then it is strictly between x and y: projection of every h in H along (y-x)/D belongs to the interval between the projections of x and y (otherwise its distance to the opposite endpoint exceeds D). The same is true in the convex hull; equality on the line would mean c=x or y. Consequently p_c(x,y)<0 when m_c(x,y)=0 for a diameter pair.

Rotate all of Y rigidly through theta about c, leaving X fixed. The exact change of squared cross distance is

    Delta(x,y) = 2 sin(theta) m_c(x,y)
                 + 2 (1-cos(theta)) p_c(x,y).

This follows by expanding |R_theta(y-c)-(x-c)|^2 and using (x-c) dot J(y-c)=-det(x-c,y-c), where J is positive quarter-turn. For positive sufficiently small theta the sign of a nonzero m is decisive; if m=0 the sign is that of p.

Define the closed convex intersection of oriented half-planes

    K = conv(H) intersect {c : m_c(e)>=0 for all e in E,
                                m_c(w)<=0 for all w in W}.

Then EVERY point of K is either an original diameter endpoint or belongs to a closed cross-contact segment [x,y]. Indeed, suppose c avoids both finite sets. All zero-moment contacts have c collinear with their endpoints but outside their segment, so p_c>0. All zero-moment diameter pairs have p_c<0 by the preceding paragraph. Thus a small positive rotation makes every cross contact strictly longer and every cross diameter strictly shorter. All other cross-pair inequalities retain their strict slack by continuity and finiteness. For arbitrarily small positive angles this is precisely a forbidden strict-slack partition. The reversed orientation version follows by swapping X,Y (or using negative angles). No assumptions about the number or directions of contacts are needed.

In particular for a noncollinear core K has empty planar interior. Any positive-length interval in K must be covered by finitely many collinear contact segments (apart from finitely many points); no open interval avoiding those segments is possible. This gives a finite half-plane feasibility test of a second-order obstruction even when all admissible centers lie in a lower-dimensional affine set, which a strict first-order test may miss.

## 2. A unit bridge has angular-moment straddling even for pivots INSIDE the bridge

Suppose the only cross unit pair in a partition is (a,b). In particular this applies to the two components obtained by deleting a bridge of the connected unit-contact graph. Set u=b-a, |u|=1. For every point c on the supporting line of the bridge that lies in conv(H) and is not a diameter endpoint, there exist cross diameter pairs w+,w- with

    m_c(w+) > 0 > m_c(w-).

For c outside the closed bridge segment this follows from Section 1 for both rotation signs, since m_c(a,b)=0 and p_c(a,b)>0. At c=a or b (provided it is not a diameter endpoint), rotate Y about c. The unit contact stays exactly unit, and if all diameter moments have one weak sign choose the opposite sign of theta, shortening all cross diameters strictly by the argument of Section 1. A tiny extra translation of Y in the current contact direction makes the contact strictly longer, preserving all upper slacks. This contradicts the partition principle.

The genuinely new case is c=a+s u with 0<s<1, where raw rotation makes the contact SHORTER. Such c is not a diameter endpoint (a diameter endpoint is extreme in conv(H)). Use a compensated rotation of Y, namely

    y(theta) = c + R_theta(y-c) + delta(theta) u.

Choose delta(theta)>0 so the contact becomes strictly longer with

    delta(theta)/(1-cos(theta)) -> s(1-s).

For example for sufficiently small nonzero theta take

    k=1-cos(theta), delta=s(1-s) k + k^(3/2).

The squared contact after the rotation alone is 1-2s(1-s)k. Adding delta u increases it by 2delta(1-(1-s)k)+delta^2. The positive term 2k^(3/2) dominates all terms of order k^2, hence the contact is strictly longer than 1 for sufficiently small nonzero theta. The translation is O(theta^2), so a nonzero first-order diameter moment is unaffected in sign.

For a zero-moment diameter pair (x,y), c is strictly between x and y, so write x=c-t h, y=c+(D-t)h, where |h|=1 and 0<t<D. Let alpha=h dot u. The compensated squared diameter change divided by 2k converges to

    -t(D-t) + s(1-s) D alpha.

Indeed, the uncompensated rotational change is -2k t(D-t); the translation contribution is 2delta u dot (R_theta(y-c)-(x-c))+delta^2, with the vector in parentheses tending to D h. We claim the displayed limit is strictly negative.

For alpha<=0 this is immediate. For alpha>0 use the ORIGINAL diameter inequalities |y-a|<=D and |x-b|<=D. Their projections on h and -h, respectively, give

    t >= s alpha,       D-t >= (1-s) alpha.

The concave function t(D-t) has its minimum on the resulting interval [s alpha, D-(1-s)alpha] at an endpoint. At the first endpoint its value minus s(1-s)D alpha is s^2 alpha (D-alpha)>0; at the other it is (1-s)^2 alpha (D-alpha)>0. Here 0<alpha<=1<D. This proves strict negativity at every zero-moment diameter pair, uniformly for the two signs of sufficiently small theta (finitely many pairs).

If all crossing diameter moments had one weak sign (including an empty set of diameter pairs), choose small theta of the opposite sign. Every diameter pair then strictly shortens, by the nonzero-moment first-order term or the strictly negative limit just proved. The bridge contact is strictly lengthened by the compensation, and all other cross pairs retain strict lower and upper slack. This produces arbitrarily small rigid motions of Y creating forbidden cross-block strict slack. Therefore the strict moment straddling holds at every stated pivot, including every interior point of the bridge.

## 3. Consequence for a cut with only two crossing diameters

For a bridge cut having exactly two crossing diameter pairs, neither diameter's supporting line can meet the bridge's supporting line at a point of conv(H) that is not a diameter endpoint. Otherwise the corresponding moment is zero there, and the remaining single moment cannot supply BOTH strict signs required by Section 2. In particular the relative interior of the bridge cannot meet either diameter chord. This is an exact necessary incidence constraint; it is not a bound on the number of bridges in a core, since cuts with three or more diameter pairs can have zero moments and still straddle.

## 4. Scope and next steps

The exact rotation-plus-compensation formula uses true hereditary local optimality via the strict-slack partition principle; no arithmetic, approximate-angle, direction-label or genericity assumption enters. It applies to any minimum hereditary core of any original global optimizer, including a triangle-free one. The finite half-plane test and the repaired bridge pivot are separate useful interfaces for a search over cuts or their Lean formalization. No independent formal replay or external reviewer has been obtained for these new lemmas. They do not imply an unrestricted contradiction: a core can have no bridges, or all its cuts may satisfy the moment obstructions. In particular the positive-density strictly nonunit matching in the original A has not been ruled out. No exact root theorem or canonical submission is claimed.
