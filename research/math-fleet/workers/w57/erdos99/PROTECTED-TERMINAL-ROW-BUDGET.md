# Protected terminal budget from the verified row inequality

w57 generation 3, 2026-12-10 UTC. Written mathematical consequence, not a new Lean-checked theorem. Inputs: DIAMETER-COUNT.md (native row/chord chain and dominated selection), PINNED-PRUNING-AND-ANCHOR-INJECTION.md, STRADDLED-TERMINAL-PEELING.md. No assumption of global lattice alignment.

**Theorem.** Let A be any original n-point planar one-separated triangle-free global diameter optimizer with diameter D>2. At least ceil(D)-2 distinct ORIGINAL diameter endpoints have at least two ORIGINAL exact unit neighbors. More precisely there is a same-cardinality triangle-free optimizer B with unit and diameter edges subsets of A on the same labels, whose positive-unit-degree graph S is connected, contains every diameter edge, and has the following budget. Let t be its number of diameter edges, T its diameter endpoint set, L its number of degree-one unit-contact terminals, and K the connected unit graph obtained from S by deleting those L terminal leaves. If b_K is its outer boundary walk length (counting both traversals of every exterior bridge), then

    t >= L + b_K/2 >= L + diam(K) >= L + D - 2,
    |T|-L >= b_K/2.

In particular, even if many leaf terminals are straddled, the surviving diameter skeleton cannot consist only of leaf terminals. The result strengthens the previous bound on the surviving chord count by charging one entire diameter edge credit per leaf terminal. The protected endpoints and their two contacts transfer to the original A by inclusion of labels; no assertion that positions of B equal those of A is required.

## Proof

Use precisely the dominated optimizer selection of DIAMETER-COUNT.md: first remove cross-component diameter edges by the vector-preserving component translation, then minimize the sum of the numbers of unit and diameter edges over all feasible same-cardinality labeled realizations whose active edge sets are subsets of that input's. Global optimality and separation are preserved, so B is a genuine optimizer at the original n. The native chord-count proof gives connectedness of S, the inclusion of every diameter in S, and the row inequality

    2s <= m+t+2,

where s=|S| and m is the number of unit edges of S. This use of the row inequality requires the dominated contact-minimal selection; it is not asserted for an arbitrary outcome of the earlier pinned pruning process. All diameter endpoints have a positive unit degree. In particular S is connected and has diameter D. Triangle-freeness is inherited from A.

For any diameter terminal x with one unit neighbor, that neighbor cannot itself be a degree-one unit vertex: otherwise those two vertices form an isolated component of S, whereas a connected S of diameter D>2 has more than two vertices. Thus none of the L leaf deletion edges coincide and each removed vertex has its unique neighbor in K. Removing these leaves does not disconnect the remaining vertices (a simple path between remaining vertices cannot visit a leaf internally). K is nonempty, with s'=s-L vertices and m'=m-L unit edges. It is one-separated, planar and triangle-free.

Choose a diameter pair p,q of B. Each endpoint lies in S; replace a deleted endpoint by its unique unit neighbor, and keep an undeleted endpoint fixed. The two replacements p',q' lie in K and satisfy |p'-q'| >= D-2 by the triangle inequality. Since D>2, K has at least two vertices. More generally its diameter is at least D-2. Apply the outer-face edge bound from DIAMETER-COUNT.md to K:

    m' <= 2s'-2-b_K/2.

Indeed every bounded face has boundary length at least four, and Euler's formula and double counting give the inequality. An extreme pair realizing diam(K) is exposed and lies on the outer walk. Its two complementary walks each have total unit-edge length at least diam(K), so b_K >= 2 diam(K); this also covers a two-vertex graph and bridges. Substituting s=s'+L and m=m'+L into the row inequality gives

    2s'+L <= m'+t+2 <= 2s'+t-b_K/2.

Therefore t >= L+b_K/2. The standard planar diameter graph edge bound t<=|T| (already used in PINNED-PRUNING-AND-ANCHOR-INJECTION.md) gives the second displayed inequality. Since |T|-L is integral, it is at least ceil(D)-2. Each of these protected terminal labels has a diameter edge and two distinct unit edges in B, hence the same edge labels in A. This proves the theorem for the original A.

## Stronger graph-distance form and independent consequence

The published Eppstein triangle-free penny graph bound (Theorem 2, JGAA 22 (2018), cited in DIAMETER-COUNT.md) gives m' <= 2s'-2-d_K for graph diameter d_K. The same substitution gives |T|-L >= t-L >= d_K. This can improve the Euclidean D-2 budget for a long winding contact skeleton. It requires the connected triangle-free unit graph K, not an assertion that K is a global optimizer of smaller cardinality.

In fact for ANY distinct x,y in K, both complementary outer walks between exposed x,y have length at least |x-y|; the row budget therefore controls perimeter as well: perimeter(conv K) <= b_K <= 2(|T|-L). The first inequality follows because projection variation of a closed polygonal walk containing the convex hull vertices is at least twice the width in each direction; integrate over half a circle, or shortcut to the convex hull order. Every original terminal of B lies within distance one of K, so conv(T) is contained in conv(K)+ closed unit disk. By monotonicity of convex perimeter and the parallel-body perimeter formula, perimeter(conv T) <= 2(|T|-L)+2pi. These are perimeter estimates on B only, not on the original coordinates.

## Bootstrapped width and perimeter: a linear improvement above D

In fact for D>=160 the original protected-terminal count is at least ceil(1.14 D - pi), and the selected B has t>=1.14 D diameter edges.

Use T, t, S and K from the main theorem. The proof of the width bound in DIAMETER-COUNT.md applies to the t chords of B (all internal to S). In every direction the width of conv(T) is at least D sin(a), where a=(t-1)/(2D), with 0<=a<=pi/2. Indeed the 2t distinct oriented diameter vectors are one-separated and occur in antipodal pairs on the radius-D circle. If the projection width is W<D, one of the two allowed antipodal arcs contains t chosen vectors, so 2D arcsin(W/D)>=t-1. The upper bound a<=pi/2 holds also when W=D by the one-separated circle arc count on any half-circle. No assumption on the directions of non-diameter pairs is needed.

Orient projection coordinates so that theta=0 is the direction of one diameter of B. In that direction and every rotated direction, the width W_T(theta) is at least D|cos(theta)| from this pair, in addition to the uniform lower bound D sin(a). Thus

    integral_0^pi W_T(theta) dtheta
        >= D integral_0^pi max(|cos(theta)|, sin(a)) dtheta
        = 2D (cos(a)+a sin(a)).

The last identity follows by splitting the first quadrant at pi/2-a and using symmetry. Define F(a)=cos(a)+a sin(a). For a in [0,pi/2], F is nondecreasing, since F'(a)=a cos(a)>=0.

For any closed polygonal walk of total length b that contains all convex hull vertices of a finite set, the total variation of its projection in direction theta is at least twice that set's width. Integrating this inequality gives b>=integral_0^pi W(theta) dtheta, since each segment of length d has integral projected absolute length 2d. This applies to the outer walk of S and to that of K, including repeated bridge traversals. As T is in S, its outer length b_S is at least 2D F(a). The native row inequality and triangle-free exterior edge bound give t>=b_S/2. Also T is in the closed unit neighborhood of K, so W_K(theta)>=W_T(theta)-2 for every theta. Using the main theorem's stronger row budget now gives

    t >= D F((t-1)/(2D)),
    |T|-L >= t-L >= b_K/2 >= D F((t-1)/(2D))-pi.       (W)

These estimates are on the selected same-cardinality optimizer B. The protected label count still transfers to the ORIGINAL A.

Here are explicit nonasymptotic constants, requiring no floating-point claims. For 0<=x<=1 the usual Taylor inequalities cos x>=1-x^2/2 and sin x>=x-x^3/6 give F(x)>=1+x^2/2-x^4/6. The rational lower bounds at x=49/100, 55/100 and 56/100 are strictly greater than 111/100, 227/200 and 57/50, respectively (direct cross multiplication). Start with t>=D. For D>=160, a>49/100. The first inequality in (W) and monotonicity give t>1.11D. Hence a>0.55, giving t>1.135D. Hence a>0.56, giving F(a)>1.14. Applying both inequalities of (W) proves the stated improvement: t>1.14D, |T|-L>1.14D-pi. In particular the integer lower bound ceil(1.14D-pi) is valid. The bootstrapping is finite, not a fixed-point assumption.

This is an unconditional improvement of the protected boundary population, not a new estimate on the original interior near-unit triangles. It changes the conditional matching below to at least (1.14D-pi-O(D^(2/3)))/10 for fixed C.

## Quantitative two-contact consequence without an unproved tangent estimate

Fix one unit triangular lattice phase Lambda, and let e<=1/40 be the alignment error for the ORIGINAL A. A site is aligned when its distance to Lambda is <=e. For the following asymptotic corollary assume e<=C/D for a fixed C and D sufficiently large.

There are O(D^(2/3)) original diameter endpoints having two aligned unit neighbors. Here is a direct proof of the tangent case to accompany the nontangent argument in TWO-CONTACT-PHASE-EXTENSION.md. Choose lattice labels a,b of the two neighbors y,z. The local lemma shows that their squared distance belongs to {1,3,4}. For 1 or 3, the original endpoint x is within 10e of Lambda; apply ONE-SIDED-NEAR-PHASE-CYCLIC-CHARGING.md at radius 10e<=1/4 to bound all such endpoints by O(D^(2/3)). For 4, write c=(a+b)/2 and u=(b-a)/2, a unit lattice vector. The same local residual computation gives |x-c|<=sqrt(3e). Choose one original diameter partner q(x), and put N=(x-q(x))/D. The diameter support inequalities give N dot (y-x)<=-1/(2D) and N dot (z-x)<=-1/(2D). Substitute y=c-u+error_y and z=c+u+error_z, where each error has norm <=e. Both signs imply

    |N dot u| <= |x-c|+e <= sqrt(3e)+e.

There are just six oriented possibilities for u in the triangular lattice. Thus the direction of N is within arcsin(sqrt(3e)+e) of one of six perpendicular lattice directions (three unoriented axes). Since sqrt(3e)+e<1/2 for e<=1/40, this half-width is at most 2(sqrt(3e)+e). Distinct chosen diameter vectors D*N are one-separated by the crossed-diameter identity from DIAMETER-COUNT.md: their distance is at least that between their distinct starting endpoints. Consequently each of the six arcs of angular length <=4(sqrt(3e)+e) contains at most 1+4D(sqrt(3e)+e) chosen vectors (arc distance bounds chord distance from above). The tangent case has at most 6+24D(sqrt(3e)+e) endpoints, which is O(D^(1/2)) under e<=C/D. Together these prove the claimed O(D^(2/3)) bound. The e=0 case is included by singleton arcs.

By the strengthened width budget, at least ceil(1.14D-pi) protected ORIGINAL terminals have at least two unit neighbors. Discard those with two aligned unit neighbors, and those that are themselves aligned (also O(D^(2/3)) by the one-sided cyclic charging bound at radius e). At least ceil(1.14D-pi)-O(D^(2/3)) distinct original protected terminals remain, each outside the e-neighborhood of Lambda and each with an original exact unit neighbor outside that neighborhood. The graph induced by off-phase sites has maximum unit degree at most five. A maximal matching covers all its positive-degree vertices by closed neighborhoods of its endpoints, of combined size at most ten per matching edge. Therefore there is an ORIGINAL exception-exception exact unit matching of size at least

    (ceil(1.14D-pi)-O(D^(2/3)))/10.

The previous conditional matching in TWO-CONTACT-PHASE-EXTENSION.md subtracted the uncontrolled count of low-degree far terminals; the new row budget eliminates that subtraction. This localizes a linear boundary-contact defect population, rather than merely counting arbitrary off-phase sites. The bound is on exact unit edges, not the separate quadratic-cardinality nonunit near-edge matching. No phase alignment is inferred, and a linear exceptional boundary population remains compatible with current global packing estimates.

## Scope

The principal protected-terminal count uses already checked row/chord ingredients and an elementary written graph deletion argument. It has not been independently reviewed or compiled in Lean as a new statement. The native row count on selected B must not be applied to arbitrary A directly. The graph-distance and perimeter estimates apply to B; the count of distinct protected terminals and their two unit edge labels holds in A. No contradiction with the original positive-density nonunit matching, or proof of the unrestricted exact triangle statement, is claimed. Next: exploit these unavoidable two-contact boundary vertices and their off-phase unit neighbors, instead of trying to eliminate every singly anchored terminal.
