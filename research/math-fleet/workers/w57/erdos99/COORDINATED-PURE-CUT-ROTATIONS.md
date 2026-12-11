# Coordinated pure-cut rotations: positive spanning and angular crowding

2026-12-11 UTC, w57 generation 3. Written mathematics, not independently reviewed or kernel checked. Inputs: FULL-CARDINALITY-MINIMAL-CORE-FACE-BUDGET.md, PURE-CUT-DIAMETER-STRADDLE.md and DIAMETER-PATH.md. Unlike the earlier marked-level contraction, no globally consistent integer direction labels are assumed. All contacts and diameter pairs in this note are on the actual original-coordinate core.

## 1. Joint strict-slack rotation

Let A be a globally diameter-minimizing n-point one-separated planar set of diameter D>1, and H a least-cardinality subset of original sites with the full-cardinality slack-realization property P from PURE-CUT-DIAMETER-STRADDLE.md. Thus arbitrarily close full-cardinality optimizers fix H and have all distances involving outside labels strictly between 1 and D. Its unit graph is connected. Choose r>=1 nontrivial pure cuts (L_j,R_j) of H, j=1,...,r, each with crossing unit vectors all equal to u_j when oriented from L_j to R_j. Assume their sets of crossing unit edges are pairwise disjoint. This holds for distinct exterior-to-exterior rhombus tracks in the previously written planar track construction. Write v_j=J u_j, with J rotation by pi/2, and f_j=1_{R_j}.

Orient each original diameter pair e=(p,q) arbitrarily, write w_e=q-p, s_ej=f_j(q)-f_j(p) in {-1,0,1}, and let I_e={j:s_ej!=0}, r_e=|I_e|. Assume the strict projection condition

    w_e dot (s_ej u_j) > r_e    for every e and j in I_e.                  (1)

A sufficient condition is that, for each e,j crossing, the angle of s_ej u_j with w_e is at most alpha<pi/2 and r<D cos(alpha). The following matrix has one row per original diameter pair:

    L_ej=s_ej (w_e dot v_j).

Then its rows positively span R^r; equivalently the only a in R^r with L a<=0 is a=0. In particular at least r+1 distinct nonzero diameter rows are necessary, and L has column rank r. Orientation of e does not affect either L or (1).

Proof: Assume a!=0 and L a<=0. Choose a common epsilon in (0,1) sufficiently small that (1-epsilon) w_e dot(s_ej u_j)>r_e for all the finitely many crossing entries in (1). For each site p in H prescribe

    p(t)=p+sum_j f_j(p) [ t a_j v_j - (1-epsilon)t^2 a_j^2 u_j/2 ].

For every original unit edge crossing cut j and no other cut, its new squared length, regardless of orientation, is

    1 + epsilon a_j^2 t^2 + (1-epsilon)^2 a_j^4 t^4/4.

Thus it strictly lengthens if a_j!=0, otherwise stays exactly unit. Every other original unit pair stays unit. No original nonunit pair can become unit for sufficiently small t, by finiteness and its initial strict slack.

For e write V_e=sum_j s_ej a_j v_j, U_e=sum_j s_ej a_j^2 u_j. Its displacement change is t V_e - (1-epsilon)t^2 U_e/2. The squared length variation is

    2t L_e a + t^2 (|V_e|^2-(1-epsilon) w_e dot U_e)
         -(1-epsilon)t^3 V_e dot U_e + (1-epsilon)^2 t^4 |U_e|^2/4.

By Cauchy-Schwarz, |V_e|^2 <= r_e sum_{j in I_e} a_j^2 (the v_j need not be parallel). If e crosses at least one cut with a_j!=0, its quadratic coefficient is STRICTLY negative by the choice of epsilon. Since the linear coefficient is nonpositive, e strictly shortens for sufficiently small positive t. If e crosses no such cut, both V_e and U_e vanish identically and its diameter is unchanged. A common t works for all pairs.

Apply the deformation to H within any sufficiently close P-realization, with all other labels initially fixed. Choose t small enough to preserve all strict slacks, including those involving outside labels. If all diameters shorten, this contradicts original global optimality directly. Otherwise this is another full-cardinality optimizer. Its unit components on H are precisely the components after deleting the contact edges of every cut with a_j!=0, independently of t and of the initial P-realization. There are at least two components because at least one nontrivial cut is deleted and no other contact edge crosses that cut. On each resulting component all f_j with a_j!=0 are constant, so the component underwent a common translation. The established component-translation reduction fixes the unique diameter-spanning unit component C in its current translated position and removes any cross-component diameters; all other components then have only strict diameter slack and can be slightly dilated to remove their unit contacts. Translate the entire configuration back by minus the common displacement of C. It fixes original C, makes every pair involving an outside label strict, and can be made arbitrarily close to A. C is a proper subset of H independent of the tolerance. This contradicts minimality of H.

Hence no nonzero a satisfies L a<=0. The standard finite convex separation criterion says zero is in the interior of the convex hull of the rows (zero rows do not affect this property). Consequently the nonzero rows span R^r and admit a strictly positive linear combination equal to zero, and there must be at least r+1 nonzero rows. This is a simultaneous condition, not just the individual angular straddles.

## 2. Rank and local Hall-type consequences

The theorem also applies to every nonempty subset J of the selected cuts: its r_e is no larger, so (1) is preserved. Thus the number of distinct diameter pairs e having some nonzero L_ej for j in J is at least |J|+1. Pairs orthogonal to every tangent v_j they meet cannot count toward this budget.

For the special case of parallel cuts, choose the orientations so all u_j=u and v_j=v. Let b be the number of distinct signatures (f_1(p),...,f_r(p)) of original diameter terminals, and let h be the number of connected components of the diameter graph after contracting equal signatures (keep isolated signature vertices). The signed incidence matrix S=(s_ej) factors through the ordinary oriented incidence matrix of this contracted graph, with rank at most b-h, even when there are loops. Since L=diag(w_e dot v) S, the theorem yields

    r <= rank S <= b-h.                                                   (2)

The same bound uses the graph with diameter edges w_e dot v=0 omitted before computing h. For nonparallel cuts, the analogous simple bound is r<=2(b-h), using the two coordinates of block velocities. These are necessary conditions under (1), not sufficient conditions for local or global optimality.

## 3. A narrow angular sector cannot support many complete pure cuts

Suppose a collection of distinct pure cuts with pairwise disjoint contact-edge sets can be oriented so that ALL their crossing original diameter vectors lie in one angular interval I of width alpha<pi/2. For each cut the strict pure-cut straddle theorem applies: its u_j lies strictly between crossing extreme diameter directions, hence inside I. Thus every crossing projection w_e dot(s_ej u_j) >= D cos(alpha) in any orientation of e.

For completeness, distinct oriented diameter displacement vectors are at distance at least one. Indeed for two pairs (p,q),(a,b), put u=p-a and v=q-b. The two cross lengths |q-a|,|b-p|<=D imply u dot v<=0 by adding the squared inequalities |(q-p)+u|^2<=D^2 and |(b-a)-u|^2<=D^2. Hence |(q-p)-(b-a)|^2=|v-u|^2>=|u|^2+|v|^2. For distinct ordered pairs at least one nonzero difference has length >=1. Distinctness of vectors follows as well. On the radius-D circle their angular separation along an interval of width <pi is at least 1/D, since chord length is at most arc length. Therefore the number k of distinct oriented original diameter pairs with direction in I is at most floor(D alpha)+1. An unoriented diameter pair occurs at most once in I.

If k<D cos(alpha), there are at most k-1 cuts in the collection (if k=0, none). Otherwise choose any k cuts; their r_e<=k<D cos(alpha) guarantees (1), so the joint rotation theorem demands at least k+1 distinct supporting nonzero diameter rows, impossible since at most k diameter pairs can meet these cuts. For example at D>=160 and alpha=10/D, k<=11<D cos(alpha), by cos x>=1-x^2/2. There can be at most 10 such cuts. More generally for alpha<=pi/6 and D>=4 one has D alpha+1<D cos(alpha).

This is a restriction on the COMPLETE sets of crossing diameter directions, not just the directions of the track unit edges, not merely the existence of two nearby bracketing diameter vectors, and not the near-rhombus diagonal directions. In particular a family of Omega(D) nearly parallel exterior tracks must either have broad crossing diameter-direction support or have its crossing supports spread across many narrow angular intervals. A sufficient geometric hypothesis for the narrow case is that for each track one of its terminal blocks has all its outward diameter directions in I; this uses the original terminal labels and their actual diameter partners.

## Scope and next obligation

This is a new coordinated second-order deformation criterion conditional on (1). The scalar expansion and projection budget do not assume exact triangular-lattice coordinates. The minimality step uses genuine fixed-cardinality global optimality via property P and the previously established component-translation reduction, not global optimality at cardinality |H|. It neither establishes (1) for arbitrary track families nor shows that the positive-density nonunit matching forces the complete crossing diameter sectors to be narrow. Defect-to-exterior and off-core alternatives remain open. No unrestricted exact triangle or native Lean acceptance is claimed. A useful next test is to extract narrow-support exterior cuts from the macroscopic grid or show that their necessary broad support contradicts the existing strip and terminal-gap budgets.
