# Projective diameter directions force a large exterior phase budget

2026-12-08 UTC; w57 generation 2. Written mathematics only; not independently reviewed or Lean-verified. Inputs: EXACT-TWO-PHASE-FLEX.md, INDEPENDENT-PHASE-LOCKING.md, DIAMETER-COUNT.md, DIAMETER-PATH-PHASE-LOCKING.md. This removes the terminal graph-stretch and projected-packing assumptions from a quantitative necessary condition for exact two-phase splitting, NOT from a full no-flex theorem.

## 1. General closed-walk projection inequality

Let X be a finite planar one-separated placement of diameter D>1, with an additive splitting x=A_x+B_x on its active unit and diameter pairs. A row is colored A if its B increment is zero and B otherwise (its A increment is zero). The two colors are disjoint. Suppose a closed walk W of original unit edges visits every endpoint of every diameter row under consideration. Write L_i for the number of occurrences of color i among the edges of W, and k_i for the number of distinct unordered diameter rows of color i. Assume k_i>0. Walks may revisit vertices and edges. No projected separation, planarity, injectivity, diameter bound, or triangle-free condition is required for the projected coordinates.

Each projected walk is a closed polygonal walk of total length L_i: opposite-color steps collapse and own-color steps have length one. Let P_i be its finite set of visited phase coordinates. For an unoriented direction e(theta)=(cos theta,sin theta), theta in [0,pi], write w_i(theta) for its projection width. The total variation of the scalar projected walk is at least 2w_i(theta), since it is closed and visits both its maximum and minimum. Integrating over theta, every own-color unit edge contributes integral 2 (integral over any half circle of |cos| is 2), hence

    L_i >= integral_0^pi w_i(theta) dtheta.

For each color-i diameter displacement D e(phi), both of its endpoints occur on the projected walk and their projected-coordinate difference is exactly the original diameter vector. Thus

    w_i(theta) >= D max_{phi in Phi_i} |cos(theta-phi)|,

where Phi_i is the set of its unoriented diameter directions. These directions are distinct: distinct oriented diameter displacements of a one-separated configuration differ by at least one, as proved in EXACT-TWO-PHASE-FLEX.md section 3. This also applies to either choice of sign, so any two distinct projective directions have circular separation at least delta=2 asin(1/(2D)) on the circle of circumference pi.

Order Phi_i circularly and let g_1,...,g_{k_i} be the gaps, summing to pi (for a singleton the sole gap is pi). On a gap of length g the distance to the closest projective direction is min(s,g-s) for s in [0,g]. Since that distance is in [0,pi/2], the integral of the maximum absolute cosine over this gap is 2 sin(g/2). Consequently

    L_i >= 2D sum_j sin(g_j/2).                                  (1)

In particular L_i>=2D; in fact it is an integer at least 2 ceil(D), by projecting the two complementary walk segments between a diameter pair's endpoint occurrences, each needing at least ceil(D) own-color traversals. Equation (1) captures additional cost for spread-out diameter directions.

## 2. Count-only bound and its finite/asymptotic consequences

All gaps are >=delta, even for k_i=1. Put a=delta/2=asin(1/(2D)). The function sin(g/2) is concave on [0,pi]. With sum pi and minimum delta the feasible gap simplex has vertices with k_i-1 gaps equal to delta and one gap pi-(k_i-1)delta. A concave function on this simplex is at least the minimum of its values at vertices (express the point as a convex combination). Therefore (1) implies

    L_i >= 2D[(k_i-1)sin(a)+cos((k_i-1)a)]
         = k_i-1+2D cos((k_i-1)a).                               (2)

Now select a triangle-free global optimizer at cardinality n minimizing the sum of all active pair counts among triangle-free global optimizers. Use the connected active unit skeleton S with all diameter endpoints, as in DIAMETER-COUNT.md. Let s=|S|, m=#unit rows, t=#unordered diameter rows, L=exterior unit boundary-walk length (bridges counted twice). The previously established row and planar face bounds on this selected optimizer are 2s<=m+t+2 and m<=2s-2-L/2, hence L<=2t. Each diameter endpoint is an exposed hull vertex and occurs on this exterior walk. Apply the general lemma with W this walk. If both additive phases are nonempty on active rows, each has diameter rows by the independent phase substitution argument; write their diameter counts k_A,k_B>0, k_A+k_B=t. Since L=L_A+L_B, (2) and L<=2t yield

    t+2 >= 2D[cos((k_A-1)a)+cos((k_B-1)a)].                     (3)

Also L>=4 ceil(D), so t>=2 ceil(D). No terminal stretch bound or projected packing condition is used. By the projective separation of all t directions, t delta<=pi for t>=2. Thus (k_A-1)a+(k_B-1)a=(t-2)a<=pi/2. Concavity of cos on [0,pi/2] gives a lower bound for the right-hand sum at the endpoints of the segment x+y=(t-2)a, x,y>=0. In particular,

    t+2 >= 2D[1+cos((t-2)a)].                                    (4)

This is a necessary finite numerical condition for the existence of two nonempty phases on the selected optimizer. It is not asserted on every original optimizer without the row and exterior hypotheses.

For any such sequence with D tending to infinity, t/D is bounded above by pi+o(1) (from t delta<=pi) and below by 2. Take a subsequence tending to the liminf c. Since D a tends to 1/2, divide (4) by D to get c>=2(1+cos(c/2)). On [2,pi], f(c)=c-2(1+cos(c/2)) is strictly increasing, negative at 2 and positive at pi. Hence

    liminf t/D >= c_* = the unique root of c=2(1+cos(c/2))
                  = approximately 2.56685748349.

The decimal is illustrative, not part of the exact result. This exceeds the prior t>=D bound for general triangle-free optimizers, and excludes a nontrivial exact splitting on the selected optimizer whenever t/D is bounded below c_* by a fixed positive amount for large D.

If k_A/t tends to rho in [0,1] and t/D tends to c, the sharper (3) gives

    c >= 2[cos(rho c/2)+cos((1-rho)c/2)].

For asymptotically balanced phases rho=1/2, this requires c>=c_bal where c_bal is the unique root of c=4 cos(c/4) in [2,pi], approximately 2.95634053286. Actual angular gaps give the stronger bound 2t>=2D sum_{i,j} sin(g_{i,j}/2) from (1). These are finite checks on proposed flexes; they do not require knowing shortest unit paths.

## 3. Independent saturation observation

If the two colors' unoriented diameter directions become individually dense in the projective circle (max gap tends to zero in each), (1) gives L_i >= (pi-o(1))D for each. This follows from sin(g/2)/(g/2) tending to 1 uniformly over those gaps. The row bound then forces t/D>=pi-o(1), while projective separation gives t/D<=pi+o(1). Hence t/D tends to pi and L/D tends to 2pi. The combined oriented diameter vectors must asymptotically saturate their circle separation in mean: the total surplus over minimum angular gaps, divided by the full circle length, tends to zero. More explicitly the sum over the 2t oriented circular gaps of (gap-delta) equals 2pi-2t delta=o(1), and each term is nonnegative. This does not establish exact tight adjacency or exact equality for any individual gap.

## 4. Remaining gap

The prior exact endpoint-rate deformation provides this additive splitting on a contact-minimal selected counterexample only IF a suitable nonrigid weak velocity with the endpoint-rate hypotheses exists. Neither existence of that weak velocity nor an upper bound t/D<c_* follows from the current near-triangle theorem. The ordinary separation upper bound pi leaves a genuine gap, including the balanced case. This work identifies a more restrictive target for a future diameter-count or boundary estimate, and does not exclude the original positive-density nonunit matching, prove exact triangles in every original optimizer, or supply a Lean/native receipt. No official submission.
