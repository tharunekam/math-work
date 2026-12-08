# Multiphase obstruction, incompatible binary splittings, and finite rotation windows

2026-12-08 UTC, w57 generation 2. Written mathematics only; not Lean-verified or independently reviewed. Inputs: PHASE-PERIMETER-BUDGET.md, INDEPENDENT-PHASE-LOCKING.md, DIAMETER-PATH-PHASE-LOCKING.md. Conditional strengthening on a selected contact-minimal triangle-free optimizer; not the original universal triangle statement.

## 1. At most two independent additive phases

Let X be a one-separated planar configuration of diameter D>=4. U,T are its unordered exact unit and diameter rows, t=|T|. Assume there is a closed unit walk W visiting every diameter endpoint, with length L<=2t (the earlier written exterior and row bounds for the selected contact-minimal triangle-free optimizer). Suppose x=sum_{i=1}^p A_i(x) with each active edge assigned to exactly one phase i, its other coordinate differences zero. Count only nonempty phases, having at least one active row.

If X minimizes total active pair count among triangle-free global optimizers of its cardinality, every nonempty phase has a diameter row: otherwise dilate just that phase by 1+eta for small eta>0. Its unit rows strictly increase, other active distances are fixed, all inactive strict inequalities persist by finiteness, and no new unit triangle appears. Either diameter decreases or another optimizer with fewer active pairs results. If all distances exceed one, scaling down strictly improves diameter. Both contradict selection. This reasoning only needs contact minimality to ensure every phase has a diameter row; the count below also applies with that and the walk bound assumed explicitly.

Write k_i>=1 for the phase diameter count, L_i for the phase unit-walk incidence count, a=asin(1/(2D)). The proof in PHASE-PERIMETER-BUDGET.md applies to each projection separately: the projected walk has length L_i, contains all own-phase diameter displacements, and their projective angular spacing is at least 2a by separation of original oriented diameter vectors. Integrating projection widths and minimizing the concave angular-gap sum gives
    L_i >= k_i-1+2D cos((k_i-1)a).
Here sum k_i=t and sum L_i=L. If p>=3 then t>=3 and the full set of projective directions satisfies t(2a)<=pi, so t<=pi D. Put x_i=(k_i-1)a and S=sum x_i=(t-p)a<=pi/2. For nonnegative x,y with x+y<=pi/2, concavity of cos gives cos(x)+cos(y)>=1+cos(x+y) by minimizing over the interval of fixed sum. Iterating, sum cos(x_i)>=p-1+cos(S)>=p-1. Consequently
    2t >= L >= t-p+2D[p-1+cos(S)],
    t >= (2D-1)p-2D >= 4D-3.
But D>=4 gives 4D-3>pi D, a contradiction. Thus p<=2, with the sharper finite necessary inequality t+p>=2D[p-1+cos((t-p)a)]. No projected separation, packing or graph stretch is assumed.

## 2. Two inequivalent binary splittings must cross and cannot refine

Under Section 1's hypotheses (including the condition for every nonempty phase of every splitting, supplied by contact minimality), orient the active graph G on original sites arbitrarily. Its original vector cochain is d(e)=x_head-x_tail. For a subset C write d_C=d on C and zero otherwise, with reversed traversal negating the vector. C is integrable if d_C sums to zero on every closed walk, equivalently it is a difference of vertex potentials: integrate on a path from each component root using closed-walk path independence. A partition into integrable cells is exactly an additive splitting: integrate each cell and choose constants at each root so the potentials sum to the original coordinate. Isolated vertices cause no problem. Conversely, phase potentials telescope.

Suppose two nontrivial binary splittings C|C^c and E|E^c are distinct even after exchanging labels. Their refinement has at least three nonempty cells among C∩E, C∩E^c, C^c∩E, C^c∩E^c. If any cell is empty, all cells are integrable: the row and column sums are the exact cochains d_C,d_C^c,d_E,d_E^c, so starting with a zero cell each other cell is expressed by differences of exact cochains. This makes a forbidden three-phase splitting. If all four cells are nonempty and any one is integrable, the same row/column identities force all four to be integrable, making four phases. Hence all four cells must be nonempty and NONE of their cochains is exact. This gives a finite obstruction on simultaneous exact binary flexes; arbitrary flexes need not admit such splittings.

## 3. Short-cycle criterion for uniqueness

Assume original triangle-freeness. In every binary splitting opposite edges of a simple unit four-cycle have the same color (a mixed cycle has two canceling opposite pairs); every simple unit five-cycle is monochromatic (a mixed pentagon has a zero-sum triple of unit traversals, two consecutive, giving an original unit triangle). These are the proofs of DIAMETER-PATH-PHASE-LOCKING.md. An intersection cochain of two splittings thus has zero sum on either type of cycle: in a four-cycle where at least one splitting is mixed the intersection is a union of canceling opposite pairs, and in the monochromatic case empty or the full cycle.

A closed walk with one diameter traversal and at most ceil(D)+1 unit traversals is monochromatic for every splitting: the diameter color needs >=ceil(D) unit traversals and any other color needs at least two to sum to zero. Thus every intersection cochain sums to zero on this walk as well.

If the real oriented cycle space of G is generated by simple unit four- and five-cycles and such short one-diameter walks, all intersection cochains are exact by linearity. Section 2 gives at most one nontrivial binary splitting up to phase exchange. A sufficient condition is that the unit graph is connected on the active vertices, its cycle space is generated by simple unit four- and five-cycles, and each diameter row admits a unit path of length <=ceil(D)+1. To see generation, subtract the corresponding oriented diameter-plus-return-path circulation to remove each diameter coefficient, leaving a unit-only circulation.

More generally if the unit graph is connected on active vertices and two inequivalent splittings exist, either some simple unit cycle of length >=6 has a nonzero intersection sum, or some diameter row has unit-graph distance >=ceil(D)+2. Otherwise all simple unit cycles have zero sum for the intersection (triangles absent; four/five automatic) and each diameter row can be eliminated as above, forcing exactness, contradiction. Neither the generation hypothesis nor the absence of these longer cycles/paths is proved in general.

## 4. Independent bound on the feasible rotation interval

Let both colors have diameter rows and t=k_A+k_B. Suppose the deformation X(theta)=(A_x+R_theta B_x)_x is one-separated and of diameter <=D for every theta in [-u,v], u,v>=0. Original diameter lengths stay D exactly. Distinct labeled diameter rows have distinct projective directions separated by delta=2asin(1/(2D)) at every theta, by applying the original diameter-vector separation lemma to the deformed configuration. No contact-minimality or perimeter hypothesis is needed in this section.

Sort the projective diameter directions cyclically at zero and write g_j for their increasing angular gaps, sum g_j=pi. Let m be the number of gaps between different colors; m is positive and even, with m/2 transitions A-to-B and m/2 B-to-A. Using continuous angular lifts, A is fixed and B increases by theta. For an A-to-B gap, negative theta decreases the directed gap from g_j to g_j-u; it cannot reach zero without coincident directions, forbidden throughout the interval. Therefore u<=g_j-delta. For a B-to-A gap, positive theta decreases it, giving v<=g_j-delta. All other gaps already satisfy g_j>=delta. Summing,
    (m/2)(u+v) <= pi-t delta,
    u+v <= 2(pi-t delta)/m.
The result holds on open intervals by taking limits of closed subintervals. Thus t/D->pi implies the feasible interval width is o(1); with m growing the bound improves. If a mixed gap is tight one side of motion is impossible, while an exact splitting of a contact-minimal optimizer admits both signs locally by strict slack in inactive inequalities. This restricts the range of a same-diameter motion, not a strict-shortening deformation.

## Scope

Sections 1--3 use the earlier written exterior/row bound L<=2t on the selected counterexample; Section 4 does not. No nonrigid endpoint-rate weak motion is established; the short-cycle generation condition is unproved; uniqueness of a splitting is not nonexistence. The original positive-density nonunit matching is not excluded, and the unrestricted exact root remains open. No Lean replay or official submission is claimed.
