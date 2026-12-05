# An unconditional four-thirds terminal ratio for subpolynomial high spheres

Let n tend to infinity through arbitrary principal levels and let H_n,P_n denote the last and penultimate sphere sizes of the registered signed group. If H_n grows unboundedly with H_n=n^{o(1)}, then

    limsup H_n/P_n ≤ 4/3.

The same bound holds for the true projective terminal spheres. More generally, if H_n≤n^{η+o(1)} with H_n→∞, then

    limsup H_n/P_n ≤ 4 φ^η/(5−2φ^η)

when the denominator is positive. This strengthens the unrestricted Fibonacci ratio through η<log_φ(√5/2). For an arbitrary growing subpolynomial projective upper tail U_d with selected sphere F and preceding sphere P one has 4P+|U_d|≥4F−o(|U_d|). The same asymptotic inequality holds for the original signed spheres and signed superlevel. No connectedness, matching, or bounded-rank assumption is imposed. Ratios exceeding one remain possible under these estimates.

## A local finite potential at every size

Use the 400 signed-flag states of the *projective* four-color geometry from twenty-five-point-upper-tail-descent.md: colors 0 away, 1 in the right exterior N, 2 in F, 3 strictly deeper. Translation-neighbor label 4 indicates a selected high with no rotation predecessor. An exterior point cannot have two such marked translation children. For one rotation pair (a,b), put W=4(C(a)+C(b))+H(a)+H(b), where C is +1 on 1, −1 on 2 and zero otherwise, and H is one on colors 2,3. Summed over the whole contour this is 4|N|−4|F|+|U|. In the terminal case omit color 3.

There is an integer potential p on *all* 400 states, taking values between −2 and 6, with p=0 on empty states with incoming neighbors of colors 0 or 1. For every legal rooted native-face move with two child states i,j,

    p(z) ≤ W(z)+p(i)+p(j).

To verify the claim, initialize every state to 6 except the empty boundary states at zero; iterate replacement by the minimum of its old value and all right-hand sides. Both full and terminal systems reach equality in four passes. This finite potential bounds even states that have no all-zero finite completion. A separate Boolean presence flag and the least finite-tree recurrence show the sharper bound 4|N|−4|F|+|U|≥6 for every nonempty integral finite contour. This latter check reaches a fixed point in five passes.

Across a single cut rotation pair, give its two input states from the two ends of the corresponding cubic edge, allowing the dart order to reverse. Their incoming translation neighbors together must make both dart constraints legal. Exhausting these local options gives

    p(left)+p(right)−W(pair) ≤ 10 generally, and ≤8 at the terminal sphere.

The finite-state executable verifies every local step, both cut bounds, and the nonempty tree minimum. It also describes a tight two-step terminal pump: in its transition order the root reaches state 152 with sibling 235; the cycle takes 152→239 with sibling 256 and 239→152 with sibling 6. Every cycle adds eight highs and six exterior points. The finite base and endcaps supply (16+8j,14+6j) as actual legal integral colorings at every j≥0. This attains the limit 4/3 for the local coloring constraints. Those finite colorings are not asserted to be actual distance spheres.

## Summation over a finite quotient

The trivalent native-face graph has one vertex for each native six-face and one edge for each rotation pair shared by two faces. It is the congruence quotient of the trivalent Bass–Serre tree of PSL₂(Z). Mark every active edge, meaning a rotation pair with at least one nonzero dart color. Use the subgraph with exactly the active edges and their incident vertices; inactive connections between its vertices can be regarded as boundary slots because their dart values and potentials are zero (a zero-color dart cannot neighbor a high). Write b for the sum of its graph cycle ranks.

In each connected component choose a spanning tree and enter it across an inactive boundary edge. A boundary exists unless the component is the entire cubic graph, excluded when |U|=o(n³) since |N|≤3|U|. Rooted iteration over its faces counts each spanning-tree rotation pair once; internal child potentials cancel their parent appearances. Every cut non-tree edge appears in two boundary slots, with exactly the cost bounded above. Restoring its actual pair weight proves

    4|N|−4|F|+|U| ≥ −10 b,
    4|N|−3|F| ≥ −8 b at the last sphere.

The cubic graph has girth γ≥(2/log φ)log n−O(1). In an oriented nonbacktracking circuit of length ℓ, the turns give a cyclic product of ℓ positive modular matrices L=T or R=ST⁻¹S⁻¹ (up to simultaneous signs). The ordered starting edge returns to itself, whose directed stabilizer is trivial. Thus this is a principal relation in the projective quotient. A mixed positive word is hyperbolic, and its norm is at most φ^ℓ, while any hyperbolic principal matrix has norm at least n²−O(1). If all turns agree, it is a parabolic power with length at least n. These exhaustive cases give the girth bound.

Let M be the number of vertices in the union of the nonempty 2-cores of the active graph. Its number of components is at most M/γ. The average degree in these cores is at least two. The Alon–Hoory–Linial irregular Moore bound gives average degree at most 1+exp(log M / floor((γ−1)/2)). Therefore

    b ≤ M/2 · (exp(log M / floor((γ−1)/2))−1) + M/γ.

Only components with cycles occur in M, and their core vertex count is at most their active edge count. Every high has its rotation mate in U∪N. At least |U|/2 pairs thus have both darts active. Consequently M≤|N|+|U|/2. If U is subpolynomial, then |N|≤3|U| and b=o(|U|). The general comparison follows since P≥|N|. For the polynomial terminal specialization write x=|N|/|F| and s=φ^η, so b≤(x+1/2)|F|(s−1)/2+o(|F|). The terminal bound gives 4x≥3−4(x+1/2)(s−1)−o(1), or x≥(5−2s)/(4s)−o(1).

Finally the signed superlevel at each radius has size twice its projective counterpart plus a split count between zero and four; the exact sign-switch proof gives the same bounded additive error between twice the projective and true signed spheres. An unbounded signed last sphere must occur at the projective diameter as well, since beyond that diameter there are only split fibers. These observations transfer the results to the registered group. At η=0 any bounded-size subsequence also satisfies the 4/3 ratio eventually by the separate signed integral marked-fiber certificate: all its bounded shapes lift, their split locations lie on a single integral signed translation line, and 4|N|−4|F|+|U|≥12 for each nonempty component. The growing-subpolynomial conclusion above does not need that additional certificate.

The irregular Moore bound is Theorem 1 of Noga Alon, Shlomo Hoory and Nathan Linial, The Moore Bound for Irregular Graphs, Graphs and Combinatorics 18 (2002), 53–57, DOI 10.1007/s003730200002. The congruence norm estimates, local fork and sign comparison are proved in the W03/W248 structural files.

In the displayed finite-quotient inequalities one can add 6C to the right-hand side, where C is the number of nonempty tree components of the active native-face graph. Apply the nonempty integral bound separately on those components and the cut bound only on components containing cycles. In particular a terminal comparison with 6C≥|F|+8b actually descends, at any level where the local fork and proper-support conditions hold. This condition permits an unbounded number of points and an unbounded number of surviving cycles.

The exact executable, including the constructive sharpness witness and the signed marked-fiber computation, is geometry/unbounded_contour_potential.js at b6da4bd0cc57f2b5733b8267aefed322ef4608ba. The proposed stock-Lean certificate for the local inequalities and arbitrary cut induction is geometry/UnboundedContour.lean at 6c1236042e971f5aab2dc73675c7dbb431b10b95. Its separate compiler receipt must be consulted for formal verification status.
