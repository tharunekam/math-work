# V8 row feasibility model for five-hole signed templates

This packet reconstructs a necessary row-marginal relaxation for the thirteen-point F161/H5 cases7208 and7210. It includes the seven-destination row cap proved in the eight-row-bound packet, low-source subset bounds, the complete low-source-set convex hull, and hereditary ordinary caps.

An earlier direct zero-objective feasibility attempt was terminated after prolonged numerical search. It produced no certificate. The retained solver uses an explicit nonnegative phase variable and a sixty-second discovery budget. Any exclusion requires the retained BigInt arithmetic check.

## Model equations

Signed vertex degrees are37+s_i, with two exceptional vertices of excess one. The fork totals through a vertex are66-r_i-2h_i. The fork totals through a pair are11-q_ij-2h_ij.

The pair preprocessing starts with -h_ij <= q_ij <= 11-2h_ij and exact sums sum_j q_ij=2r_i. For every deleted set S of size two through six, inclusion-exclusion gives

    q(S)=F(S)+F(complement S)-F+r(S).

Upper ordinary caps give the upper bound on this sum. Nonnegative ordinary counts give F(S)>=-H(S) and the corresponding lower bound. Repeated interval propagation uses only these exact integer inequalities.

Each row variable is the probability of one individual outgoing-row event after averaging under hole and signed-degree automorphisms. All such variables lie in[0,1]. The matrix aggregates individual labelled rows sharing an orbit. Constraints impose row normalization, exact vertex forks, pair fork intervals, opposite-arc exclusion, triple capacity, hereditary induced caps, signed clone inequalities, and the hole-sensitive5F-H bound800.

A hole-free subset has a blank pseudoforest, giving an arc lower bound C(k,2)-k. For every induced subset U, vertices with at most one outgoing neighbor inside U form a set L whose every four-set contains a designated hole. The model computes the largest such L by exact subset dynamic programming and requires at least |U|-max|L| sources of two or more arcs.

The full thirteen-point low-source-set polytope has one variable for each admissible L. Its variables sum to one and reproduce the vertex low-row marginals. Both target cases have427 admissible sets, consisting of378 masks of size at most three and49 masks of size four.

## Numerical discovery and exact replay

The simplex engine derives from the MIT-licensed IanManske/YALPS source blob bed72eac43c275ccfa47662750894630b4626ca4. The adaptation removes TypeScript annotations and imports, returns the failed row index, and adds a pivot counter and time budget. The license is included.

The wrapper adds a phase variable, creates an initial feasible basis, and minimizes that variable. It extracts a nonnegative integer combination of original rows from a positive optimum. BigInt arithmetic recomputes every column coefficient c_j and the weighted right side R. The certificate is accepted only when

    sum_j min(c_j,0) > R.

This inequality contradicts every vector in[0,1]^n independently of numerical solver status.

The five small positive/negative LP controls pass. The cyclic5/4/4 template with E174,H18,F156 satisfies all17,676 generated positive-control inequalities exactly. These checks support the implementation audit. The combinatorial reductions and matrix interpretation remain explicit proof obligations.

## Commands

    node controls.js
    node run.js 7208
    node run.js 7210

The sources and control receipts were retained through GitHub while the shared native executor was unavailable. Discovery outputs are recorded separately.
