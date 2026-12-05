# Ordered cone selections within an initial missing component

Let X be a complex in the original MO364725 problem, of dimension n≥1, on its given vertices V. Partition the original missing n-element faces into finitely many blocks R₁,…,R_b in a specified order. Empty blocks may be dropped. For each i choose a vertex v_i without any requirement that it be the same on Johnson-adjacent missing faces.

Write v=v_i for the current block. Form a signed matrix Q_i with rows the marked missing faces v+r in R_i and with columns every n-set T avoiding v which is either originally present in X or occurs in a strictly *earlier* block. Its entry at (v+r,T) is the ordinary oriented boundary [r:T], with zero when r is not a facet of T. Fixed sign changes at rows and columns implement the vertex-first cone convention.

Choose a subset J_i of the actual columns giving a basis of their own integral image. Select the following actual top simplices.

* Select v+T for every unmarked missing T in R_i.
* Select v+T for every column T in J_i.

Require each selected simplex for i to have no missing n-facet in a strictly *later* block. This is required only of the tops actually selected. Each selected top necessarily has a missing facet in its own block, since the forced unmarked tops have their own missing facet and a basis column is nonzero on a marked target. Hence no selected top is originally present. Selections for distinct blocks are disjoint since the largest block met by each selected top is specified.

**Under these hypotheses the original integral-acyclic complex admits its full registered extension on the same vertices.** In particular a different marking vertex can work on each block within a single connected initial Johnson component, even where selected tops meet earlier blocks and the blocks are not independent. This is a sufficient test. For a flag with intersections across blocks the test makes no claim that these local matrices are necessary.

## Proof by descending filtration

Let z be any ambient integral cycle on the n-element faces. Start at the largest block and process indices downward. At the start of step i the current z is a cycle with zero coefficients on every later missing n-face. There is no restriction on earlier faces.

Take the cone of z at v_i. It has boundary z. On every unmarked T∈R_i, the coefficient of its unique cone top v_i+T is forced if this boundary is to be matched. Use these coefficients for all the first kind of selected tops and subtract their boundaries. For a marked target face v_i+r in R_i, the other summands of the original cone boundary can come only from the old-present and earlier unmarked n-faces T, since its remaining later unmarked coefficients vanish. Thus the remaining vector on marked targets belongs to the integral image of Q_i. Expand in the selected actual J_i basis and use the corresponding tops. These have no unmarked n-facet in R_i. Together the two choices now match the original residual on the entire block. By the avoidance hypothesis the subtraction is zero on every later missing n-face. Subtracting actual boundaries also preserves the cycle equation. This completes the descending construction.

For uniqueness, take a nonzero relation among the chosen tops whose boundary vanishes on all missing n-faces. Choose the largest i with some nonzero coefficient. No earlier top contributes to its block and all later coefficients in the relation are zero. Reading the unmarked n-faces of R_i first forces all chosen unmarked coefficients at i to vanish. The remaining marked equation is a relation on the column basis J_i, which also has all coefficients zero. This is a contradiction. The [verified projected-cycle selection criterion](../SelectFacets.lean) consequently gives the full registered conclusion.

## Two ways to use the ordering

If the blocks are the initial Johnson components, avoidance is automatic and every earlier missing source column is zero on the current marked rows: a nonzero would put its missing n-face next to a current missing facet. This recovers [InitialColumnBasis.md](InitialColumnBasis.md).

A first block can instead be any collection of n-faces to be handled last by a particularly favorable point or chart. Later blocks may be filled using tops that intersect it, since their induced coordinates there can be subtracted before this last filling. Conversely, when adding a new smaller-index block to a proposed ordering, it suffices to check its selected tops against the already processed larger indices. The condition does not require checking all possible cofaces of a row block or excluding adjacency through unselected chambers.
