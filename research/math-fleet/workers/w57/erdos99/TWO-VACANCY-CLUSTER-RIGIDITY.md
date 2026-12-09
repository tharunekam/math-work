# Uniform rigidity for separated two-vacancy clusters, and failure for arbitrary independent vacancies

2026-12-09 UTC, w57 generation 3, run w57-erdos99-20261205. Written proof with exact rational finite certificates; not Lean-verified or independently reviewed. Extends UNIFORM-ISOLATED-VACANCY-RIGIDITY.md and SHARP-VACANCY-RIGIDITY.md.

## Theorem

Let F be a finite subset of a unit triangular lattice L, with no adjacent vacancies (all mutual lattice graph distances at least 2). Make a proximity graph on F by joining vacancies at lattice graph distance at most 4. Suppose every component has size at most 2. If u is a finitely supported vector field on L minus F, the points x+u_x are one-separated, and epsilon=sup_x |u_x|<1/316, then u=0.

This covers arbitrary numbers of isolated singleton or two-vacancy clusters, including pairs at graph distance 2 (both the collinear and oblique pair). Distinct clusters have mutual distance at least 5. The previous theorem covered pairs at distance >=3 but did not cover the new distance-2 cases.

## Positive equilibrium stress without disjoint rings

For every occupied unit edge xy, put w_xy=1 plus the number of vacant sites whose six-neighbor ring contains that edge. Since vacancies are nonadjacent, each ring has all six vertices occupied. A unit edge belongs to at most two rings, by the two common unit neighbors of its endpoints, so 1<=w<=3.

At each occupied x the original six neighbor directions summed to zero. For each missing neighbor v the missing direction v-x is restored by the sum of the two additional weighted ring directions incident to x, which equals v-x. Contributions add even when rings overlap. Thus sum_y w_xy(y-x)=0.

For an occupied edge put e=y-x, d=u_y-u_x, t=e dot d, q=|d|^2. All sums below are finite by finite support. One-separation gives 2t+q>=0, and equilibrium gives sum w t=0. Consequently sum w |t|=2 sum_{t<0} w(-t)<=sum w q. Since |t|<=2 epsilon and w>=1, writing T=sum t^2 and Q=sum q yields

    T <= 6 epsilon Q.                                                    (1)

## Exact two-vacancy patch extension

Extend u to a vacancy by the average of its six occupied neighbors. Let P be the occupied vertex set of the union of the graph-radius-two balls about the vacancies of one cluster, with those vacancies removed. All its other sites are occupied because distinct clusters are at distance >=5. Patches of distinct clusters are disjoint by the triangle inequality.

For a singleton, or a pair at graph distance 2, let M map the axial displacement coordinates of the patch vertices to the longitudinal strains of its occupied unit edges (lexicographic vertex and edge order). Let N map the same coordinates to the six radial strains per vacancy after average extension. There are only two pair types up to lattice isometry: (0,0),(2,0) and (0,0),(1,1). The accompanying exact Fraction certificate constructs B with B M=N. Explicitly select a maximal independent set of columns C of M, restrict N to the same columns N0, and compute B=N0(C^T C)^(-1) C^T. Then check *all* entries of B M=N, including nonpivot columns. The physical dot product in axial coordinates has Gram entries 1,1/2,1/2,1. The script independently checks the integer equilibrium equations as well.

The exact dimensions, rank, and maximum absolute row sum of G=B B^T are:

    singleton:     18 vertices, 36 edges, rank 33,  6 radial rows, max row sum 37/12;
    straight pair: 27 vertices, 56 edges, rank 51, 12 radial rows, max row sum 101/15;
    oblique pair:  26 vertices, 53 edges, rank 49, 12 radial rows, max row sum 73/6.

A real symmetric matrix has operator norm bounded by its maximum absolute row sum (apply the eigenvalue equation at a largest-modulus eigenvector coordinate). Hence ||B||_2^2<=73/6 in all three cases. Sum of squared new radial strains is at most (73/6) times the sum of squared patch strains.

For a pair at distance 3 or 4 use the singleton certificate separately at each vacancy. Each radius-two patch excludes the other vacancy, and the sum of the two estimates is <=(37/6) times the sum on the union of the occupied edges, allowing double counts. This is still <=73/6 times the union strain sum.

Distinct clusters have disjoint patch vertex sets. There are no vacancy-vacancy edges, so after summation the full-lattice strain energy satisfies

    T_full <= (1+73/6)T = (79/6)T.                                       (2)

The full-lattice discrete Korn inequality proved in UNIFORM-ISOLATED-VACANCY-RIGIDITY.md applies to this finitely supported extension: Q<=Q_full<=4 T_full. Combining (1)-(2) gives Q<=316 epsilon Q. Strict epsilon<1/316 implies Q=0. The occupied graph is connected by detouring every missing site on its complete six-neighbor ring, so finite support forces u=0.

## Consequence for original optimal packings

Use the exact finite missing-component replacement in FINITE-MISSING-COMPONENT-EXCHANGE.md. For a finite missing component C of an exact triangular lattice phase in the ORIGINAL optimizer, suppose its nonempty assigned off-lattice population A_C rounds within strictly 1/316 of the phase. Rounding is injective by separation and its rounded vertices belong to C by blocker locality. Let F be its unassigned vacancies. The auxiliary packing agrees with the lattice outside C, and its one-separated finitely supported displacement is nonzero.

Thus F either contains an adjacent pair, or its graph of distance-at-most-four adjacencies has a component of size at least three. In particular, if |F|=2 the two vacancies must be adjacent; if F has no adjacent pair then |F|>=3. Let h count all finite missing components, h_coh count those with nonempty assigned population satisfying this alignment bound, and h_ind count those among h_coh whose unassigned vacancies have no adjacent pair. Each finite component has surplus |F|>=1, each coherent component >=2, and each independent coherent component >=3. The genuine fixed-cardinality diameter-shortening exchange therefore implies

    h+h_coh+h_ind <= sum_C (|C|-|A_C|) <= tau-1,

where tau is the original diameter-graph minimum vertex-cover cardinality. No arbitrary-original phase alignment or sufficient component count is proved.

## Two sharp limitations on extending the theorem

Adjacent vacancies permit arbitrarily small finite supported motion. Remove (0,0),(1,0) in axial coordinates. At their common neighbor (0,1), move the site straight down in physical Cartesian coordinates by t>0. The other four unit neighbors lie on or above its horizontal line, so their squared distances increase by t^2+2t times the original nonnegative vertical difference. Every other retained lattice site had distance >=sqrt(3) and stays at distance >=sqrt(3)-t>1 for t<sqrt(3)-1. The remaining sites stay fixed. This yields a nonzero one-separated motion for every sufficiently small t.

Even arbitrary independent vacancies do NOT imply uniform finite-support rigidity. Take the graph radius-four lattice ball about zero, and delete its color class i-j=0 mod 3, giving 19 nonadjacent vacancies. Permit displacements only on the 24 occupied sites of the radius-three ball. Exactly 42 occupied unit edges touch this support; all other edges are fixed. The homogeneous system t=0 on those edges has 48 real unknowns and at most 42 independent scalar equations, so its nullity is at least 6. Any nonzero solution, scaled to sup norm <(sqrt(3)-1)/2, preserves one-separation: every occupied unit edge has squared length 1+q>=1, and every nonunit original lattice pair remains at distance >1 by the triangle inequality. The exact finite counts and vacancy independence are verified by the script.

These examples are auxiliary lattice perturbations, NOT triangle-free original global optimizers and NOT counterexamples to Erdős 99. They delimit this rigidity technique: simply reducing vacancy separation to 2 without controlling clusters is false, while the two-vacancy cluster theorem is valid.

## Reproducibility and scope

Python 3.13.5, standard-library Fraction arithmetic; 216+648+624=1488 scalar coefficient identities, exact Gram row sums, equilibrium checks and finite honeycomb counts. The certificate runs without SciPy or floating point arithmetic. Initial exploratory stress LPs used SciPy 1.17.0, but are not proof inputs. The geometric and analytic arguments remain written mathematics; no Lean verification or independent review claimed. Root open.
