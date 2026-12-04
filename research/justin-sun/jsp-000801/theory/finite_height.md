# An integer model of bounded height for fixed dissociation dimension

**Proposition.** Let P be a nonempty finite set of positive real numbers with dissociation dimension d ≥ 3. There is a set Q of distinct positive integers with |Q| = |P| and d(Q) = d, such that

    max Q ≤ H_d (d+1)^(d−1),

where H_d is the maximum absolute determinant of a d-by-d matrix with entries in {−1,1}. In particular an original positive 32-point counterexample of dimension five exists if and only if such a counterexample exists in [1,62208]. The general model preserves cardinality, order, and the maximum dissociation dimension. The model need not preserve all longer relations or the parities of individual points.

The known source note gives a primitive-height bound in the case where the short relations have rank one after quotienting. Here the initial set and its short-relation quotient can have arbitrary rank. The following proof may add new short relations, while retaining a maximum dissociated set. No assertion of historical priority accompanies this derivation.

## Construction

Fix a maximum dissociated tuple D=(b_1,…,b_d) in P. For each x in P choose v_x in {−1,0,1}^d with x equal to v_x·b and choose v_(b_j) to be the j-th unit vector. Such vectors exist by the dependence of D union {x}, which must have nonzero coefficient at x. Order the points x_1<⋯<x_n and put v_(x_0)=0, with x_0=0 an auxiliary point.

For each (d+1)-element subset T of P, choose one of its nontrivial ternary relations ε. Place the equality

    (Σ_(x in T) ε_x v_x)·z = 0

on an unknown real d-vector z. Zero rows may be dropped. Every equality row is a sum of at most d+1 ternary vectors, after incorporating signs. The equalities preserve at least one actual dependence for every (d+1)-subset.

Impose (v_(x_i)−v_(x_(i−1)))·z ≥ 1 for i=1,…,n. Every row is a sum of at most two ternary vectors. To keep the chosen D dissociated, for each nonzero η in {−1,0,1}^d also impose sign(η·b)η·z ≥ 1. Every such row is itself ternary. This is a finite feasible system because sufficiently scaling b satisfies every inequality.

The feasible polyhedron has a vertex. For a direct justification minimize v_(x_n)·z on the portion of the system below the value of any feasible point. The sorted gaps keep every v_x·z between 1 and that bound. Each coordinate z_j is one of those v_x·z because the original b_j belongs to P and v_(b_j) is a unit vector. The portion is therefore compact. Take an extreme point of the minimizing face. It is also an extreme point of the full feasible set, since both sides of any segment averaging to a minimizer must be minimizers.

## Integer determinant bound

Select d independent equality or tight inequality rows at this vertex, and write the resulting system Mz=h. Let r be the number of equality rows and t=d−r the number of tight inequality rows, with right sides respectively 0 and 1. We have t≥1 since the nonzero vector b annihilates all equality rows. By Cramer's rule B=|det M| z is integral, and after scaling all order and signed-dissociation inequalities still hold with right sides ≥1. Thus Q={v_x·B:x in P} has all the claimed order and dimension properties.

For any x consider the determinant of the matrix M after replacing its j-th row by v_x. By rowwise multilinearity,

    |v_x·B| ≤ Σ_(j:h_j=1) |det(M with row j replaced by v_x)|
             ≤ t H_d (d+1)^r 2^(t−1).

Indeed, each equality row expands as a sum of at most d+1 ternary vectors, every remaining inequality row has at most two summands, and v_x is ternary. Every determinant of d ternary rows is bounded by H_d: maximizing absolute determinant one entry at a time on the cube [−1,1]^(d²) moves every entry to a vertex without decreasing the absolute value. Finally t·2^(t−1) ≤ (d+1)^(t−1) for d≥3 since t≤2^(t−1). The displayed proposition follows.

At d=5 Hadamard's inequality gives a sign determinant at most 5^(5/2)<56. Subtract the first row from each of the other four rows: the determinant is a multiple of 16. Hence H_5≤48 and 48·6^4=62208. This argument only needs the upper bound for H_5.

## Scope

The result gives a finite unbounded-input decision reduction at each fixed d. No exhaustive search or impossibility certificate for 32-subsets of this interval has been produced here. Established lower-dimensional results already imply 32 distinct positive reals have dimension at least five. For the strong odd question at first failure d=5, the published rank-one short-relation reduction permits a separate improvement: use four independent equality rows and the primitive odd kernel vector b as in the known cofactor proof. Every positive v_x·b divides in absolute value into the replacement determinant up to a common integer factor. Equivalently, the cofactor vector of the four rows is an integer multiple of b. Expanding the four equality rows gives max O≤48·6^4 as well. The arbitrary-rank construction itself makes no parity-preservation claim.

Reference: [Short-relation height note](https://erdosproblems.ai/wiki/research/erdos_963/short_relation_height). [Main proof sketch](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch).
