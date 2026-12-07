# Realizing countably many prescribed edges with polynomial B₃ growth

Fix k≥1 and set J=11·128^k. Prescribe any k countable triangle-free graphs E₁,…,E_k on the ordered positive integers. There is an increasing set of source sites X={x₁<x₂<…} in a single ordinary B₃ set A⊂ℕ such that

* X has relative density one in A at every sufficiently large cutoff;
* |A∩[1,R]|≥c_k R^(1/5) for all sufficiently large R;
* for every i<j the three multiples of x_j−x_i by (3,8,11)·128^h all lie in the full D_A exactly when ij belongs to E_h.

One may require A to lie in any specified H⊂ℕ with lower asymptotic density δ>2/3; then the growth constant can depend on δ and k. For example take a fixed extremal k-colouring of K_(R_k(3)−1) and blow up its vertices into the periodic residue classes of the source ranks. The fraction of all site pairs in every large prefix of A passing none of the k tests tends to exactly 1/(R_k(3)−1), simultaneously with the stated polynomial counting bound. This constructs the all-prefix extremal limit for full gap spectra.

## Sparse tags, greedily chosen sources

The formal sites are the basis symbols e_i and, for each specified edge ij of colour h, the tagged triple

    f + u·128^h(e_j−e_i),       u∈{0,3,11}.

Every tag has its own independent symbol f. The proof in *SchurGapRamsey.md* shows that this formal set is B₃ and has exactly the prescribed tested edges. We choose integer values x_i for the e_i and integer values for the f's, preserving just the tests that certify these two properties.

Use every nonsquare stage for a new source. On a square stage, assign the earliest as-yet-unassigned edge tag whose endpoints already have values, if there is one. Order the countable list of edge-colour triples with finitely many predecessors per item. Then each requested tag is eventually assigned: once its endpoints and all finitely many predecessors with earlier priority are eligible, only finitely many square stages are needed. Let V be the largest integer site assigned so far, initially 1. For a tag with physical d=x_j−x_i, choose

    f > 100(J+1)V

with f, f+3·128^h d, f+11·128^h d all in H, and insert these three sites. In H=ℕ any sufficiently large choice works. In a specified host use the intersection of the three translates of H, whose lower asymptotic density is at least 3δ−2>0. This estimate holds for any three fixed shifts, regardless of their sizes.

When assigning a source, take the least x∈H larger than the preceding source (initially 0) which avoids every integer solution of

    u x = w₁z₁+···+w_m z_m,       0≤m≤5,

where 0<|u|≤6J, each |w_i|≤6J, and z_i are any previously assigned integer sites, whether sources or tagged sites. With O(n) assigned sites through n stages there are O_k(n^5) forbidden values. These forbidden sets increase with the list of assigned sites. Thus every earlier element of H below the n-th selected source was either selected as a source or remains forbidden at that step. It follows from the lower density of H that x_n=O_(k,δ)(n^5). The number of tagged sites ≤R is O(1+√(|X∩[1,R]|+1)): each contributing tag is inserted at a square stage and is above the source most recently selected at that stage. This proves the growth and relative-density statements, without requiring the source choices to exceed every previously assigned tag.

## Why five earlier tokens suffice

Suppose there is a numerical equality of two triple sums. Start with six signed tokens, one for each site with its given sign. Whenever tokens of opposite signs in these sums use the same tag, replace both by their difference. This gives either zero or two source tokens w e_j and −w e_i, where |w|∈128^h{3,8,11}. The token count never increases. All remaining actual tagged sites with a given tag have the same sign. Combine source tokens with the same coordinate and delete them when their coefficient sum is zero. Now there are at most six tokens and each absolute coefficient of a source is at most 6J.

If any tokens remain, choose the most recently assigned coordinate appearing among the remaining source coordinates and remaining tags. (Source endpoints implicit in a tagged site were assigned before that tag.) If it is a source, its nonzero coefficient times its assigned value equals a linear combination of at most five previously assigned numerical sites with the bounded coefficients above. The choice of x rules this out. If the latest coordinate is a tag, its nonzero net coefficient has absolute value at least one; all tokens containing it have the same sign. The magnitude of the sum of their f-terms is at least f. The remaining contributions consist of at most six bounded-coefficient older source terms, older tagged sites, and the shifts of this tag. More precisely the sum of the absolute sizes of all coefficients on plain source tokens is at most 6J (combining repeated coordinates did not increase it), and each tag shift has magnitude at most JV. The total absolute error is less than 100(J+1)V with V measured immediately before this tag was chosen. Hence a numerical zero is again impossible.

Consequently numerical equality implies zero as a formal vector. The formal circulation proof then implies equality of the two ordinary three-term multisets. For a test of whether an actual gap equals 11·128^h(x_j−x_i), the same argument starts with four signed tokens: the two sites of the gap and two weighted source symbols. Upon pairing opposite tags, the replacement rule and coefficient bounds still apply. Thus that test is true only if its formal vector could vanish, which requires the exact edge ij in colour h. The explicit tagged triple gives all three required positive gaps when the edge is present.

The 1/5 power is a direct greedy lower bound here. The argument does not resolve whether any ordinary B₃ set can sustain a positive cubic-normalized counting liminf. [SchurGapRamsey.md](SchurGapRamsey.md)
