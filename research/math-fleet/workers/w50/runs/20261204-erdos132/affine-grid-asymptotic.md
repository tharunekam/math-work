# Almost the full power of n rare distances on affine lattice grids

Let A consist of n distinct points in an arbitrary nondegenerate real affine image of the integer board {0,…,M−1} × {0,…,N−1}. Along any sequence for which n→∞ and MN=n^(1+o(1)), the number R(A) of positive distances occurring between at most n unordered pairs satisfies

    R(A) ≥ n^(1−o(1)).

In particular this holds for every fixed positive density subset, every aspect ratio, and every invertible affine basis, including bases that change with n. Points outside the containing board are not allowed. This structured lower bound includes square and triangular lattice boxes. No assertion of historical priority is made.

## A uniform bound on the number of displacements of a prescribed length

Write S=MN, so all displacement coordinates are bounded by S. Squared length of (x,y) is a positive definite real quadratic form Q₀(x,y). Opposite displacement vectors give one unsigned vector. If there are at most two unsigned vectors at a prescribed nonzero length, the signed count is at most four.

Otherwise choose three different unsigned vectors of that same length. Their matrices (x,y)(x,y)ᵀ are affinely independent. Indeed three different collinear matrices would put one strictly between the other two. The vectors underlying the two endpoint matrices are linearly independent (different unsigned parallel vectors cannot have the same nonzero Euclidean length). A strictly positive combination of their rank-one matrices has rank two, a contradiction. Thus the two difference vectors in the coordinates (x²,xy,y²) are linearly independent. Their cross product is a nonzero integer multiple direction normal to both, with every coordinate O(S⁴). The coefficient triple of Q₀ is proportional to this vector. By choice of sign and rescaling we obtain a positive definite integral form Q=Ax²+Bxy+Cy² with max(|A|,|B|,|C|)=O(S⁴). All vectors at our length have the same positive integral value q=O(S⁶).

Put Δ=B²−4AC<0. In the imaginary quadratic field ℚ(√Δ), the algebraic integer

    (2Ax+By) + y√Δ

has norm 4Aq=O(S¹⁰). Its value determines (x,y) uniquely. In any imaginary quadratic field the number of algebraic integers of given positive norm j is at most 6τ(j), uniformly in the field. Indeed a principal integral ideal of norm j has at most six generators of that norm, since the imaginary quadratic unit group has size at most six. At each rational prime p, at most e+1 choices of ideal can have norm p^e: if p splits there are e+1 distributions between the two prime ideals, while ramification or inertia gives at most one. Unique factorization of ideals yields the divisor-function bound. The elementary divisor bound τ(j)=j^o(1) therefore supplies a bound F=S^o(1), uniform in the real form and the squared length, for the number of signed board displacements. Here and below a uniform positive integer F≥4 may be taken as six times the maximum of τ(j) for j up to a fixed absolute multiple of S¹⁰.

## Choosing a subpower subdivision

Write ρ=S/n≥1. Thus F and ρ are n^o(1). Take a positive integer Q tending to infinity with Q=n^o(1) and Fρ/√Q=o(1), for example

    Q = ceil((1+Fρ+log(n+1))⁴).

If min(M,N)≥Q, use the diameter argument below. If not, a uniform row estimate handles the board.

## The diameter argument for a two-dimensional board

Let the grid generators be u and v and set L=max(M|u|,N|v|)>0. Partition each coordinate interval [0,M), [0,N) into Q equal half-open intervals, producing Q² cells, including possible empty cells. Each cell has Euclidean diameter at most 2L/Q. Remove every point in cells of population less than n/Q⁴. At most n/Q² points are removed. Let A' be the retained points, of diameter D≤2L.

Choose a generator attaining L, say u with K=M; interchange the coordinates if necessary. Some fiber parallel to it contains at least |A'|/(S/K)≥(1−Q⁻²)K/ρ retained points. Thus D≥[(1−Q⁻²)K/ρ−1]|u|. With K≥Q and ρ=o(√Q), for large n this gives D≥L/(2ρ)>4L/Q. Diametral endpoints of A' hence belong to two distinct cells, each containing at least n/Q⁴ points. Every pair across these cells has length d between D−4L/Q and D. There are at least n²/Q⁸ such unordered pairs.

Fix such a length d and an actual displacement vector h of length d. For starts x,y with x,x+h,y,y+h∈A', the two cross differences (x−y)+h and (x−y)−h both have norm ≤D. The parallelogram identity gives |x−y|²≤D²−d²≤16L²/Q. Therefore any two allowed starting points in one fiber parallel to the dominant generator are at most 4L/√Q apart. Since the step along that fiber is L/K, at most 1+4K/√Q starting points occur in it. Across S/K fibers, at most S(1/K+4/√Q) heavy starts occur per vector.

The number of signed vectors at length d is at most F. Edges touching the removed points have at most F n/Q² additional unordered occurrences: from each removed endpoint each vector specifies at most one partner. Consequently the entire unordered multiplicity at d is at most

    F S(1/K+4/√Q) + F n/Q² = o(n).

In particular every length among the n²/Q⁸ cross-cell pairs is rare. There are at least n/Q⁸ distinct such lengths by the definition of rare. Since Q=n^o(1), this proves the claimed bound in this case.

## Thin parameter directions

When min(M,N)<Q, the image of the board lies in r≤Q parallel rows (ignore empty rows). Even an extremely compressed oblique basis is allowed. If A determines J>n lengths then R≥J−n/2≥n/2 by the pair budget. Otherwise J≤n. Rotate the rows to horizontal and take T to be their union of abscissae and D=T−T. Then |T|≥n/r and |D|≤r²(2n+1). Plünnecke–Ruzsa gives |D+T|≤(|D|/|T|)³|T|=O(r⁹n).

For different absolute vertical gaps v,v', common lengths are bounded by the number of solutions to x²−y²=(v')²−v² in D². The hyperbola translation/incidence argument in positive-density-line.md bounds this by

    O(|D+T|^(4/3)/|T|^(2/3) + |D+T|²/|T|² + 1)
    = O(r¹³ n^(2/3) + r²⁰).

There are at most r⁴ ordered pairs of gaps. For a gap v, let W_v be the largest min(n_i,n_j) over rows at separation v, where n_i denotes row occupancy. There are at least W_v−1 positive lengths at v by the ordered-real difference-set bound. At each integer level t, the rows with n_i≥t realize at least as many nonnegative gaps as there are such rows, by subtracting the lowest occupied height among them. Summing levels gives Σ_v W_v≥n. Therefore

    J ≥ n − O(r²+r¹⁷n^(2/3)+r²⁴) = n−o(n).

The last estimate holds as r≤Q=n^o(1). The pair budget now gives R≥n/2−o(n), completing the thin case.

## Verification boundary

The quadratic ideal argument uses unique factorization of ideals in the maximal order, so it imposes no primitivity, fundamental-discriminant, or coprimality condition on Q or on q. The hyperbola bound uses Pach–Sharir (https://doi.org/10.1017/S0963548397003192) and the precise pairwise intersection and dual conditions checked in positive-density-line.md. This is a conventional mathematical proof and has not been kernel-checked here. It leaves open sets without such an affine-grid enclosure.
