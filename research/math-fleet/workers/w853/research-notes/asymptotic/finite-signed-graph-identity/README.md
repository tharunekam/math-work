# Finite signed graphs for a centered permanent

Let J have constant entries 1/n and let B be a real n by n matrix with zero row and column sums. The following formulas include nonsymmetric B. They require only finite sums, products, and rational numbers, and can replace the trace and signed-graph coefficient identities in a formal proof. They leave the numerical bounds on the remainder as separate inequalities.

For 0 ≤ k ≤ n put A_k=n^k/(n)_k with descending factorial. In per(J−tB)/(n!/n^n) the coefficient of t^k is A_k C_k. To obtain C_k, choose the k nonconstant matrix entries in each permanent summand and label them 1,…,k. The untouched rows and columns can be matched in (n−k)! ways, and the chosen entries have k! labellings. Hence

    C_k = (−1)^k/k! · Σ_{i,j injections} ∏_e B[i(e),j(e)].

For any map i from [k], its injectivity indicator is the sum of sgn(σ) over all σ satisfying i∘σ=i. Indeed this stabilizer is the product of symmetric groups on its nonempty fibers. Any fiber of size at least two has vanishing sign sum by pairing with a transposition. Thus one can sum unrestricted maps at the cost of two independent signed permutations σ and τ. Each cycle of σ is a left vertex, each cycle of τ a right vertex, and label e supplies one edge. Vertex assignments to [n] are independent on both sides. Define Z_B(G) as the sum over those assignments of the product of B on edges, including repeated assignments and parallel edges. A singleton cycle gives zero by summation at its degree-one vertex, since B is centered on both sides.

Equivalently sum over partitions π,ρ of [k], all blocks of size at least two. Let v be the total number of blocks and let D be the product of (|U|−1)! over all blocks on both sides. There are D compatible choices of the two permutations. Their sign times (−1)^k is (−1)^(k−v), so

    C_k = (1/k!) Σ_{π,ρ} (−1)^(k−v) D Z_B(G(π,ρ)).

The same signed graph sum is zero at k>n by the injection identity before the factor A_k, which then has no meaning. For unlabeled types the coefficient magnitude is D/|Aut(G)|, where automorphisms preserve left and right and act on edges, including permutations of parallel edges. This follows by permuting the k edge labels, or directly by orbit-stabilizer. The empty pair has Z=1.

## Pure pairs

When all blocks have size two, each connected component is an even alternating cycle, including the two-edge component with two parallel edges. A connected labelled component of size 2j has (2j)!/(2j) choices. In fact a cyclic reading of its labels can start anywhere, then take the unique adjacent label in its left pair, then its right pair, continuing alternately. Exactly 2j readings give the same two partitions. Its contraction is tr((BBᵀ)^j), by independently summing each of its right vertices. Hence paired coefficients are zero at odd k, and at k=2h equal d_h, with d_0=1 and

    2h d_h = Σ_{j=1}^h tr((BBᵀ)^j) d_{h−j}.

For this last identity mark the component containing label 1, choose its other 2j−1 labels, and use the connected count above. Division by (2h)! leaves 1/(2h) for every j. In particular all d_h are nonnegative by positive semidefiniteness of BBᵀ; for symmetric B the traces are tr(B^(2j)). The argument proves the formal power series formula exp(Σ tr((BBᵀ)^j) z^j/(2j)) without requiring convergence or a Gaussian representation.

## Verification

Run `python3 check.py`. One routine computes the permanent polynomial using a subset recurrence over columns, while a separate routine enumerates the partition contractions with integer arithmetic. A third computes paired coefficients using trace powers and exact rational arithmetic. The replay includes centered nonsymmetric and symmetric inputs, all degrees 1 through 6 at orders 3, 4 and 6, and exact cancellations beyond the matrix order. The two centered kernels at each order yield 36 tests in each comparison.
