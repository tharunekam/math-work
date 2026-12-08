# A superlinear critical rank bound in each fixed odd characteristic

Fix an odd prime p. Every field of characteristic p satisfies the following implication. If a graph avoiding both a clique and an independent set of size k has order at least 2^(k/3), then each of its arbitrary-diagonal 0/1 off-diagonal fitting matrices has rank at least c_p k log₂ k, for some c_p>0 and all sufficiently large k. In particular the conclusion holds for every graph of critical order R(k,k)−1. The implied constant depends on p. The local-rank argument used here is a paper proof using the published partial approximate-duality theorem. Its conclusion in characteristic three is unconditional.

## Extracting a large homogeneous pair

First consider any induced graph H with its ordinary adjacency matrix over the prime field F_p, of rank at most r. Represent this entire matrix as X Yᵀ with r coordinates, padding with zeros as needed. Two distinct full adjacency rows force distinct row vectors in X. Symmetry then forces distinct corresponding vectors in Y as well. Pick one representative of each distinct full row. Each class is independent because the original diagonal is zero, so at least |H|/(k−1) representatives remain.

When there are at least two representatives, split them into two disjoint halves. Each has size at least |H|/[3(k−1)]. Use the X vectors of the first half and the Y vectors of the second half as the two sets A,B in F_p^r. Their dot products all belong to {0,1}. If ω=exp(2πi/p), every convex combination of 1 and ω has modulus at least cos(π/p)≥1/2. To see this, rotate the segment through the angle −π/p and take its constant real part. This exceeds the threshold 2/(3p^(3/2)).

Theorem 3.7 of Hunter, Milojević, Sudakov and Tomon gives subsets A′,B′ with a constant dot product and product of sizes at least |A||B| 2^(−C_p r/log₂(r+2)). Increase C_p to include the bounded positive dimensions. The case r=0 is already constant. This is the published partial theorem from Ben-Sasson–Lovett–Ron-Zewi and Bhowmick–Dvir–Lovett, in the setting of bounded-torsion polynomial Freiman–Ruzsa. It requires neither the full approximate-duality conjecture nor a square-root loss. Since neither subset exceeds its original set, each individual side retains at least the same relative fraction. Pull back the two subsets to disjoint vertex sets. Their common edge color is the shared dot product, and each side has size at least |H|/B, where

    B = 3(k−1) · 2^(C_p r/log₂(r+2)).

This step uses the rank of the complete current adjacency submatrix. Equal rows on just the other half could have larger multiplicity. Every induced descendant still has full adjacency rank at most r, so the same bound applies there.

## Twelve rounds suffice at critical order

Put q=ceil(k/64), u=q−1. For k≥3 the elementary Pascal upper bound gives R(k,q)≤C(k+u−1,u). Extract the u-th summand in (1+1/64)^(k+u−1) to get

    C(k+u−1,u)^64 ≤ 64^(64u) (65/64)^[64(k+u−1)]
                     ≤ 64^k (65/64)^(65k) < 2^(8k).

The final strict inequality follows from 65^65 < 4·64^65. Hence every induced subgraph of order at least 2^(k/8) in a (k,k)-avoider has both a red q-clique and a blue q-clique. Applying the ordinary Ramsey statement to the graph and its complement gives the two witnesses independently.

If an ordinary adjacency graph had |H| ≥ 2^(k/8) B^12, extract the two homogeneous sides repeatedly for twelve levels. The lower size bounds ensure enough representatives at every split, since a parent has at least 2^(k/8) B vertices on the last split. There are 4,096 disjoint leaf sets, each of order at least 2^(k/8). All edges joining leaves on opposite sides of an internal node have that node's color.

The resulting graph on leaf indices is a cograph. Its clique number times its independence number is at least its number of leaves. In a red join, red clique numbers add and blue clique numbers take their maximum. A blue join interchanges the roles, proving the bound by induction. Thus there are at least 64 pairwise joined leaves in one color. In each choose the internal q-clique of this color. Their union has at least 64q ≥ k vertices, contradicting avoidance. We have established the finite implication |H| < 2^(k/8) B^12.

## Arbitrary diagonals and extension fields

Let M be the fitting matrix over any field of characteristic p. The off-diagonal entries lie in the prime field, while arbitrary diagonal entries need not. The diagonal matrix M∘M−M has rank at most r²+r, by entrywise multiplication of an outer-product expansion. Its nonzero entries count the nonbinary diagonal exactly. On the remaining vertices, the zero-diagonal fit restricts to ordinary adjacency. The complement on the one-diagonal vertices has ordinary adjacency J−M of rank at most r+1. Each ordinary matrix has only prime-field entries; the rank over F_p equals the rank over the original field by the criterion of nonvanishing minors. The same holds for every induced principal submatrix used in the two-sided extraction.

If r ≥ k² the asserted asymptotic lower bound follows at once. Otherwise discard at most k⁴+k² exceptional vertices and take the larger Boolean block. For |G| ≥ 2^(k/3), its order eventually exceeds 2^(k/4). The finite implication, with r+1 in place of r, then forces

    k/8 < 12 log₂(3(k−1)) + 12 C_p (r+1)/log₂(r+3).

Thus r/log₂(r+2) ≥ c′_p k, which implies r ≥ c_p k log₂ k. Erdős's first-moment lower bound supplies R(k,k)−1 ≥ 2^(k/3) for all sufficiently large k.

## A quantitative bound below critical order

The distinct-factor selection can be made once at the root. Compress equal full rows in an ordinary adjacency graph once, then retain the original factor vectors, which stay distinct across every later restriction even if some restricted rows agree. This removes repeated factors k−1 from the extraction cost. Let L=2+C_p r/log₂(r+2). A pair of disjoint halves of a current node then has homogeneous children of relative size at least 2^(−L), as long as the node has at least two vertices.

For any integer j≥1 let s=2^j and q=ceil(k/s). At depth 2j the product bound gives s leaves joined in one color. The binomial Ramsey bound gives R(k,q)≤[e(s+1)]^(k/s), by C(k+u−1,u)≤[e(k+u−1)/u]^u at u=q−1 and monotonicity in u≤k/s (the case u=0 is immediate). Consequently the ordinary adjacency graph satisfies

    log₂ N ≤ log₂(k−1) + 2j L + (k/s) log₂(e(s+1)).

If the right side were strictly smaller, both recursive children would be available at each split, and the leaf joins would force a monochromatic k-clique. Choosing s between max(2,k/L) and twice that quantity yields log₂ N=O(log k + L log(2+k/L)). In particular a fixed odd field and rank r=O(k) give log₂ N=O_p(k log log k / log k) for arbitrary diagonal fits as well: apply the estimate to the two Boolean blocks and add at most r²+r exceptional vertices. Thus such a rank can support only subexponential order, even when k is restricted to an arbitrary sequence.

## Consequences across characteristics

This proves superlinear growth separately for each fixed odd prime, including p=3. For a single absolute exclusion of rank ≤k−2 across all fields, only finitely many odd primes need this theorem. In the saturated trace argument in this directory, every equality in characteristic p≥11 has at most (k−1)·2·sum_{j≤(k−2)/p} C(k−1,j) vertices. Its uniform exponential rate is below sqrt(2) because the binary entropy H₂(1/11)<1/2. The remaining odd primes 3,5,7 are fixed here. The binary equality exclusion for even k≥194, the direct bound for odd k in characteristic two, and the nonexceptional bound in characteristic zero finish the following statement:

There is an absolute k₀ such that every graph of order R(k,k)−1 avoiding both colors has arbitrary-diagonal fitting rank at least k−1 over every field whenever k≥k₀. This conclusion uses the elementary large-p distance argument and avoids prime number estimates in progressions. The field-uniform claim gives k−1; its implied k₀ and the stronger fixed-p growth constant are different assertions.

The underlying Ramsey limiting-value problem remains open. For the independent self-contained field-uniform order recursion and its conditional consequence for the Ramsey liminf, see [research PR 501](https://github.com/tharunekam/math-work/pull/501).

## References

- Z. Hunter, A. Milojević, B. Sudakov and I. Tomon, *Disjoint pairs in set systems and combinatorics of low rank matrices*, Theorem 3.7 and the proof of Theorem 1.5. [arXiv:2411.13510](https://arxiv.org/abs/2411.13510).
- E. Ben-Sasson, S. Lovett and N. Ron-Zewi, *An additive combinatorics approach relating rank to communication complexity*, J. ACM 61 (2014). A. Bhowmick, Z. Dvir and S. Lovett, *New bounds for matching vector families*, STOC 2013, 823–832.
- W. T. Gowers, B. Green, F. Manners and T. Tao, *Marton's conjecture in abelian groups with bounded torsion*. [arXiv:2404.02244](https://arxiv.org/abs/2404.02244).
- B. Sudakov and I. Tomon, *Matrix discrepancy and the log-rank conjecture*. Their real-rank rectangle theorem has square-root loss and gives a stronger characteristic-zero conclusion in this framework. [DOI 10.1007/s10107-024-02117-9](https://doi.org/10.1007/s10107-024-02117-9).
