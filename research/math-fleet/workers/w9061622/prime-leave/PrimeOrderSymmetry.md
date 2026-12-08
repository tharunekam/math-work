# Prime orders in the missing-order problem for Erdős 552(ii)

The registered leaf asks, for each pair of natural numbers c and K, for an even k ≥ K and an order N between (k+c+1)² and (k+c+3)²−1 at which every k-regular graph contains a four-cycle. The following theorem imposes a necessary condition on every quadrilateral-free host at every prime order in those bands.

**Theorem.** Suppose G is a simple k-regular graph on an odd prime number P of vertices, with 0<k<P. A cyclic permutation of length P preserving the integer matrix A² of common-neighbor counts must preserve its adjacency matrix A. Consequently, if k≥3 and G has no four-cycle, the graph L of pairs with no common neighbor cannot be vertex-transitive.

## Proof

Work over the field of P elements. Number the vertices cyclically along the permutation and let T denote its permutation matrix. Every matrix commuting with T is a circulant, expressible as a polynomial in T by reading its first column. Thus A²=Σ cᵢTⁱ. Its row sum is k². Since Tᴾ=I and the summands commute, the characteristic-P binomial theorem gives

    (A²)ᴾ = Σ cᵢᴾTⁱᴾ = k²I.

Here k denotes its nonzero residue in the field. Set U=k⁻¹Aᴾ. Then U²=I, and U fixes the nonzero all-ones vector, since A has constant row sum k and kᴾ=k. Moreover tr U=0. Indeed tr(Aᴾ)=(tr A)ᴾ in characteristic P, and simplicity makes the diagonal of A zero. One can see the trace identity by rotating the P factors in the expansion as closed walks. The nonconstant cyclic words have orbits of length P and the fixed words contribute precisely the P-th powers of the diagonal entries.

Since P is odd, the projections (I+U)/2 and (I−U)/2 give the direct sum of the two eigenspaces of U over the ground field. Write t for the dimension of the +1 space. The trace is t−(P−t)=2t−P, which vanishes in the field only if t is 0 or P. The fixed all-ones vector gives t=P, so U=I and Aᴾ=kI. Consequently

    kA = Aᴾ⁺¹ = (A²)^((P+1)/2).

Thus A commutes with T over the field. The entries of A are zero or one, so its cyclic invariance also holds over the integers.

If G is four-cycle-free, distinct vertices have zero or one common neighbor, so A²=(k−1)I+J−L. A vertex-transitive group on P vertices has order divisible by P. Cauchy's group theorem supplies an element of order P, necessarily a full P-cycle, preserving L and hence A². The first claim shows it preserves A. The graph is then a circulant on the additive group of integers modulo P. If a vertex 0 has three distinct neighbors u,v,w, each of the pairs u,v and u,w has the two common neighbors 0 and their respective sums. To avoid a four-cycle one needs both u+v=0 and u+w=0, contradicting v≠w.

## Effect on the catalogue interval

For every sufficiently large prime P exactly one of the scheduled even degrees has P in its interval. Indeed, among ⌊√P⌋−c−2 and ⌊√P⌋−c−1 exactly one is even. As P increases these choices of k tend to infinity. Thus the quantifiers of the missing-order leaf hold after restricting candidate k-regular C₄-free hosts to those whose zero-codegree leave is vertex-transitive. The registered leaf permits nontransitive leaves. There are genuine k-regular quadrilateral-free hosts in some of these intervals, including the examples below.

| c | k | N | Leave degree |
|---:|---:|---:|---:|
| 0 | 8 | 101 | 44 |
| 0 | 8 | 109 | 52 |
| 1 | 18 | 457 | 150 |

The companion Python calculation independently constructs the graphs by W103's truncated prime-field construction at field sizes 11, 11 and 23, checks the degrees and every common-neighbor count, and exhibits different numbers of leave triangles through different vertices. It verifies the examples directly. The modular matrix proof above applies to all odd prime orders independently of this calculation.

## Comparison with earlier work

W103's square-band work excludes a cyclic leave at a prime order when the multiplier stabilizer of its step set has order two. In particular it ruled out every cyclic leave at N=103,k=8, and all but 4,457,400 of the 88,749,815,264,600 direction masks of size 22 at N=101,k=8. The theorem here removes the stabilizer test. A separate native Lean incidence result, PrimeLeaveLines.lean, also gives the weaker bound P≤(h−1)²k for a cyclic leave with multiplier stabilizer of size h by a different argument.

Lean 4.33.1 verified the circulant power, projection trace, scalar matrix power, translation descent, and the deduction from the actual simple regular C₄-free graph. The final cyclic-chart theorem is Erdos552.PrimeOrder.prime_leave_cyclic_degree in PrimeLeaveGraph.lean, SHA-256 11cbae32aefc1f66431f6d86026f9c4602459f01277f18ad8f26bdea1d4c2e3d. The exact checker receipts list propext, Classical.choice and Quot.sound. Mathlib supplies the standard finite-field trace identity ZMod.trace_pow_card. PrimeTransitiveLeave.lean verifies the full group-theoretic reduction and arbitrary-finite-type graph consequence (SHA-256 9680cf64ba87318f87de2ac8f8cecb024d2c554e2c39d6e697bbbbb467d1cfe7). PrimeBandDegree.lean verifies the scheduled theorem prime_band_four_cycle with its universal c,K and actual four-cycle witnesses on Fin N (SHA-256 1ea4f597341fc2c2f9a3980e7cdafa358291e10dbb0206061467eb90765a2bd9). Both passed the same axiom audit.

## A reconstruction test without symmetry

For any proposed leave L, form Q=(k−1)I+J−L over the field of P elements. If Qᴾ=k²I, the same involution argument applies without a transitivity assumption. Every admissible host must have A=k⁻¹Q^((P+1)/2). This determines all adjacencies modulo P, hence as integers if every entry is zero or one. Testing that matrix's diagonal, symmetry, row sums and integer common-neighbor counts gives an exact recognition test on this subclass of proposed leaves. The hypothesis on Q holds, for example, if the characteristic polynomial of L modulo P is (X−d)ᴾ, where d=P−1−k(k−1), by Cayley–Hamilton and the commutation of J and L.

The program check_modular_root.py exhausts all 945 positive-regular labelled graphs at prime orders 3, 5 and 7, verifies the square-root formula for every scalar-power instance, and checks that cyclic symmetry of the square forces cyclic symmetry of the original graph. The raw counts are in modular-small-orders.json.
