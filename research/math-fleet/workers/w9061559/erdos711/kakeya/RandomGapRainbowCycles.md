# Random-gap rainbow-cycle capacity for independent progression rows

Status: written deduction from the rainbow Turán theorem, not Lean or stock verified. No unrestricted exponent improvement or prize claim.

## Statement

Let S_d={a_d+i d:0<=i<k}, with distinct positive directions d<=n, arbitrary integer starts, k>=8. For any nonempty subfamily of m rows write s for its union size. Put G={ceil(k/4),...,floor(k/2)}, g=|G|. On the union of the rows form a labelled multigraph: for each row d and t in G insert the t edges between its positions i and i+t, for 0<=i<t. Label the edge by (d,t,i). For each integer r>=2 let R_{2r} count unoriented simple cycles of length 2r in this graph whose 2r row labels are all distinct, counting distinct labelled edge choices separately. Put Delta=max_{1<=h<=nk} tau(h), or Delta=1 if all directions are distinct primes exceeding k.

There exist constants C_r,c_r>0 depending only on r such that whenever

    mk >= C_r Delta s^(1+1/r),

one has

    R_{2r} >= c_r (mk/Delta)^(2r+1) g^(2r) / s^(2r+2)
             >= c'_r m^(2r+1) k^(4r+1) /(Delta^(2r+1) s^(2r+2)).   (1)

In particular any Hall-deficient subfamily (s<m) either has k<C_r Delta m^(1/r), or has

    R_{2r} >= c'_r k^(4r+1)/(m Delta^(2r+1)).                      (2)

The graph uses only the first 2t positions in the row for each gap. Counting all pairs with these gaps would give a weaker but also valid necessary bound. No distribution or bounded span of starts is assumed.

## Properly colored sampling

Select independently and uniformly a gap t_d in G for each row. Retain only the edges labelled (d,t_d,i). Edges of any one row are pairwise disjoint: their first index is less than t_d, and their second is at least t_d. The multigraph has at least mk/4 edges. Its parallel multiplicity is at most Delta: an edge between integer sites u<v has v-u=t_d d<=nk and at most tau(v-u) possible directions; for a fixed direction its indices are unique. When the directions are distinct primes greater than k, equality t d=t' e for distinct prime d,e would imply e divides t, impossible. Collapse any parallel edges to one, choosing its label deterministically, and color by d. The resulting simple graph is properly edge-colored and has E>=mk/(4 Delta) edges on s vertices.

We use the rainbow Turán theorem of Oliver Janzer, Rainbow Turán number of even cycles, repeated patterns and blow-ups of cycles, Israel J. Math. 253 (2022), https://arxiv.org/abs/2006.01062. Theorem 1.2 of Kim, Lee, Liu and Tran, Rainbow Cycles in Properly Edge-Colored Graphs, Combinatorica 44 (2024), https://doi.org/10.1007/s00493-024-00101-7, gives the explicit bound B_r=10^5 r^3: any properly edge-colored simple graph on v vertices with at least B_r v^(1+1/r) edges contains a rainbow C_{2r}. We only use this stated result, not a conjectural supersaturation estimate.

Here is the required supersaturation consequence. For any such graph with E>=8 B_r s^(1+1/r), let a=1+1/r and q=(8 B_r s^a/E)^(1/(2-a)). Then 0<q<=1 and qs>=1, since E<=s^2/2. Sample each vertex independently with probability q. If V is the number retained, E[V^2]=(qs)^2+qs(1-q)<=2(qs)^2. Thus E[V^a]<=2^(a/2)(qs)^a<=2(qs)^a. Delete one edge from each rainbow C_{2r} in the induced subgraph until none remain; the surviving graph has at most B_r V^a edges, including the empty case. If R is the original number of unoriented rainbow cycles, taking expectations gives

    q^(2r) R >= q^2 E - B_r E[V^a] >= (3/4) q^2 E.

The last step follows from q^(2-a)=8 B_r s^a/E. Rearranging yields

    R >= (3/4) E * (E/(8 B_r s^a))^(2r)
      = (3/4) (8 B_r)^(-2r) E^(2r+1)/s^(2r+2).

This holds for every choice of gaps in the dense range, with the same edge lower bound.

Any fixed rainbow labelled cycle in the original multigraph survives before collapse with probability exactly g^(-2r), because all its row labels are different and each edge specifies exactly one gap for its row. After collapse its survival probability can only decrease. Sum these probabilities over all cycles and compare with the preceding lower bound for every gap choice. This gives (1), since g>=k/8 for k>=8. Substituting s<m proves (2).

## Arithmetic and polynomial consequences

For prime directions greater than k, a prescribed cyclically ordered list of distinct directions and signed gaps determines at most one realization as an integer cycle in the given family. Two consecutive rows in the list have at most one shared site: if two sites were shared their difference would be divisible by the product of the primes, whereas the span of either row is less than k times its direction. The first vertex of the ordered cycle is fixed by its two incident rows, and the remaining sites are determined by adding the signed gap times the direction. The signed sum must be zero. Thus (1) also gives a lower bound on the number of distinct realized short prime relations, modulo rotation and reversal. It is not an estimate on all algebraically possible signed sums.

For r=4, and m<=n, a deficient prime family either has k=O(n^(1/4)) or has R_8 >> k^17/n. At k=floor(n^(1/3-eta)), 0<eta<1/12, it must therefore realize >> n^(14/3-17 eta) distinct rainbow eight-cycles. A uniform cap R_8=O(n^(14/3-delta)) on a specified class of length-k families forces matching at k >= C n^max(1/4,1/3-delta/17) with sufficiently large C. Indeed the cap passes to every subfamily, so the two alternatives for a deficient subfamily contradict that choice (choose C to absorb both constants). For arbitrary integer directions, the same conclusion holds with an n^epsilon loss for every fixed epsilon>0 when k<=n^O(1), by the elementary bound tau(h)=O_epsilon(h^epsilon) with a sufficiently smaller epsilon in that bound. This yields a conditional polynomial saving for the unrestricted modular child if such a cap is proved for all phases; no such cap is established here. Cyclic violations at modulus >n floor((n-1)/b), with |D|>b|A| and b>=1, lift to integer families by the previously stock-accepted gap reduction; the cycle theorem applies after that lift. No assumption of a prime modulus is needed for the lift.

This differs from merely finding one relation or one bicycle in a deficient family: every choice of row gap leaves a dense proper coloring, so the lower bound counts genuinely different gap-labelled actual configurations. The two independent sources of growth are the vertex supersaturation factor and the g^(2r) cost of prescribing all gaps on a rainbow cycle. It does not exclude those configurations for arbitrary prime phases. The full unrestricted matching conjecture and modular j>=3 remain open.

Finite verification can audit the gap selection, parallel collapse, exact cycle-survival probability and arithmetic uniqueness without certifying the external Turán theorem. See check_random_gap_rainbow.js and its exact receipt when available.
