# Sequential reveal: universal defect coefficient 1/12

Continuation of efd8abb9f6ce99e30eb6c2493f9d8adfa976488f. Internal research, not a root proof or a claim of external priority. Work over F2. In the notation of the global unique-direction budget, for every finite nonempty binary affine restriction X, prove

    6 delta_X + u_X <= binom(|X|,2).

Thus delta_X <= |X|(|X|-1)/12, improving 11/120 to 1/12. The argument eliminates the convex mixture of rank and pivot costs, using the actual direction-label kernel in a sequential reveal.

## 1. Exact local kernel instead of the incidence-only deficit

At a split X=B union (t+C), set S_s=B intersect (C+s), m_s=|S_s|, J_s={x+y:x,y in S_s,x!=y}. For each shared direction a, T_a={s:a in J_s}. As before T_a is invariant under translation by a; |T_a|=2 for light directions (one pair in each slice) and >=4 otherwise. Let ell_s count light edges in S_s. The shared-plane kernel K consists exactly of labels on the shared directions whose restriction to each J_s is a cut on the clique S_s; equivalently the three labels on each triangle sum to zero.

Order the nonempty blocks uniformly at random. Reveal their direction coordinates in order. For any given order, the dimension increment in the projection of K onto the newly seen union of coordinates is bounded by the dimension h_s of the local cut-label space on J_s that vanishes on already seen directions. This follows by restricting the kernel of the previous projection to J_s: its image is exactly the new projection increment, with zero previously revealed coordinates. Every shared direction is eventually revealed, so d=dim K<=sum h_s.

Call directions already seen active. For a collection A of directions in a block, the event that all are inactive has probability 1/|union_{a in A} T_a|, because s must be first among those blocks. For a single a it is 1/|T_a|. Local cut labels identify with vertex potentials modulo constants, with the additional equal-label condition on repeated directions. On restricting potentials to a prefix of vertices, each additional vertex gives at most one new free bit, and gives none when it has an active edge to an earlier vertex. These claims remain upper bounds even if constraints on the prefix extend to later vertices.

## 2. Small star improvement

For i vertices with new vertex x and i-1 distinct earlier vertices, their star directions A are distinct. All T_a contain s and s+a, so the union contains s+({0} union A), of size i. If some heavy a in A is not the sum of two other members of A, the union has size at least i+1. Indeed T_a contains at least four elements and is invariant under +a. If contained in s+({0} union A), in addition to the pair {s,s+a} it would contain another pair {s+b,s+c} with b+c=a and b,c in A distinct, impossible.

For a four-point nonflat prefix, the three star directions have no zero-sum triple, hence each is isolated in this sense. For any five distinct vertices, the four star directions contain at most one zero-sum triple: two distinct triples on four elements would share two members and then their third is uniquely determined. Thus at least one star direction is isolated. In an all-heavy block the probability of no active earlier edge is therefore <=1/5 for a nonflat four-point prefix, <=1/6 for every five-point prefix, and <=1/i for later prefixes. This is the new improvement over the earlier harmonic estimate.

## 3. All-heavy first four vertices

If the first four form an affine plane, the three directions each occur on opposite edges. A local cut label on that plane is precisely an assignment to those three directions with zero sum. If j of them are inactive, its dimension after forcing the others zero is max(0,j-1)<=2j/3. Since each is heavy, E j<=3/4 and the expected dimension is <=1/2. This uses the actual equal-direction quotient, not merely connected components.

If the first four are nonflat, order them uniformly, so the first three form a uniform triangle. Recall the exceptional-triangle estimate: if all three occurrence sets coincide and have size four the expected triangle deficit is <=1/2; otherwise some pair has union size >=5 and the expected deficit is <=9/20. For completeness, with inactivity events E_a,E_b,E_c, the deficit is 1_(E_a and E_b)+1_(E_c and (E_a or E_b)). In the nonexceptional case choose the pair with union size >=5, giving 1/5+1/4. An exceptional triangle's common occurrence set is exactly s+span(a,b), by invariance under a and b. In a nonflat four-set at most one triangle is exceptional: any two share an edge, whose occurrence set then fixes their plane, forcing the four vertices to be coplanar. The average deficit is thus <=37/80. The fourth vertex adds <=1/5 by section 2, giving <=53/80.

Conditional on the unordered first four vertices, their internal order is uniform. Consequently every all-heavy block of size >=4 has expected first-four cost <=53/80. Size five costs <=53/80+1/6=199/240 <5/6; size six costs <=53/80+2/6=239/240<1. For m>=6 extend by increments <=1/i<=1/6. Size two costs <=1/4<=2/6, size three <=1/2=3/6. Hence E h_s<=m_s/6 for every nonsingleton all-heavy block.

## 4. Blocks containing light edges

For size two cost <=1/2=(2+1)/6. For m>=3 the previous uniform random first-three estimate applies: expected triangle deficit <=1/2+ell_s/[m(m-1)]. Then each later vertex costs at most 1/i. Write H(m)=1/2+sum_{i=4}^m 1/i. The bound is H(m)+ell_s/[m(m-1)]. For m=3,4,5 and ell_s=1 this is exactly (m+1)/6. For m>=5 its increment (with ell=1 fixed) is <=1/(m+1)<=1/6. For extra light edges the slope 1/[m(m-1)]<=1/6. Therefore for every nonsingleton block

    E h_s <= (m_s+ell_s)/6.

Singletons contribute zero. Combining with the reveal dimension inequality proves 6d<=sum_{m_s>=2}(m_s+ell_s).

## 5. Telescope

The prior exact split identity delta_X=delta_B+delta_C+d-loss, loss>=0, and unique-direction conservation u_X=u_B+u_C+n1-2j1-jmix, with sum ell_s=2j1, now give

    6(delta_X-delta_B-delta_C+loss)
       <= |B||C|-n1+2j1
       = |B||C|+u_B+u_C-u_X-jmix.

Recursively split to singletons and telescope. In fact 6 delta_X+u_X+6 sum loss+sum jmix <= binom(n,2). This preserves the full nonnegative rank losses. The leading coefficient is 1/12, and equality in the local cost can only occur in small/light block regimes (plus all-heavy size three); the earlier problematic flat fours and nonflat fives are strictly below it. The next step is to exploit these new strict local gaps or derive a direct connection to template suppression. This does not decide the Ramsey root.

## Audit and verification

The audit independently computes local cut-label kernels by binary elimination, their exact expectations by Möbius inversion using Pr(all specified directions inactive)=1/|union T_a|, global tetrahedron and incidence ranks, and the sequential reveal inequalities for sampled orders. It exhausts the small star combinatorics over F2^4. Two deterministic V8 executions agreed. The accompanying Lean helpers formalize small arithmetic and cancellation only, not the entire argument. Hosted pinned verification requested; no stock root checker or external novelty claim.
