# Infinite absolute edit quantization for unmarked pair sums

Let A and B be infinite ordinary B₃ subsets of the nonnegative integers. Write S_A=A+A for the set of distinct pair sums with repetitions allowed. Put N_A(H)=|A∩[0,H]|, N_*(H)=max(N_A(H),N_B(H)), and E(H)=|(S_A△S_B)∩[0,H]|. Along all integer cutoffs H→∞,

* if k=|A△B| is finite, E(H)=k N_*(H)+O_{A,B}(1);
* if |A△B| is infinite, E(H)/N_*(H)→∞.

Thus a bounded subsequence of the normalized symmetric error recognizes finite absolute edits of the unmarked site set. Every nonnegative integer can occur as the limit, by altering that many sites inside an infinite superincreasing B₃ set. A single missing site produces precisely one asymptotic unit of unmarked error. There is no hidden translation to choose.

## From a bounded error subsequence to alignment

Suppose E(H)≤C N_*(H) on infinitely many H. After passing to a subsequence and interchanging A,B if needed, N_A≥N_B at those cuts. Fix K>40C+4 distinct anchors in A. For each anchor a, among x∈A with x≤H−max(anchors), count those for which a+x∉S_B. Summing over the K anchors counts a lost pair sum at most twice by Sidonicity of A. The sum is ≤2C N_A(H). The two anchors with smallest counts have a combined count ≤4C N_A(H)/K. Take a subsequence on which these same two anchors are selected and call them a<b. Removing a fixed terminal interval of sites costs at most its number of integers. For all sufficiently large selected H there are more than 0.8N_A(H) distinct x∈A such that both a+x and b+x belong to S_B∩[0,H].

The shift d=b−a produces this many distinct overlaps of the truncated support of B. If d were nonnative for B∩[0,H], the finite nonnative bound in SharpUnsignedPairCodegree.md would bound their number by (2N_B(H)+1)/3. Both observed sums use sites in that prefix because all sites are nonnegative. Thus d is native for B. Its ordered endpoints u,u+d are unique. The exact native adjacency law gives a+x=u+y with y∈B at every good x. Set t=a−u, considered as an integer. The aligned part T={x∈A:x+t∈B} contains at least 0.8N_A(H) of the observed sites on the selected cuts.

Fix c∈A such that c−t∉B (include a negative c−t among these). At most one x∈T can satisfy c+x∈S_B. Indeed c+x=r+s yields c−t=r+s−(x+t). Its negative site differs from both r,s because c−t∉B. Equality of two such labels gives equality of the two negative sites, by ordinary triple-sum uniqueness. Take any M distinct such c and use x∈T with max(c)<x≤H−max(c). The candidate pairs (c,x) all have distinct sums, since the lower site identifies c and A is Sidon. Apart from at most M exceptional successful pairs, all are lost. The fixed endpoints remove O_M(1) values and E(H)≥0.8M N_A(H)−O_M(1) on our subsequence. Therefore M cannot be arbitrarily large. All but finitely many sites c of A lie in t+B.

There are infinitely many x in T. For all but finitely many, both x−t and x+t belong to B. A nonzero t would give infinitely many occurrences of the same nonzero difference 2t in B, contrary to Sidonicity. Hence t=0 and A∖B is finite. Since N_B≤N_A along unbounded cuts, B∖A is finite as well.

## Counting after finitely many edits

Let T=A∩B and p=|A∖B|, q=|B∖A|. All T+T sums survive. For each c∈A∖B, at most one x∈T has c+x∈S_B, by the same negative-site readout with t=0. Each star c+T therefore loses N_T(H−c)+O(1) sums through H. Distinct stars here are disjoint by Sidonicity, since their distinguished sites lie outside T. Pairs of two exceptional sites contribute O_{A,B}(1). The fixed translation c changes a counting function on the integer lattice by at most c, so the one-sided error is p N_T(H)+O_{A,B}(1). The reverse count is q N_T(H)+O_{A,B}(1), and N_*(H)=N_T(H)+O_{A,B}(1). This proves the formula.

## Why symmetric error is necessary

For every prescribed graph with loops on the countable vertices 0,1,2,… there are two disjoint infinite ordinary B₃ sets A={a_i} and B, with disjoint positive difference sets D_A and D_B, such that

    a_i+a_j∈B+B  ⇔  ij is an edge.

In particular S_A can be contained in S_B even when no two sites of A have the same separation as two sites of B.

Inductively maintain finite site sets U,V with disjoint sites, disjoint positive gaps, both B₃, and the prescribed membership for pairs of previously chosen U sites. At stage j adjoin a new parameter q=a_j to U. For each edge ij with i<j adjoin a fresh pair c_i,q+a_i−c_i to V. For a loop use c_j,2q−c_j. Adjoin one additional free site to V so it is infinite even for an empty graph. Keep c_i between q/5 and 2q/5, the extra site between q/2 and 3q/5, and choose q arbitrarily large compared with all old sites and previously protected sums. These open inequalities put all new V sites above every old protected sum. Require all unintended equalities of sites, gaps, sums and triple sums to fail. Each is an affine equation in the independent variables q, the c_i and the free site.

To verify that the forbidden equations are proper, first consider a candidate identity between two V triple sums. Cancel common entries. Coefficients of the free site rule out its persistence. The coefficient of c_i forces its two complementary sites to occur with equal multiplicity on each remaining side containing either of them. Each such side contains one entire pair token and at most one other site. A token on just one side has nonzero q coefficient. Tokens on opposite sides must have equal q coefficients, so both must encode different earlier anchors a_i,a_k. Their difference is a nonzero old U gap, which cannot equal a difference between the remaining old V sites. Two distinct loop tokens cannot occur in the same stage. Identities involving only old sites have already been excluded. New U triple equalities similarly cancel the q multiplicities and reduce to old shorter equal-length sums, which are unique.

A fresh V difference involving at least one new site has a nonzero coefficient of an independent c_i or the free coordinate, even for a complementary pair. It cannot identically equal any U difference. A new U gap against an old V gap is also a proper equation in q. A fresh pair sum from V that has zero coefficient in every c_i and the free coordinate must be one of the designated complementary pairs or an old V+V value. It therefore hits the new U sums identically only for the selected edges and loop. The already protected unselected edges remain protected by the growth of new V sites. Disjointness of the actual sites is another family of proper equations. There are only finitely many exclusions in a full-dimensional open cone outside a bounded initial segment. Integer parameters exist outside their union, for example by counting lattice points in large scaled boxes contained in the cone. Taking unions over all stages proves the graph claim.

## Finite checks

The companion exact-integer program `infinite_pair_sum_edits.js` checks every unordered triple, all disjoint-site and disjoint-gap requirements and all designated and undesignated edges after each stage, using natural numbers of unbounded precision. Tested cases include the complete 8-vertex graph (80 sites in B, 88,560 different unordered triples), the empty graph, a path with one loop and an irregular 9-vertex graph. A separate common-tail example with five unequal sites checks the exact first-order count at 20 full cutoffs and a bounded difference at 120 intermediate cutoffs. The results are in `receipts/infinite-pair-sum-edits.json`. The two infinite conclusions above are mathematical proofs; this file carries no Lean kernel receipt.
