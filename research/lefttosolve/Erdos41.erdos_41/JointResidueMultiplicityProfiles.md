# Same-residue and shifted-residue collisions share a single sharp budget

Let an ordinary integer B₃ set have unique unordered sums of three terms, with repetition permitted. The results below use actual vertices throughout, so two different vertices occupying the same residue are counted twice.

## A local matching theorem at all positions at once

Fix an integer k. Let A be any finite or infinite integer B₃ set, M,H positive integers, and Γ any symmetric palette of at most k residues modulo M. The palette may include zero and may depend on M,H. Join different vertices x,y of A when |x−y|≤MH and y−x modulo M lies in Γ. As H tends to infinity, the total number of edges that share an endpoint with another edge is oₖ(H), uniformly in A,M,Γ. The finite set of remaining edges is a matching. The statement entails no restriction on the positions or number of vertices of A.

Here is the local triangle argument, including its treatment of equal residues. Consider three distinct physical sites with prescribed directed residue steps u,v,u+v, allowing any of these residues to be zero. Form three separate lists of *nonzero actual signed differences* of absolute size at most 4MH in the specified residue classes. Modulo M, write each as its least residue plus M times an integer label in [−4H−1,4H]. A nonzero difference has one realization by the Sidon property. Any relation a+b=c makes the corresponding directed edges for a,b,−c balance at every vertex by B₃. A balanced directed graph of three edges without a loop is a directed three-cycle: following one edge returns via the other two, since a two-edge return would leave a single loop. Thus a and b concatenate in one of their two orders. At fixed c, their intervening vertex lies in one of two fixed residue classes within 4MH of a fixed endpoint. A set of q same-residue vertices in an interval of length 8MH gives q(q+1)(q+2)/6 distinct quotient triple sums in an interval of length 24H, so q=O(H^(1/3)). There are O(H) choices of c. These three lists therefore have O(H^(4/3)) affine Schur relations. Translate one label by the carry and embed the short lists into a cyclic group of size 40H+21. Arithmetic removal deletes o(H) labels in the three roles killing every relation. A role-specific deletion eliminates at most one actual directed edge. In particular a zero residue step contributes no loops, and repeated roles cause no difficulty because deletions are counted role by role.

Partition the physical integers into disjoint half-open cells of length 4MH. Use also the partition shifted by 2MH. Any three vertices of span at most 2MH belong to a common cell of one partition. Within each partition write s(I,t) for the number of sites in cell I with residue t. The short-gap theorem in *SparseHigherResidueFibres.md* gives
```
sum over I,t with s(I,t)≥3 of s(I,t)^2 = o(H).
```
Indeed all pairs in such cells belong to some same-residue triple of span at most 4MH, each pair occurs once, and s²≤3s(s−1)/2 for s≥3. Discard the sites in these large cell-fibres in this partition. For each one of finitely many shifts r the number of eligible pairs in a common cell lost is o(H). If the opposite fibre has size at most two, use 2s for each large fibre. If both are large use 2ab≤a²+b², summed by the bijection (I,t)↦(I,t+r). This bound applies to every chosen difference in the finite set ({0}∪Γ)−({0}∪Γ), including zero.

For each ordered pair of shifts in Γ, consider the actual triples consisting of a center and its two distinct neighbors. On the residual cell-fibres of size at most two, each removed edge in the three-role deletion above participates in O(1) such configurations in its cell, since the missing residue class is prescribed and its occupancy is at most two. This bounds the number of residual triples in both partitions by oₖ(H). For triples touching a discarded large fibre, the total number of *edges in such triples* remains oₖ(H). Every edge meeting a large fibre has already been counted. If an edge joins two small fibres while its third vertex is in a large fibre, charge it to the edge from one of its endpoints to that third vertex: that endpoint has at most 2|({0}∪Γ)−({0}∪Γ)| possible small-fibre neighbors in its cell. All possible edges in wedges have now been counted. This proves the local matching theorem. The argument bounds participating edges, even when a high-occupancy fibre contains many more wedges than edges.

## Cubic rows and their full multiplicity statistics

Now let n=|A| tend to infinity, with diameter X comparable to n³ and M comparable to n². Take H=ceil(X/M). Put s(t)=|A∩(t+Mℤ)|, R={t:s(t)>0}, D₀=|{t:s(t)=2}|, and C(r)=|R∩(R−r)|. For any fixed distinct positive integer directions r₁,…,rₖ,
```
D₀ + Σ C(rⱼ) ≤ n/2 + o(n).
```
More generally directions may move and are taken once up to sign, with weight 1/2 on C(r) for a nonzero direction of order two. In fact the number of actual zero-step edges equals D₀+o(n), by the squared higher-fibre bound. For a nonzero direction the difference between the actual oriented edge count Σₜ s(t)s(t+r) and C(r) is o(n). Every surplus edge between two occupied residues has a further edge to a site in one of the same two residues, hence belongs to a wedge when zero is added to the palette. Apply the matching theorem to finish. All assertions hold simultaneously on each fixed finite palette. A diagonal choice of a universal k(H) tending sufficiently slowly to infinity gives the same matching statement for palettes of size at most k(H).

Let c₀ and cᵣ be limits of D₀/n and C(r)/n along a joint subsequence for the finitely many prescribed directions. For a finite subset B of the integers use the multiplicity vector v(t)=(s(t+b): b∈B). For any bounded real function Ψ on nonnegative integer vectors indexed by B with Ψ(0)=0, the limit of n⁻¹Σₜ Ψ(v(t)) is
```
Σ_b Ψ(e_b) + c₀ Σ_b [Ψ(2e_b)−2Ψ(e_b)]
 + Σ_{a<b in B} c_{b−a} [Ψ(e_a+e_b)−Ψ(e_a)−Ψ(e_b)] .
```
To justify the expansion, use the palette B−B, including zero. Every location with three or more actual hits is a translate of a configuration whose distinct sites form a clique. All its sites and pairs are incident with nonisolated edges. Each fixed site and each fixed pair contributes to at most |B| such translates. Removing these locations therefore costs o(n) in the bounded test, linear singleton terms and quadratic pair corrections, so the displayed two-site expansion follows. The same reasoning applies to tests satisfying |Ψ(v)|≤C(‖v‖₁+‖v‖₁²), since the sum of both the site counts and the unordered-pair counts at exceptional translates is o(n).

In particular let m_B(r)=|B∩(B+r)| and m(B)=max_{r>0}m_B(r), with m(B)=0 for a singleton. For a prescribed same-residue fraction c₀,
```
liminf |R+B|/n ≥ |B|(1−c₀) − m(B)(1/2−c₀).
```
Indeed |R|=n−D₀+o(n) and the correction for a distinct pair is −1. The same atom vector supplies all finite local test expectations simultaneously.

## Sharpness even at prescribed prime moduli

Fix distinct positive integer directions rⱼ and any nonnegative c₀,c₁,…,cₖ of sum c≤1/2. For *every* sufficiently large prescribed M there is an ordinary B₃ row with X comparable to n³ and M comparable to n², whose normalized atom vector differs from the given one by O(1/n). All unassigned nonzero shifts have C(r)=O(1) uniformly in r modulo M. Constants can depend on the fixed directions. This realizes the full finite simplex, including c₀=1/2 and all zero atoms, without a factorization requirement on M.

Take R₀=max({0}∪{rⱼ}), T>3R₀+3, and a positive L comparable to √M but small enough for the bounds below. Choose 3L<p≤2max(3L,3)+2 prime, B₀=4p, F(y)=[y⁴]ₚ+B₀[y²]ₚ, e(y)=M(L+y) modulo 2. Write D=(L/2,L]∩ℕ and m=|D|. Allocate ⌊m cⱼ/(1−c)⌋ of these fibres to each category j, including j=0. Retain opposite sheets y=−d,d in each assigned fibre and only the lower sheet in the others. Give every lower sheet tag zero; give an assigned upper sheet tag u_y=rⱼ, or zero for category 0. Its integer coordinate is
```
a(y) = [M(L+y) + 4T F(y) + e(y) + 2u_y]/2 .
```
Here M>3[4T(B₀+1)p+1+2R₀] is sufficient. This holds for all sufficiently large M by the choice of the constant in L relative to √M. In equality of triples, doubling and division by M recover the integer sum of the parameters. Division of the lower part by 4T recovers the sum of F, because 3(1+2R₀)<4T; splitting its digits gives the equal square and fourth power sums modulo p. The sum-free signed parameter set and the quartic moment theorem in *SharpDoubleFibreSpectra.md* recover the identical three parameters with multiplicity. Thus the row is B₃. It has n=m/(1−c)+O(1), diameter O(ML), and the elementary triple count supplies a lower bound comparable to n³.

The untagged residue z_d of the two sites of each fibre obeys 2z_d ≡ 4T F(d)+e(d) modulo M. Different d have distinct such short labels. For fixed nonzero z_d'−z_d modulo M, their doubled difference fixes O(1) ordinary integer differences of F: the short labels have diameter less than M/3 and parity corrections have only three possible differences. The F(d) form a Sidon set by the base-B₀ encoding of the parabola (z,z²), z=[d²]ₚ. Thus the nonzero base residue differences have bounded multiplicity. No two different base residues lie within modular distance 2R₀ of each other: doubled signed differences for such sites would have size at most 4R₀, whereas different untagged labels have modular distance at least 4T−1. After tags are attached, prescribed correlations therefore come exactly from same-base pairs (enlarge T by a fixed factor if a larger finite test is specified). All other correlations are uniformly bounded by applying the base difference bound for the finitely many pairs of tags. Zero-tag pairs give exactly D₀, positive tags give exactly the associated C(rⱼ), and unused fibres remain single. This proves sharpness, including the conditional expansion inequality by assigning all remaining mass to a maximizing direction.

The local matching proof uses the arithmetic removal lemma for groups, as in Král', Serra and Vena, https://iti.mff.cuni.cz/series/2008/385.pdf . This statement concerns finite close-difference graphs across all positions and their sharp finite critical models. The infinite positive-liminf problem is open.
