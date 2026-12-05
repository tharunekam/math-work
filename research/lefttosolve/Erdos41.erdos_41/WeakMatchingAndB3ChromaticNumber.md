# Six-site collision matchings and the number of genuine B₃ colors

There is a critical row A satisfying all the simultaneous conclusions of [NoDenseB3Extraction.md](NoDenseB3Extraction.md) for which every sufficiently large X has the following additional properties. A six-site conflict consists of two equal ordinary triple sums using six different integers.

1. Every subset of A∩[1,X] free of six-site conflicts has size O((X log X)^(1/4)).
2. For any U⊂A∩[1,X], every maximal family of mutually vertex-disjoint six-site conflicts in U covers all but O((X log X)^(1/4)) of its sites. Here maximal means that no further disjoint conflict can be added.
3. The minimum number of genuine B₃ classes in a partition of A∩[1,X] equals X^(2/15+o(1)). There is one coloring of all of A with finite, genuine B₃ color classes using O(X^(2/15)(log X/log log X)^(1/5)) colors on [1,X].

These assertions coexist with a proportion at least 1−ε of the actual ordinary triple rows at unique labels at every large endpoint. The almost-complete matching counts participating vertices, whereas that near-uniqueness proportion counts triples.

## Signed fibre multiplicity of a weak Sidon row

Suppose E is Sidon and has no six-site conflict. At one fixed label t, consider proper signed rows b−c−d=t where b,c,d are distinct and the negative pair is unordered. Each site occurs at most once as b by uniqueness of unordered pair sums, and at most once as c or d by uniqueness of a nonzero ordered difference. If that required difference is zero there is no proper completion. Two distinct rows must meet, since otherwise moving negative sites to opposite sides is a six-site conflict. Their meeting site occurs in opposite roles. Charge any pair of distinct rows to one meeting site. Each row's single positive site can be used by at most one other row, so a fibre of k rows has binom(k,2)≤k and k≤3. This argument also appears in [WeakRestrictedPrefixExtraction.md](WeakRestrictedPrefixExtraction.md).

For S⊂E of size s, write P={a+b:a,b∈S, a<b}. Every P-label has unique arguments and |P|=binom(s,2). For nonzero t the number of ordered pairs (u,v)∈P² with u−v=t is at most 8s. To see it, expand u−v=a+b−c−d=t. Fix a. If b,c,d are distinct, the signed bound just proved allows at most six ordered completions. If b=c or b=d then t is a nonzero S-difference, determining the ordered pair (a,other) uniquely and leaving at most 2s choices in total. Counting all ordered argument expansions is an upper bound.

## A collision graph whose fingerprints have size O((N log N)^(1/4))

Work in I=[N,2N) and choose s=ceil((N log N)^(1/4)), N large. For each possible s-site seed S⊂I which is Sidon and six-conflict free, form the graph on I∖S joining x≠y if x+u=y+v for some u,v∈P. If S⊂E with E as above, E∖S is independent. When the two seed pairs are disjoint the graph equality would use six sites. When they share one site, cancellation would leave two different pairs with the same sum, contradicting the Sidon property. They cannot share both because x≠y.

For U⊂I∖S of size u, count representations of z=x+v, x∈U and v∈P, by r_z. There are at most 3N possible z. If u|P|≥6N, then

    Σ_z r_z(r_z−1) ≥ (u|P|)^2/(3N)−u|P| ≥ (u|P|)^2/(6N).

Distinct representations have different x. For any ordered (x,y) the number of witnessing label pairs is ≤8s by the signed bound. Thus the maximum degree in U is at least c u s³/N for an absolute c>0 whenever u≥C N/s².

For any extension E run the following deterministic encoding with a fixed integer tie order. Start at U=I∖S. Repeatedly choose the maximum-degree vertex in U. If it lies outside E discard it. If it belongs to E, record it and discard it together with its neighbors. Stop as soon as |U|<C N/s². All unrecorded E vertices outside the seed remain inside the final U. Within any one dyadic size class for |U|, at most O(N/s³) vertices can be recorded, by the degree bound and the disjoint batches of removed vertices. Even a final step jumping below the size class costs at most one additional record. Thus the total number of recorded sites is O((N/s³) log N)=O(s). Given S and the set of recorded sites, the whole process can be reconstructed by using membership in that recorded set in place of the original E. There are at most N^(C₁s) pairs of possible seeds and recorded sets.

The full independent host before any alterations has site probabilities at most C₀ N^(−2/3+1/100) on I. Its expected occupancy of any one resulting U is O(N^(−2/3+1/100)N/s²), which tends to zero polynomially. By the elementary independent-site union bound the probability that at least Ls sites of U survive is at most (e E|U∩host|/(Ls))^(Ls)≤N^(−c₁Ls), for all large N. Choose the fixed constant L larger than (C₁+2)/c₁. The union bound over all encodings is summable on dyadic N. Both the seed and recorded sites contribute O(s), independently of the random occupancy bound. Smaller extensions with fewer than s vertices already satisfy the conclusion. Summing dyadic shells and using hereditary containment proves (1). For (2), the uncovered vertices in any maximal matching have no six-site conflict.

The collision graph and deterministic encoding are in the tradition of Dellamonica, Kohayakawa, Lee, Rödl, and Samotij, [*The number of B₃-sets of a given cardinality*](https://doi.org/10.1016/j.jcta.2016.03.004). Here the inherited Sidon property and six-distinct weakness suffice for the 8s estimate.

## Coloring

Let U⊂A∩[1,X] have m sites. Let L≥1 bound the ordinary and uncancelled signed multiplicities for every label of magnitude ≤4X, so L=O_A(log X/log log X) at large X. At most C m²L five-site conflicts are present: fix the repeated positive site and its companion and count the allowed opposite triples. At most C m³L six-site conflicts are present by fixing one of the triples. All nontrivial conflicts have one of these sizes by the four-site exclusion.

For m≥L^(1/3), retain each vertex with probability q=c m^(−2/5)L^(−1/5) for a small absolute c. In expectation the number of retained vertices minus the number of complete retained conflicts is at least

    qm − Cq⁵m²L − Cq⁶m³L ≥ qm/2.

Indeed the two costs divided by qm are at most Cc⁴ m^(−3/5)L^(1/5)≤Cc⁴ and Cc⁵. Delete a site per conflict. Some genuine B₃ subset of U has size at least c' m^(3/5)L^(−1/5). Repeating until the size halves takes at most C' m^(2/5)L^(1/5) colors, and summing over halvings costs the same order. Below L^(1/3) use singleton colors. Starting with m≍X^(1/3) gives the upper bound in (3). A single coloring for all prefixes follows by coloring each dyadic physical shell separately with a disjoint palette and summing the resulting geometric series, absorbing the small-size singleton term. Conversely every class in a prefix has at most X^(1/5+o(1)) vertices by [NoDenseB3Extraction.md](NoDenseB3Extraction.md), whereas A has ≫X^(1/3) there. This proves the matching exponent.

The [exhaustive interval check](receipts/weak-signed-fibre-24.json) covers all 27,106 Sidon six-conflict-free subsets of [0,24]. The signed-fibre bound of three is attained at label −9 on {0,1,3,7,12,20} by 3−0−12, 12−1−20, and 1−3−7. The [standalone enumerator](weak_signed_fibre_check.js) accepts the endpoint as its command-line argument.
