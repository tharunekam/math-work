# Six-hole restrictions at equality

Let the signed score be F=E−H and the tilted score be T=E−2H. A hypothetical F=161, H=6 template has E=167 and T=155. The order-ten T≤66 constant, averaged twice, gives T≤90 at eleven vertices and T≤120 at twelve. This reduction uses the general E67/H0 and E69/H1 frontiers, whose independent evidence is tracked in the twelve-point research directory.

Write r_i=37+s_i with the s_i nonnegative and summing to two. Define σ_i=2+s_i−h_i, where h_i counts incident holes. Since t_i=r_i−h_i and deletion has T≤120, σ_i=t_i−35 is nonnegative and sums to ten. There are at least three indices with σ_i=0. Call these tight indices.

Deletion of a tight index has T=120. All its eleven-point deletions attain the upper bound 90 since their sum is 9·120=12·90. Thus for every tight i and every other j, the full tilted pair codegree p_ij=5+σ_j. For tight i,j and third k the ten-point deletion has T=65+σ_k−w_ijk where w is 1, 0 or −2 on ordinary triples, forks or holes. Therefore σ_k≤2 and a hole cannot contain two tight vertices. There are exactly 3+#(σ=2) tight vertices because the sum of thirteen σ values is ten. Each tight vertex is on 2+s_i≥2 holes. The six holes thus force exactly three tight vertices, each with s=0; all other σ values equal one. Each hole contains one tight vertex. A tight vertex and an outsider sharing h holes lie in 5−3h forks, so h≤1.

The six holes are encoded by six edges on the ten outsiders, coloured by their tight vertex. Each colour is a two-edge matching. Outsider degrees are 1+s_i. Consequently the underlying graph is a three-star and three independent edges, a four-vertex path and three independent edges, two three-vertex paths and two independent edges, or a double edge and four independent edges. No loop occurs.

## Twelve-point projections

Deleting one tight vertex leaves four holes on twelve vertices. Enumerating all proper colourings of the four component choices, then deleting each of the three colour centres, gives exactly five unmarked twelve-point types. Membership signatures encode the four hole bits, sorted and minimized over all 24 hole permutations. The five codes are 0001122458ac, 00112234488c, 0000112469ac, 0000123458ac and 000011225acc. The independent order-twelve orbit count has 66 types of four distinct triples. Their vertex-labelled orbit sizes sum to binomial(220,4)=94,966,795.

For such a deletion U, all tilted vertex degrees are 30. Its ordinary degrees are 30+2h_v and its incident fork totals are 25−3h_v. Write Δ_uv=6−(c_uv−2h_uv); the ten-point tilted bound yields Δ≥0 and every row sum is six. Pair fork counts equal 4−3h_uv+Δ_uv. Consequently a row of size d has deficit at least d−5+3h_uv at every outgoing pair. This bounds d by six. A size-six row uses its entire surplus on its six outgoing pairs with unit deficits, and none of those pairs shares a hole.

Let a be the tight index removed and let b,c be the remaining two. Put z=w_abc in {0,1}. Then Δ_bc=1+z. For every outsider j, Δ_bj=w_abj and Δ_cj=w_acj belong to {0,1}. Each of these two ten-entry rows sums to 5−z.

## Deleting all three tight vertices

The ten outsiders support a hole-free template with E=65−z. For each outsider j, its ordinary degree in this template is 18+w_abj+w_acj+w_bcj, between 18 and 21. This follows by removing the three tight indices from t_j=36 using p_ij=6 for each. Each tight pair makes an ordinary triple with exactly 5−z outsiders, since its own ordinary codegree is five. Thus the three zero-one columns on the ten outsiders have equal sum 5−z and their row sums are exactly the degree excesses over eighteen. These are necessary conditions for the six-hole candidate. The five twelve-point projections and their corresponding ten-point restorations remain under investigation.
