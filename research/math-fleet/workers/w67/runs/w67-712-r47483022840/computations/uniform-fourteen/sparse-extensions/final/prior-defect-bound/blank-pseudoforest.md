# Blank pairs on a fork-covered colour set

Let G be an oriented simple graph. Call a pair blank if it carries no arc. Suppose every four distinct vertices contain two arcs having the same source. Then the graph of blank pairs is a pseudoforest: every connected component contains at most one cycle.

For a vertex a, say that a marks its blank neighbour b when every other blank neighbour of a sends an arc to b. A vertex makes at most one mark, since two marked neighbours would send opposite arcs to one another. Fix b, and let U be the blank neighbours of b that do not mark b. Any two a,c in U must be blank to one another. Indeed, if a→c then for every other blank neighbour x of a, the only possible source of a fork in {a,b,c,x} is x. It must send to b and c. This makes b marked by a. The argument with a and c exchanged rules out c→a. Thus U∪{b} is a blank clique. There is no blank clique of size four, so |U|≤2, and |U|=2 places b on a blank triangle.

Every edge of a blank triangle is unmarked in both directions: the third vertex cannot send an arc along a blank edge. Since |U|≤2 at every vertex, the blank triangles are vertex-disjoint. A triangle vertex a also cannot mark an external blank neighbour x. Indeed, on a blank triangle {a,b,c} and x blank to a, the required fork must be x→b and x→c, whereas marking x from a would require b→x and c→x. A vertex on a triangle therefore makes no marks.

If t vertices lie on blank triangles, there are at most n−t marks and at most n+t unmarked blank incidences. Every blank incidence is counted once, so twice the number of blank pairs is at most 2n. The four-set condition passes to every induced subset. Applying the inequality on the vertex set of each connected component proves the pseudoforest claim.

## Application to the residual fourteen-colour case

Suppose E=218, A=70, minimum ordinary degree at least 46. Write dᵥ=5+uᵥ, bᵥ for the number of incident blanks, tᵥ for ordinary degree minus 46, and h for the number of missing ordinary triples not accounted for by a pair of arcs with common source. We have Σu=0, Σu²=12−2h, Σb=42, Σt=10. Put L=Σ max(−u,0)=Σ max(u,0), so L≤6−h. Let hᵥ be the number of the h additional missing triples through v. Counting its incident ordinary triples gives
`tᵥ+hᵥ=4bᵥ−10−uᵥ(uᵥ+1)/2−Σ(i→v)uᵢ.`

A set of colours containing none of the h additional triples has the fork-cover property, since its four vertices cannot span all four ordinary triples. Its blank graph therefore has at most as many edges as vertices. In particular h=0 is impossible since the full graph has 21 blank edges on 14 vertices. If h≥1 then bᵥ≥2 at every vertex: b≤1 in the identity would force L≥6, whereas L≤5.

For h=1 every vertex v of the exceptional triple can be removed to leave a fork-covered 13-set. Thus bᵥ≥21−13=8 at all three vertices. This contradicts Σb=42, since the other eleven vertices have at least two blank neighbours.

For h=2, a vertex common to the two exceptional triples would also satisfy bᵥ≥8. This cannot occur. Here Σu²=8, so |u|≤2 (a vertex of magnitude three would already exceed the square budget) and u(u+1)/2≤3. We have Σ(i→v)uᵢ≤L≤4. If bᵥ≥8, the displayed identity gives tᵥ+hᵥ≥32−10−3−4=15, whereas tᵥ+hᵥ≤10+2=12. Hence the exceptional triples must be disjoint. Deleting one vertex from each leaves twelve fork-covered vertices, requiring the two chosen vertices to cover at least 21−12=9 blank edges. The minimum blank degrees on the two triples must therefore sum to at least nine. This accounts for at least 27 blank incidences on the six vertices, plus at least 16 on the other eight, exceeding 42.

Consequently the residual template must have **at least three additional missing triples**, hence Σu²≤6. This is a finite combinatorial deduction. The root conjecture and the residual h=3,4,5,6 cases remain open.
