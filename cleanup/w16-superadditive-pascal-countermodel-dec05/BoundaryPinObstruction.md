# Polynomial obstruction at the final arbitrary-pin boundary

Independent continuation of LocalPinRealizability.md, not a result about the actual Ramsey root sequence. The foreground W16 branch is untouched.

## Theorem (three arbitrary-pin tests)

Let p be a positive integer. In a red/blue coloring of the edges of a complete simple graph on N vertices, suppose:

1. Every set of p vertices has at most p+1 common red neighbors outside the set.
2. Every set of p vertices has at most p+1 common blue neighbors outside the set.
3. For every pair of disjoint sets S,T of p vertices each, there is at most one vertex outside S∪T red-adjacent to all S and blue-adjacent to all T.

Then N < 4 p^2 (p+2).

For n=p+1, these are precisely three final-level arbitrary-pin caps of the shifted model in Combined.md: W(1,n)=W(n,1)=n and W(1,1)=1, since the prescribed strip contains the R(2,k) boundary. The earlier graph-realizable countermodel therefore cannot be extended to all arbitrary pin sets at these three levels, irrespective of the construction used. This is a structural obstruction, not merely failure of its random-graph union bound.

## Proof

Assume N ≥ 4p²(p+2). In particular N≥4p+2 and N≥8.

Call a vertex red-low if its red degree is strictly less than N/(2p). There cannot be p red-low vertices: the union of their red neighborhoods has size strictly less than N/2. Outside that union and the chosen p vertices, all edges to those vertices are blue. Thus there would be more than N/2-p ≥ p+1 common blue neighbors, contradicting test 2. By color symmetry there are at most p−1 blue-low vertices.

Consequently at least N−2(p−1) vertices have both degrees at least N/(2p). Among these vertices, at least half have degree at most (N−1)/2 in the same color (since the two degrees sum to N−1). Rename that color red and call this set A, of size M. We have M≥(N−2(p−1))/2≥N/4, so M>1. Write d=(1/M)∑_{u∈A}deg_R(u). Then N/(2p)≤d≤(N−1)/2.

For any distinct u,v∈A write r and b for their common red and common blue neighborhood cardinalities outside {u,v}, and e∈{0,1} for the indicator of their red edge. The partition of the other N−2 vertices into the four color patterns gives the exact equality
    b = N−2−deg_R(u)−deg_R(v)+2e+r ≥ r−1.
If r≥p+1 then b≥p. Choosing p vertices from the common red set and p from the common blue set produces disjoint pins S,T for which both u and v are outside S∪T and meet every requirement. This contradicts test 3. Thus all distinct pairs in A have r≤p.

For each graph vertex w, let a_w be the number of vertices of A joined to w by a red edge. Double counting gives ∑_w a_w=Md and
    ∑_w a_w² = Md + ∑_{u≠v in A} |N_R(u)∩N_R(v)| ≤ Md+p M(M−1).
The ordered-pair convention is important. Cauchy–Schwarz yields (Md)²≤N∑ a_w², hence
    M d² ≤ N (d+p(M−1)).
On the other hand, d²≥N²/(4p²)≥N(p+2). Combining and dividing by positive N gives
    M(p+2) ≤ d+p(M−1) ≤ (N−1)/2+p(M−1),
or 2M≤(N−1)/2−p. This contradicts 2M≥N/2. QED.

## Scope and consequence

Tests 1–3 quantify over arbitrary pin sets. Test 3 was applied to S and T chosen only by cardinality; they are not guaranteed to be red and blue cliques. Hence these tests are NOT necessary for genuine Ramsey avoiders in general. In particular this polynomial bound must not be presented as an upper bound for R(n+1,n+1). It pinpoints why the genuine monochromatic-clique constraint is essential at the last pin levels: an exponential-sized coloring cannot satisfy the stronger arbitrary-pin relaxation there. No implication for the equality of liminf and limsup has been proved.

The accompanying BoundaryPinAlgebra.lean isolates the balance and scalar contradiction, with the graph double counting and selection still supplied by the written proof. The candidate is explicitly pending its pinned hosted kernel check. It neither defines the parent answer nor fills either parent hole.
