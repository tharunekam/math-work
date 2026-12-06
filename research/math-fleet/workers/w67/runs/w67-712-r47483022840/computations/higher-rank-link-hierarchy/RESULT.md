# Several repeated pairs and edges within a single fibre

Fix k>r≥4, n base colours and t clones per colour. Write E(n,r,k) for the registered extremal number and d for its limiting density. Put J=floor((r−2)/2). Then

    E(nt,r,k) ≥ n E(t,r,k)
        + Σ(j=0,…,J) choose(n,j) choose(t,2)ʲ tʳ⁻²ʲ E(n−j,r−2j,k−2j).

For each set D of j base colours choose a (k−2j)-clique-free (r−2j)-uniform family H_D on the colours outside D. For j=0 take any optimal ordinary family. In a set using at least two colours, accept exactly the sets with all multiplicities at most two, with j≤J doubled colours D and with their singleton colours forming an edge in H_D. Inside each monochromatic fibre use a separate extremizer on t vertices.

A mixed k-clique cannot contain three vertices of one colour. Those three together with any vertex of a different colour extend to a rejected r-set. It cannot contain J+1 doubled colours, since their 2(J+1) vertices fit into an r-set and force rejection. If a mixed clique has doubled colours D with |D|=j≤J, all its remaining k−2j vertices have distinct colours outside D. Taking both copies of each member of D and any r−2j of the remaining vertices would produce every edge of a (k−2j)-clique in H_D. A monochromatic clique is excluded by its own fibre.

There are choose(t,2)ʲ ways to select the double copies for fixed D, and tʳ⁻²ʲ lifts per accepted singleton edge. Dividing by choose(nt,r) and sending t to infinity gives

    d(nʳ−n) ≥ r! Σ(j=0,…,J) 2⁻ʲ choose(n,j) E(n−j,r−2j,k−2j).

This includes rank-two or rank-three links in the final summand, and applies even when several of the summands vanish at small n.

## A stronger fourth-rank construction

Let G be a graph on the n base colours with no (k−2)-clique, and let P be any triangle-free subgraph of G. Retain all ordinary and monochromatic edges from the preceding construction. Accept a 2+1+1 set when the two singleton colours are adjacent in G. Also accept a 2+2 set when its two colours are adjacent in P. Every 3+1 set is excluded.

In a mixed clique with one doubled colour, the remaining k−2 colours would be a clique of G. If exactly two colours a,b are doubled, the 2+2 edge forces ab∈P⊆G. Every other pair of distinct colours is disjoint from at least one of a,b, so is forced to be an edge of G by the corresponding 2+1+1 edge. Thus its k−2 distinct colours would form a clique of G. Three doubled colours would form a triangle of P. A mixed clique containing three copies of any colour would contain a forbidden 3+1 edge.

Each edge of G has n−2 available doubled colours. Each edge of P contributes choose(t,2)² four-sets. Consequently

    E(nt,4,k) ≥ t⁴ E(n,4,k) + choose(t,2)t²(n−2)|G| + choose(t,2)²|P| + n E(t,4,k),
    d(n⁴−n) ≥ 24 E(n,4,k) + 12(n−2)|G| + 6|P|.

For k=5 choose G=P to be the balanced complete bipartite graph. This gives

    d(5,4)(n⁴−n) ≥ 24 E(n,4,5) + (12n−18) floor(n²/4)    for n≥2.

The statements concern finite lower bounds on the limiting densities. The registered values remain undetermined.

## Finite checks

All 44 rank and clique-size tests through k=12 passed the multiplicity-partition test. The seven labelled lifts passed direct edge counts and checks of all 53,218 candidate cliques. Reproduce with `python check.py`. The SHA-256 of its JSON output is `e020e2c3bc76c4cd2033d4d757cf830116e69e6ecd9066ce55201b007760c10c`.
