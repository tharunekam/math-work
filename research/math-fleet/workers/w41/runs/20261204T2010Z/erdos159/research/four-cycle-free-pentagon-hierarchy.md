# Opposite pentagon sets in a four-cycle-free graph

Let G be a finite simple graph with no four-cycle. Triangles are permitted. For an edge e, let O(e) be the vertices opposite e on actual pentagons. A pentagon has no chord in this setting, because each chord gives a four-cycle. Each opposite vertex produces exactly one pentagon containing e since it has at most one common neighbor with each endpoint. In particular, every opposite vertex avoids both closed endpoint neighborhoods.

Take a nonempty induced subgraph H, of independence number A, and a minimum-degree vertex v of degree d. The neighborhood of any vertex induces a matching and isolated vertices. Two edges of a path of length two within a neighborhood would give a four-cycle through its center. In particular d ≤ 2A. If d ≥ 3, then A ≥ 2. Write M for the order of the *exact* distance-two sphere about v. The vertices two steps away via each first neighbor, with v removed, form d disjoint branches. Their union has at least d(d−1) vertices. At most d first neighbors must be deleted to obtain the exact sphere, so M ≥ d(d−2).

Inside a branch the edges form a matching. An edge between different exact branches closes a pentagon with v, and every pentagon through v gives such an edge. If P(v) counts these pentagons, the sphere contains at most M/2+P(v) edges. Its independence number is at most A−1, since v can be added to any independent subset. Each pentagon through v contributes twice to the edge loads at v. With L=max_e |O_H(e)|, the random-order local-minima bound on the sphere gives

    M² ≤ (A−1)(2M+dL).

The function x²/(2x+dL) is increasing for x>0. Substituting M≥d(d−2), for d≥3, gives

    d(d−2)² ≤ (A−1)(2(d−2)+L).

When H contains no pentagon the exact sphere itself is a matching with isolated vertices, so d(d−2)≤2(A−1). For d≥2 this implies (d−1)²≤2A−1. The resulting degree bound also covers d=0,1. Applying this in each induced subgraph and greedily removing closed neighborhoods shows

    |V(G)| ≤ a (2 + floor(sqrt(2a−1)))

for any nonempty graph with neither a four-cycle nor a five-cycle, with a=α(G). In particular |V(G)|² ≤16a³. The empty graph satisfies the order bound directly.

The same recursion used for triangle-free graphs now works without the triangle restriction. Put P₀={graphs having no pentagon}. Within the four-cycle-free graphs, let P_(k+1) mean that all the graphs induced by O(e) satisfy P_k. Each class is hereditary since taking induced subgraphs only shrinks the genuine opposite sets. If the order estimate with coefficient six and exponent p≥1 holds on P_k, then in every induced H of G∈P_(k+1), L≤6a^p. Since d≤2a, the preceding inequality yields (d−2)³≤10a^(p+1) for d≥3. Greedy deletion yields |V(G)|≤a(3+10^(1/3) a^((p+1)/3))≤6a^((p+4)/3). The base case already gives |V(G)|≤4a^(3/2). Therefore

    G∈P_k implies |V(G)| ≤ 6 a^(2−1/(2·3^k)).

Each k is fixed for this assertion. The unrestricted root still lacks a uniform positive exponent. No equivalence with excluding a single 17-vertex induced configuration is asserted in the presence of triangles.

The exponent 3/2 for pentagon exclusion is classical. Caro, Li, Rousseau and Zhang obtained the stronger asymptotic bound R(C₅,Kₜ)=O(t^(3/2)/sqrt(log t)) without a four-cycle hypothesis. The explicit finite estimate above has a self-contained proof suited to Lean. See Benny Sudakov, “A note on odd cycle-complete graph Ramsey numbers,” Electronic Journal of Combinatorics 9 (2002), page 1. https://www.combinatorics.org/ojs/index.php/eljc/article/download/v9i1n1/pdf
