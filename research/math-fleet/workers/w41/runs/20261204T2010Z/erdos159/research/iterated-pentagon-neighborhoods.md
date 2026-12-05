# Iterating the opposite vertices of five-cycles

Throughout, G is a finite simple graph with no triangle or four-cycle and a=α(G). For an edge e=uv, let O_G(e) be the vertices opposite e on a five-cycle. Such a vertex x is adjacent to some ℓ∈N(u)∖{v} and some r∈N(v)∖{u}. Both intermediates are unique, since x has at most one common neighbor with either endpoint. Hence the number of five-cycles containing e equals |O_G(e)|. The whole set avoids u and v.

## From bounds inside the opposite sets to a bound on graph order

Let H be any nonempty induced subgraph, with minimum degree d≥2. Write A=α(H) and b=A−1. Triangle-freeness makes d≤A, so b>0. Around any vertex v of degree t, the second sphere has M≥t(d−1) vertices. Its edges correspond bijectively to five-cycles through v, whose number we denote by P(v). Its independence number is at most b since v can be adjoined. The independent set of local minima in a random ordering and Cauchy–Schwarz give 2P(v)≥M(M/b−1). If d(d−1)>b, monotonicity of this expression for M≥d(d−1) yields

    2P(v) ≥ t(d−1)(d(d−1)/b−1).

If d(d−1)≤b, the right side is nonpositive and the same inequality holds. Sum over v. Each five-cycle has five vertices and five edges, so ∑_v P(v)=∑_e |O_H(e)|. Thus

    d(d−1)² ≤ (A−1)(max_e |O_H(e)| + d−1).                    (1)

Suppose that for every such induced H all its opposite sets have at most C a^p vertices, with p≥1. Taking H to have maximum possible minimum degree D, its order still has independence number at most a. Equation (1) gives (D−1)³≤(C+1)a^(p+1) when D≥2. Every induced subgraph contains a vertex with at most D neighbors. Greedily delete that vertex and its remaining neighbors to obtain an independent set covering the graph by at most a deleted neighborhoods. Therefore, for a≥1,

    |V(G)| ≤ a(2+(C+1)^(1/3) a^((p+1)/3)).                    (2)

The same bound includes D≤1. The empty graph is immediate.

## A uniform hierarchy of restricted power bounds

Define P₀ to mean that G has no five-cycle. Define P_{k+1} to mean that for every edge e of G the graph induced on O_G(e) has P_k. These properties are hereditary. Indeed for an induced subgraph H of G, each O_H(e) is contained in O_G(e), and its induced graph is the corresponding induced subgraph of G[O_G(e)]. Apply induction starting from the hereditary property P₀.

For every integer k≥0,

    P_k(G) implies |V(G)| ≤ 4 a^(2−1/(2·3^k)).                  (3)

For k=0 the distance-two independence proof gives |V(G)|≤a(√a+2)≤3a^(3/2). For the induction, apply the preceding case to every opposite set in every induced subgraph. It has independence number at most a. In (2) use C=4 and the preceding exponent p. Since 2+5^(1/3)<4 and a≥1, the new exponent is (p+4)/3. Its gap below two is precisely one third of the preceding gap. This proves (3) with the same coefficient at every level.

In particular, excluding a five-cycle inside every opposite set gives exponent 11/6. In a C3,C4-free graph the five selected opposite vertices on such an inner cycle have distinct left and distinct right labels: any two are at distance one or two on that cycle, so a shared label would create a triangle or four-cycle. The endpoints of e, the inner cycle and its ten distinct intermediates therefore form an explicit induced 17-vertex configuration. Thus (3) at depth one also has a concrete induced-subgraph formulation.

The unrestricted root requires a single exponent for every graph. A sequence violating every fixed power saving must have unbounded depth. An unrestricted bound does not follow by letting k depend on the graph in (3).

## How deep configurations can exist

For any base graph B of girth at least five, keep B and add fresh vertices u,v and two distinct fresh vertices ℓ_x,r_x for each x in B. Add uv and exactly the paths u−ℓ_x−x and x−r_x−v. Every cycle contained in B retains its length. On deleting u,v the added intermediates have degree one. Any cycle through u but not v either visits at least two distinct left intermediates and their distinct base vertices, thereby using at least five edges, or would repeat an intermediary. The same holds for v. A cycle visiting both endpoints either uses uv and a remaining path of length at least four, or uses two such paths. The new graph is thus still free of C3 and C4. Its opposite set at uv induces exactly B.

Starting at C5 and repeating this operation forces arbitrarily many levels. These particular examples have many degree-two vertices and large independent sets. They show why graph-theoretic depth alone cannot finish the Ramsey problem. The missing step would be a bound that uses the simultaneous density at successive levels of a near-extremal graph.
