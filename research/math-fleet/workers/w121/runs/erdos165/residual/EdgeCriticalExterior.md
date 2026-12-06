# Edge-critical exterior Hall witnesses and forced thinning of twin blocks

W121 generation 34, auxiliary finite research for Erdős 165. No root solution or novelty priority claim.

## Change of representative

Let H be triangle-free of order M(a)=R(3,a+1)-1 and independence number a. Delete edges while preserving independence number a until none can be deleted. The resulting spanning graph G is still rank-extremal (same order and rank), and hence retains every rank-extremal deletion inequality from CriticalSubgraph.md and RankExtremalGrafting.md. In particular its minimum degree is at least delta=M(a)-M(a-1)-1, or the corresponding critical-function difference minus one. Edge-minimality is distinct from triangle-free saturation: do not assume both. The standard neighborhood-inclusion exclusion for edge-critical graphs is known, e.g. Lemma 7.4 of The Minimum Witt Index of a Graph (https://central.bac-lac.gc.ca/.item?app=Library&id=TC-OKQ-682&is_thesis=1&oclc_number=1033040707&op=pdf). The stronger simultaneous rank-pool and incidence bounds below are derived directly.

## Exterior independent witnesses

Let G be any triangle-free graph of rank a, and let uv be an edge such that deleting that edge raises rank. Deleting one edge raises rank by at most one: an independent set using the two endpoints becomes independent after removing either. Thus there is a size a+1 set independent after deleting uv; it contains both u and v. Let T be that set minus u,v. Then T is independent, has size a-1, and lies in W=V(G) minus (N(u) union N(v)). Conversely any such T witnesses criticality. The union contains u and v. Every independent subset of W extends by u, so alpha(G[W])=a-1.

For X subset N(v) minus {u}, write P_X=T intersect N(X). Triangle-freeness makes X independent and anticomplete to u; X is disjoint from T. If |P_X|<|X| then (T minus P_X) union X union {u} is independent of size greater than a, impossible. Therefore |P_X|>=|X|, for EVERY X and for EVERY witness T. Similarly for Y subset N(u) minus {v}, |P_Y|>=|Y|. By Hall's theorem, each side separately has an injection into T along graph edges.

Let nu be the matching number of the bipartite NONEDGE graph between X and Y. Choose one such injection on each side. Any collision of the images gives a distinct matched pair x,y having a common neighbor in T, so xy is a nonedge (triangle-freeness). Distinct collisions form a matching, hence at most nu. Consequently

    alpha(G[W intersect (N(X) union N(Y))]) >= |X|+|Y|-nu.

This is an exterior rank bound, not merely a cardinality bound; the witness is an actual independent subset of the specified pool, common to the two separate Hall systems. If X,Y are complete to each other, nu=0. In particular every complete bipartite subgraph K_{p,q} with p,q>=1 whose one selected cross edge is critical has p+q<=a+1, and its remaining p+q-2 vertices admit distinct independent exterior representatives along edges, avoiding the endpoints' neighborhoods. This applies to all bicliques in an edge-minimal extremal representative. The bound is sharp even with both sides nontrivial: take K4, replace each of two opposite edges by a path of length three, keeping the other four edges. It is triangle-free and has rank 3. For each cross edge the two other original vertices have one neighbor each on the subdivided paths forming an independent two-set outside the cross endpoints' neighborhoods. Thus its cross edges are critical and its original K2,2 has p+q=a+1.

The Hall condition is strictly stronger than non-inclusion of neighborhoods. The crown graph K4,4 minus a perfect matching is triangle-free and has pairwise incomparable open neighborhoods (all eight distinct and of size three). At any edge uv take X=N(v) minus {u}. The set N(X) minus N(u) consists of only one vertex, so no independent two-representative system exists. This detects a failure not explained by pairwise neighborhood inclusion. Its edges are not critical, as expected.

## Forced thinning of an independent-boundary block

Take any independent D of t>=1 vertices in H, with all its neighbors lying in a set P of d>=1 vertices disjoint from D. In particular D may be a class of false twins with common open neighborhood P. Preserve all edges outside the D-P incidence, and greedily delete any D-P edge whose removal preserves rank a, stopping at G. This is a spanning graph of the same rank, with every retained D-P edge critical, even if edges elsewhere are not. Write d_u=deg_G(u) for u in D and c_w=|N_G(w) intersect D| for w in P. Put e=sum d_u=sum c_w. For a retained edge uw, take X=(N_G(w) intersect D) minus {u} in the exterior Hall bound. Its entire witness pool is contained in P minus N_G(u), so

    d_u + c_w <= d+1.

Summing over the retained edges gives the exact integer bound

    sum_{u in D} d_u^2 + sum_{w in P} c_w^2 <= (d+1)e.

Cauchy-Schwarz on each side yields e^2/t+e^2/d <= (d+1)e, so

    e <= td(d+1)/(d+t).

The formula also holds if e=0. Thus an originally complete twin incidence must lose at least td(t-1)/(d+t) edges in any such critical thinning, even with the rest of the graph left untouched. Since every vertex of a rank-extremal graph has degree at least delta=M(a)-M(a-1)-1 (delete its closed neighborhood and use M(a-1)), t delta <= e, and hence

    delta(d+t) <= d(d+1).

If d=delta>0 this forces t<=1. More generally for d=delta+g with delta>0, t<=floor(d(g+1)/(d-g)); if g(g+1)<d-g then t<=g+1. For an extremal deletion-critical sequence one may substitute any lower bound on delta supplied by the critical-function comparison. This does not require smoothness of the Ramsey increments. It is an independent local restriction on the possible multiplicities of nearly minimum-degree twin classes; the earlier direct closed-neighborhood deletion bound can be stronger for large t. No claim of an improvement of the Ramsey coefficient follows.

## Remaining obstacle

The exterior rank pools and forced incidence thinning are exact finite constraints on genuine extremal representatives. They do not establish that a cheap independent-boundary block exists, or that these local constraints contradict a macroscopic Ramsey-scale graph. Neither the known exclusion of neighborhood inclusion nor the finite audit is a solution of the root. A standalone Lean candidate formalizes the finite replacement inequality and its disjoint two-side incidence consequence, plus the elementary summed bound. The matching and real Cauchy-Schwarz deductions are mathematical arguments above until formalized separately.
