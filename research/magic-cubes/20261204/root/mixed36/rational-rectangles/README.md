# Scale-normalized rational rectangle search

A primitive positive rectangle is a<b<c<d with a³+d³=b³+c³ and gcd(a,b,c,d)=1. Grouping all equal positive cube differences and taking two different representations with the indicated orientation enumerates all such rectangles up to the bound. Each of four choices of pivot supplies an edge between two positive rational roots u,v with u³+v³−1 a positive rational cube. A four-cycle gives all nine roots of the additive grid from the normalized row and column roots {1,u₁,u₂} and {1,v₁,v₂}. The code clears all denominators, checks all nine cubes exactly and tests global distinctness on each cycle. Scaling the four participating rectangles separately allows grids beyond the enumeration's absolute height. The height-60,000 search enumerated 126,784 primitive rectangles and 507,136 edges on 973,702 vertices. No four-cycle appeared.

For elliptic expansion, fix a center a/b>1 with a rational neighbour u. The pair X=bu, Y=b times the complementary cube root, lies on Y³−X³=a³−b³. Group addition at the flex (1:1:0) gives further rational neighbours. Vary signed combinations of every pair from the given point list and the pivot. Each new positive edge is verified by the full cubic equation. The three- and six-coefficient runs used the rectangle pool at height 30,000. They produced 269,848 and 167,374 distinct ordered positive centre-neighbour edges respectively, with no four-cycle in either run. These are overlapping constructions.

    node search.cjs cycles 30000 2003 > height30000-replay.json
    node search.cjs cycles 60000 8009 > height60000-replay.json
    node search.cjs fibre 30000 2003 2 3 > fibre-degree2-coeff3-replay.json
    node search.cjs fibre 30000 2003 3 6 > fibre-degree3-coeff6-replay.json

Compare replay outputs against the corresponding archived JSON. The smaller atlas may be generated with any eligible prime large enough for exact packed keys, for example 2003. Its rectangle graph counts are invariant under that implementation choice.
