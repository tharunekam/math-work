# Which blank graphs admit a fork on every four vertices?

A finite simple graph B occurs as the blank pairs of an orientation in which every four vertices contain two outgoing arcs at the same source **if and only if B is a forest, or its only cycle is a single triangle**. The triangle may have trees attached and there may be other tree components.

The earlier pseudoforest argument shows that every induced subset has at most as many blank edges as vertices. Thus a blank cycle cannot have a blank chord. A blank 4-cycle is impossible, since its four vertices have at most two nonblank pairs, which are disjoint.

Now suppose a blank cycle has m≥5 vertices indexed cyclically by 0,…,m−1. Vertices at distance two are joined by an arc. Reverse the cyclic indexing if necessary so that i→i+2 for one i. In the quadruple i−1,i,i+1,i+2 the three cycle edges are blank. Vertex i has only the outgoing arc to i+2 available, i+1 has at most one nonblank incident pair, and i+2 cannot send to i. Hence the required fork consists of i−1→i+1 and i−1→i+2. Iterate backwards around the cycle. This forces j→j+2 and j→j+3 for every j.

Fix a cycle vertex x. Read the binary indicators of y→x for y=x+1,…,x+m−2 in that order. The first indicator is zero and the last two are one. There is consequently a consecutive block 0,1,1 (take the first run of at least two ones). Write its three vertices as j,j+1,j+2. In the quadruple consisting of these vertices and x, j can send only to j+2, j+1 and j+2 can send only to x, and x can send to at most j. No vertex supplies a fork. This eliminates every cycle of length at least five.

Two triangles cannot share vertices: an induced set containing their union would then have more edges than vertices. For two disjoint blank triangles, each vertex of either triangle must send to at least two vertices of the other in order to supply the fork with that other triple. This calls for at least twelve directed pairs between the two triangles when only nine pairs are available.

Conversely repeatedly remove vertices of blank degree at most one. The remaining graph is empty or a triangle, where there is no four-set. Add the removed vertices back in reverse order, directing every nonblank pair from the new vertex towards the current vertices. In any new four-set the new vertex sends to at least two of the old three. This gives the required orientation.

The independent exhaustive checker compares this characterization to all partial orientations through six vertices. At six vertices the 2,254,608 fork-covering labelled orientations realize exactly 6,492 of the 32,768 possible labelled blank graphs.

