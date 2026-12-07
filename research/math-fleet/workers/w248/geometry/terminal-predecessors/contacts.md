# The actual terminal contact graph

At an even n≥4, let X be the t projective sites at the signed diameter D and let Y be their open right neighborhood in the projective marked graph. Each site in X has both signs at height D. All three neighbors have both signs at height D−1. Each such neighbor sees at most two sites of X, since it has a predecessor at D−2. Draw one edge on X for each neighbor touching two sites. This contracted graph Γ has maximum degree three and

    |Y|=3t−|E(Γ)|.

This concerns only the actual terminal contact graph, not the filled graph of an entire superlevel. Every component which is a tree or unicycle gives at least twice as many right predecessors as roots, with one extra predecessor for each tree. For any sequence of even levels with signed terminal mass T=n^{o(1)} the conductance-free right-neighborhood bound is

    liminf g_(D−1)/g_D ≥ 5/3.

The constant applies to arbitrary subpolynomial mass. It does not require the contracted components actually to be trees. For all n with σ>12, R=floor((σ−1)/8)≥1, and 0<t with log₂(t)≤R, one has the finite estimate

    |Y| ≥ (5/3−log₂(t)/(6R))t.

## Contract the native triangles

A native triangle in Γ is given by the three alternating terminal corners of a complete native hexagon. Two complete native hexagons cannot meet: if they meet, they share their rotation side, and its shallow endpoint would have three terminal neighbors. Their triangles are vertex-disjoint.

Every simple contractible cycle in the alternating two-height incidence graph is exactly one native hexagon. Lift such a cycle to the integral tree of hexagons. Its interior is a finite connected union of the disks, with no holes, glued along rotation edges; equivalently take the finite subtree bounded by the cycle. All vertices of this union are boundary vertices, since each integral vertex meets the exterior translation cusp as well as its two native faces. More combinatorially, inductively removing a leaf of the dual subtree cuts away a disk glued along one side and introduces no vertex interior to the remaining union. If there are at least two faces, some internal shared rotation side is a chord between two boundary vertices. The shallow endpoint of that chord already has both cycle-neighbors terminal, and the opposite chord endpoint is also terminal by parity. This would give three terminal neighbors. The contradiction holds upstairs or after projection because the three marks at that shallow endpoint stay distinct.

Collapse each of the k native triangles to one vertex and remove its three internal edges, obtaining J with v=t−2k vertices and e=|E(Γ)|−3k edges. Each of its contracted vertices has degree at most three, since each original vertex within the triangle can have only one outside edge. Its girth is at least σ/4: a simple cycle of m edges in J can be expanded using at most one triangle edge at each contracted vertex to a simple cycle of ≤2m edges of Γ. Subdivide at the shared shallow neighbors to obtain a marked cycle of ≤4m. It cannot be a native hexagon, by construction, and the previous argument rules out a contractible cycle of any other kind. The same argument excludes loops and double edges when σ>12.

For each component of J apply the oriented-edge girth estimate from README.md with R. Summing and retaining negative tree contributions if desired gives

    e−v ≤ v log₂(t)/(2R).

Now |Y| = 2t−k−(e−v) and k≤t/3. If a=log₂(t)/(2R)≤1/2, then k+a(t−2k)≤(1+a)t/3. This yields the explicit finite bound.

The physical terminal population is T=2t+s, with s≤2 signed split points −T^{±k} where |k|_n=D−2. For each such split, the inward negative shear one step nearer the origin is in signed rank D−1 and has projective height D−3, disjoint from the two signs over Y; these sites are distinct when D≥4. Therefore g_(D−1)≥2|Y|+s. If t tends to infinity and t=n^{o(1)}, the finite bound proves the claimed liminf since σ grows at least logarithmically. For bounded positive t, J is eventually a forest, and one retains |Y|≥2t−k+1≥5t/3+1. This absorbs the at most two split signs. If t=0 then T=s≤2 and one physical terminal has four different predecessors. All cases of the liminf follow.

## Genuine terminal matrices

The archived 158 even levels 1026…1340 are read from enumeration/row-fiber/signed-row-fibers-*.json, with gzip decompression and SHA-256 validation. The independent small-support.cpp visits every one of 300,070,512 signed matrices across the 119 even levels 4…240, recording terminal matrices and every coefficient. The direct checker contract.py uses literal right and left signed generators on the terminal lists, including both central signs, without assigning any other vertex to the terminal. Across these 277 levels, the 3,384 signed terminals yield 1,682 paired projective sites. The right contact graph has 1,553 components:

| Vertices | First Betti number | Components |
|---:|---:|---:|
| 1 | 0 | 1,450 |
| 2 | 0 | 79 |
| 3 | 0 | 20 |
| 3 | 1 | 2 |
| 4 | 0 | 2 |

The genuine triangles both occur at n=22. The two groups of four vertices both occur at n=226. There is no degree-three vertex in this sample. At the 158 larger levels all 1,024 components are trees. This finite result does not imply a universal pseudoforest.

The physical bilateral neighborhood contains at least 3T distinct predecessors at every one of the 277 actual levels. Thus terminal matrices alone certify the signed penultimate nonrise there by the cubic criterion in README.md. The right-only physical neighborhood meets the stronger sector threshold at 275 of them. Its two exceptions are n=38 (26 predecessors, 10 terminals) and n=164 (40 predecessors, 16 terminals). For the larger levels the smallest right-only ratio is 362/134 at n=1166.

Run the following from the W248 worker directory.

```sh
g++ -O3 -std=c++17 geometry/terminal-predecessors/small-support.cpp -o /tmp/w248-even-support
/tmp/w248-even-support 4 240 > geometry/terminal-predecessors/signed-even-4-240.jsonl
python geometry/terminal-predecessors/contract.py geometry/terminal-predecessors/signed-even-4-240.jsonl enumeration/row-fiber/signed-row-fibers-*.json > geometry/terminal-predecessors/actual-graphs.jsonl
python geometry/terminal-predecessors/check-collars.py 28 > geometry/terminal-predecessors/collars-small.jsonl
```
