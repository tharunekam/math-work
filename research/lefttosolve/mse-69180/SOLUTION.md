# A solid, crossing-free Perkel graph in vZome

The complete geometric construction passed independent exact checks, and the official checker accepted the Lean certificate. The [publication handoff](UPSTREAM-HANDOFF.md) records the earlier filing and the condition for submitting this proof.

Open `reconstruct/Perkel-57.vZome`. It contains exactly 57 visible connectors and 171 visible straight struts. The opening camera frames the complete object. The model uses 17 of the named direction families present in Ed Pegg's original file; it introduces no custom direction. The construction history uses only standard supershort and short temporary struts, hides the scaffold, and joins each required pair with vZome's ordinary two-point join command.

Question: https://math.stackexchange.com/questions/69180/can-the-57-cell-be-made-in-vzome-without-strut-crossings

## 1. The combinatorial object is the required graph

An independent description of the Perkel graph has vertices `(i,j)` in `Z/3 × Z/19`. A vertex `(i,j)` is adjacent to `(i+1,k)` when

    (k-j)^3 = 2^(6i)  (mod 19).

The coordinates in `reconstruct/witness-solid-phi4.json` have a bijective `brouwer` label for these 57 vertices. Testing all 1,596 unordered vertex pairs gives exactly this adjacency relation and exactly the 171 links in the model. This is more than a vertex count or degree check. The native file is reopened through the official vZome core, and its exported point and segment sets match the labeled witness exactly.

Independent graph source: https://aeb.win.tue.nl/graphs/Perkel.html

## 2. The positions and struts are legal vZome constructions

Let `phi=(1+sqrt(5))/2`. Every coordinate is recorded exactly as an integer pair `[a,b]`, representing `a+b*phi`. The frozen final realization is the uniform `phi^4` dilation of `witness-compatible.json`. Each edge has explicit family, rotation, sense and length metadata in `witness-solid-phi4-struts.json`. The native displacement agrees exactly with the historical family's prototype, unit length and one of the 60 icosahedral rotations. Every length factor is a power of phi or twice a power.

No assumption about the limits of a numerical length slider is necessary for the delivered model. Its native history reaches the endpoints using 410 supershort and 662 short temporary pieces, then makes the 171 final edges with the same `JoinPoints` operation used in Pegg's original file. The temporary construction is hidden. The complete visible result remains exactly 57 nodes and 171 edges, with the same per-edge rendering orientation as the directly constructed file. `reconstruct/HISTORICAL_LENGTHS.md` supplies the primary-source history and reconstruction details.

## 3. Finite thickness is included

The certificate uses the actual published solid connector and strut meshes, not just their centerlines. A connector has 60 vertices and 62 polygonal faces. For a strut, every face-used vertex is a rotated fixed offset plus zero, one half, or all of its endpoint displacement. The source data is the vZome maintainer's exact 2018 export. The reopened current stock renderer agrees with those vertices **and every polygon boundary cycle**, separately for all 171 struts and all 57 connectors. The final camera adjustment changes no geometry.

For verification, each piece is enclosed in the convex hull of all its occupied vertices. This is conservative even when a strut's rendered mesh is nonconvex. Its open endpoint perimeter is closed by the corresponding connector socket face. Proving separation of the hulls proves separation of the rendered pieces and their physically closed solids.

Source and correspondence details: `source-review/SOLID-CERTIFICATE.md`. The exact archived mesh is dated 2018; we do not claim to have recovered byte-identical vZome rev842 mesh files from 2011.

## 4. Every nonincident pair is disjoint

The 228 physical pieces have exactly 24,681 nonincident pairs:

| Pair type | Number checked |
| --- | ---: |
| Two connectors | 1,596 |
| A connector and a nonincident strut | 9,405 |
| Two nonincident struts | 13,680 |

For every pair there is a strict separating projection interval. A dictionary of 112 integer normal directions and 1,909 sparse interval records suffices. For each interval, the verifier recomputes the scalar product at every occupied mesh vertex and proves its lower and upper bounds exactly. For each nonincident pair, two records with the same direction have strictly disjoint intervals. Linearity extends the bounds to the complete convex hulls. The final comparison is therefore a proof for all points of the solids, not a sample-based collision test.

The two closest strut pairs also have particularly short exact separating forms in the stored coordinates `X,Y,Z`, which are eight times export coordinates:

    edges (18,71):  49X - 50Y - 86Z - 32259
    edges (44,100): 17X + 10Y - 13Z - 7637

Each form is strictly positive on the first strut's vertices and strictly negative on the second's. Independent reconstruction from the raw published meshes replayed both signs, including every equivalent rendering pose.

The sparse direct-hull certificate is `lean/data/global-projections.json`; its stand-alone exact replay is `lean/data/verify_projection_cache.py`. The separate distance-based check and direct replay are under `independent/`.

## 5. All attachments and incident struts meet correctly

Each endpoint is assigned a complete polygonal socket on its connector. The socket's supporting plane is zero on precisely its face vertices, strictly negative on the other connector vertices, and strictly positive on all noncap strut vertices. Consequently a strut and its own connector meet exactly on that socket face.

There are 15 pairs of incident struts at each of the 57 six-valent nodes, for 855 pairs in total. An exact affine form separates each pair weakly at the common joint and strictly at every noncap vertex. If a point lies in both hulls, its affine value must be zero. In a nonnegative convex combination, every strictly positive summand must then have zero weight. The intersection therefore lies in the convex hull of the socket vertices, inside the common connector. Distinct sockets may share a boundary edge or vertex; the struts have no overlap beyond their intended joint.

All 342 endpoint attachments and all 855 incident pairs are included in the certificate. There is no exceptional unverified local case.

## 6. Exact arithmetic and reproducibility

The verification works over `Z[phi]` or its fraction field. Multiplication uses `phi^2=phi+1`. The sign of `a+b*phi` is decided by comparing the signs and integer squares in

    2(a+b*phi) = (2a+b) + b*sqrt(5).

Floating-point searches proposed candidates and planes; they supply no authority for any final sign or incidence decision. The independent scripts use exact integer/rational arithmetic. The Lean development proves soundness of this sign test and of convex-hull support certificates before checking the finite data.

The user-facing model SHA-256 is `8d9575e649e2c103d4c13433f1c31e6360792feb615530144cf3df8829c97e5a`. Its replay receipt is `reconstruct/Perkel-57-reopen.json`. Source hashes, intermediate witnesses, rejected collisions and all reconstruction scripts are retained. The earlier centerline-only and distinct-socket candidates are not the final solution.

The question contains a historical $57 first-solution offer. The current availability of that payment and acceptance by the original proposer remain separate from the completed geometric construction.
