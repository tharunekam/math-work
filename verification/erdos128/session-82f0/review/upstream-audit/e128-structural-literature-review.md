# E128: structural and literature audit

Observed 2026-12-12 UTC. Scope: the 13 active vertices of mask24574, with heavy set {1,2,3,4,5,6,7,9}. These are research observations, not additional Lean acceptance.

## Concrete graph facts

The exact graph is triangle-free with 28 edges, independence number 5, and chromatic number 3. One coloring has classes {1,2,9,12}, {3,4,5,8,10}, {6,7,11,14}. A second independent exhaustive enumeration found exactly 5 color partitions (10 colorings after fixing the first vertex to color 0). Every partition gives the directed cycle 1→4→7→2→8→14→12→3→6→1 under cyclic color orientation. An Andrasfai graph's canonical R→B→G→R orientation is acyclic, since the R index strictly increases after each three-color passage. Thus this finite audit and elementary implication exclude a direct homomorphism to any Andrasfai graph. This obstruction is not yet a Lean theorem.

The proposed retraction after deleting14 fails on edge{11,12}, whose images{6,9} are nonadjacent. The rejected map is preserved in e128-retraction-dead-end.json. No alternative retraction has been established.

## Relevant primary results

| Source | Applicable condition | Assessment for this exact domain |
|---|---|---|
| Bedenknecht–Mota–Reiher–Schacht(2019), Theorem 1.2 and Corollary 1.3 | Homomorphism to an Andrasfai graph; the 3-colorable corollary also requires minimum degree>n/3 | The direct homomorphism route is excluded by the finite orientation audit.3-colorability alone does not meet the stated corollary. |
| Bispo–Mendonca–Mota, arXiv 2612.17292v1 (10 Dec 2026), Theorems 1.1–1.2 | Triangle-free graphs, or Vega blow-ups, with minimum degree>n/3 | Not a direct weighted black box: uniform active weights satisfy independence≤2/5 and heavy>1/2 but have minimum neighborhood mass3/13. The paper itself leaves removal of the degree hypothesis open. |
| Bispo–Mendonca–Mota–Parente, LAWCG 2024, p. 42 | Announces sparse halves for graphs homomorphic to a vertex-deleted Vega graph, using class transfers ending in an Andrasfai blow-up | Promising and structurally relevant: exact construction verifies D1=(Upsilon3−{y,r0})−y_g, where Upsilon3−{y,r0} is one of the paper's Vega variants. Full proof and exact hypotheses remain unverified. |

The last identity uses r0=0, r1=1, r2=2, b0=3, b1=4, b2=5, g0=6, g1=7; x_r=8,y_r=11,x_b=12,y_b=9,x_g=10,y_g=13,x=14,y=15. It reproduces all 41 full-Vega edges and exactly the 28 target edges after deletion.

The primary dissertation is César Augusto dos Santos Bispo, *Metades esparsas em grafos livres de triângulos*, USP, 2024. Its metadata and abstract are accessible. Both direct public-PDF attempts returned HTTP 503; the web reader also could not retrieve the PDF. The 2026 paper identifies Chapter 3 as the earlier class-transfer approach. I have not treated the conference announcement as a proved weighted Lean interface. A rational blow-up/continuity argument and the actual deletion proof would still need to be formalized.

## Recommendation

No immediately reusable small Lean proof has been established. Preserve the successful 9/25 and conditional 3/8 gates and continue Compact verification. The exact vertex-deleted-Vega identification is the best literature lead for a later mathematical refactor; further direct fixed-H retraction searches would repeat a disproved route.

## Primary URLs

- https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf
- https://arxiv.org/html/2612.17292v1
- https://www.lawcg.mat.br/lawcg24/LAWCG 2024-annals.pdf#page=42
- https://teses.usp.br/teses/disponiveis/45/45134/tde-21082025-115625/pt-br.html
