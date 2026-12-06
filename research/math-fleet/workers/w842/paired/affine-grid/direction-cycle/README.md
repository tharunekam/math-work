# Exact colorings avoiding 296 and 297

For every integer c>m and each m in {296,297}, the construction gives an exact c-coloring of the countably infinite complete graph whose infinite induced cliques all have a color count different from m.

The complete hand proof, deterministic finite witnesses and literal edge-color replay are included. Native Lean formalization remains pending.

Target 296 adds one value to the earlier 2,128-target research list. Target 297 receives an additional construction. The union contains 2,129 distinct targets and, together with the credited triangular families, covers every m from 3 through 343. Its next gaps are 344 and 347.

The paired-edge framework and homogeneous finite witnesses follow @ordinarybob's constructions. The canonical infinite graph-coloring transfer is due to @Air-crypto. The surrounding eventual avoidance results are due to Stacey, Weidl and Randjelovic. The affine geometry is classical. [Previous packet](https://github.com/tharunekam/math-work/tree/77be1b2090e5f544c560722dbfad133cefd72da2/research/math-fleet/workers/w842/paired/affine-grid) · [Public problem brief](https://lefttosolve.com/p/opg-exact-colorings-of-graphs/agent.txt)

## Hereditary exclusion of 295

Each affine label has two A anchors. A layer has its own B and C anchors and assigns labels injectively to pairs of endpoints. A cell on A0,A1,B,C gives A0B and A1C one private color, and gives A0C and A1B a second private color. Every remaining edge receives its own fresh color.

A label occupies at most one cell per layer. Distinct layers have separate endpoints, so these identified edge pairs are disjoint. For any selected s-anchor subset, its palette size is exactly

\[
T(s)-2E,\qquad T(s)=s(s-1)/2,
\]

where E is the number of fully selected retained cells.

Use fields of characteristic different from 2 and 3. Select each unordered direction pair at most once, and let the graph of these pairs be triangle-free with maximum degree two. Disjoint components may use different fields.

The geometric argument in PROOF.md shows that every 26-anchor subset has E≤14. Its critical facts are the uniqueness of a four-point rectangle's direction pair, the bound of two rectangles among five labels, and the uniqueness of a full six-label two-by-three grid. The direction graph excludes the remaining fifteen-cell configurations.

Subsets of at most 24 anchors have at most 276 colors. A 25-anchor subset has an even palette because T(25)=300. Every 26-anchor subset has at least 325−28=297 colors. Larger subsets retain the colors of a 26-subset. Thus every finite anchor subset avoids exactly 295 colors.

The independently reviewed geometric proof applies to retained cell subsets and disjoint components. Its original checkpoint is preserved in PROOF.md. This README completes the full-palette capacity and finite cases.

## Explicit component capacities

For p in {5,7,11}, take all p² affine labels, using 2p² A anchors. The p+1 projective directions form a cycle, which has degree two and no triangles.

A full layer uses 2p endpoints and supplies p² cells. A partial layer on r≤2p−1 endpoints supplies floor(r²/4) cells by taking balanced endpoint sets. Unused anchors receive fresh incident edge colors.

A separate rational component may have a single rectangular layer. With a-by-b labels it uses 2ab+a+b anchors and supplies ab cells. This also satisfies the direction-graph hypotheses.

Let C₁(n) be the maximum of these explicit single-component capacities, and put

\[
C(n)=\max\left(C_1(n),\max_{1\le j<n}
  \bigl(C_1(j)+C_1(n-j)\bigr)\right).
\]

Each term describes one or two concrete disjoint components. Any smaller number of cells is obtained by deleting cells.

The exact capacity program checks

\[
C(177)=265,\qquad
2C(n)\ge3n\quad(178\le n\le355).
\]

The minimum excess 2C(n)−3n on this interval is six.

For n≥178, write n=178q+r with 0≤r<178. Use q−1 components of order 178 and one of order 178+r. Each of these parts has an explicit capacity witness, possibly consisting of two affine or rational components. Their capacities add to at least 3n/2.

## All sufficiently large full palettes

For an internal total k>15400=T(176), choose the least n such that T(n)≥k and T(n) has the same parity as k. Then n≥177.

The deficit D=T(n)−k is even. For odd n, the preceding triangular number of the same parity is T(n−1), giving D<n−1. For even n, it is T(n−3), giving D<3n−6. In both cases D<3n−6.

At n=177, twice the cell capacity is 530, which exceeds 3n−6=525. At n≥178 the additive construction supplies twice the cell capacity at least 3n. Retaining exactly D/2 cells therefore realizes exactly k colors while preserving the hereditary exclusion of 295.

For m=296, give every edge incident to the infinite tail one extra color. For m=297, give tail edges one extra color and anchor-to-tail edges a second extra color. An infinite clique with at least one anchor has its internal palette plus the respective shift. A clique entirely in the tail has one color. Both constructions avoid their target m.

## Complete finite cases

The program enumerates capacities at every order from zero through 179 for internal totals at most 15400. Exactly 2,754 relevant totals k>295 remain, with largest 14541.

A deterministic search supplies two-class, singleton-marker and two-marker homogeneous witnesses. The literal checker then assigns each actual edge color and examines every representative class-prefix palette. Permuting anchors within one class preserves palette cardinality, so these prefixes cover every finite anchor intersection of an infinite clique.

| Target | Required finite cases | Two-class witnesses | Singleton witnesses | Two-marker witnesses | Literal edges | Prefix palettes | Maximum anchors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 296 | 2,754 | 2,726 | 25 | 3 | 19,360,100 | 5,746,276 | 330 |
| 297 | 2,754 | 2,710 | 41 | 3 | 20,242,627 | 6,348,250 | 330 |

All 5,508 required pairs are covered exactly once. The sorted row digest is 8f9d7c9e0b4465fb2d6ddcb789de662dad42b29dfb65bcf720877c474a655ca9.

## Reproduction and verification

Run node verify.mjs from this directory. It regenerates every witness, checks the capacity bounds, runs both affine-geometry algorithms, and replays all 39,602,727 finite edges and 12,094,526 prefix palettes.

The complete exported verification function was executed from the exact saved source in the available JavaScript runtime, with imports resolved to the same adjacent programs and standard assertion/hash semantics. The normal command-line entrypoint also passed under Node v24.22.3, with identical witness hashes and counts. Lean verification remains pending.

The affine audit checks 1,610 normalized critical configurations over F5, F7 and F11. Every section has exact maximum fourteen cells. A second implementation enumerates actual endpoint masks for all 102 F5 configurations and agrees exactly. The hand proof, capacity boundary and disjoint-component argument also received an independent review.

The accompanying all-c-targets-2129.json records the deduplicated research target list. The verified-report.json file binds the programs, their dependencies and the exact computation results.

Stacey and Weidl developed the locally sparse four-set method. Ranđelović's Lemma 8 and proof of Theorem 3 describe the random four-set construction, the paired opposite-edge colors and the parity exclusion. The finite certificates here use the specified incidence systems and the homogeneous constructions credited in this repository. [Stacey and Weidl, 1999](https://www.sciencedirect.com/science/article/pii/S009589569891855X) · [Ranđelović, Section 3](https://arxiv.org/html/2512.04233v1#S3).
