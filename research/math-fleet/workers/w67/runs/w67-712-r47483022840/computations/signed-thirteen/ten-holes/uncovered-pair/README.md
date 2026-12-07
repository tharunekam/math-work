# Pair coverage on ten vertices and the last thirteen-vertex ten-hole profile

An ordinary family is a 3-uniform hypergraph in which every four vertices span at most three edges. A pair is uncovered if no ordinary edge contains both of its vertices.

**Proposition.** Every ordinary family on ten vertices with at least 73 edges covers every pair. No orientation assumption enters this assertion.

## Unrestricted ordinary proof

Let M(n) be the maximum ordinary edge count, and let Z(n) be its maximum with a distinguished uncovered pair. The elementary deletion count gives (n−3)M(n) ≤ n M(n−1). The maxima needed for n=4 through 9 are 3,7,14,23,36,54. The only rounding value needing exclusion in these upper estimates is 24 on seven vertices. A maximum deletion there must have fourteen edges, and the exact enumeration below also includes the empty E24 layer.

Deleting outside the marked pair preserves it. The two endpoint deletions have at most M(n−1) edges. Hence (n−3)Z(n) ≤ (n−2)Z(n−1)+2M(n−1). Starting with Z(4)≤2, this yields Z(5)≤6, Z(6)≤12, Z(7)≤22. At E7=22 both distinguished endpoint deletions must be E14, since 4·22=5·12+2·14. Restoring one endpoint to the unique ordinary E14 six-set means its entire link avoids its old mate. All six mate choices and all 270 possible links of the required size fail. Thus Z(7)≤21 and the next deletion bounds give Z(8)≤34, Z(9)≤51, Z(10)≤73.

At E8=34 some deletion is at least E22 since 8·21<5·34; only a distinguished endpoint can achieve this. The 86 ordinary E22 and four E23 seven-sets generate 630 marked flags, 312,130 candidate link sets, four valid labelled lifts, and three distinct E34 graphs. The unrestricted catalogue at E34 also has exactly those three uncovered types among all 14,301 types, reconstructed from 67,403 valid labelled lifts.

At E9=51 at least one nonendpoint deletion must have 34 edges since 7·33+2·36<6·51. At E10=73 at least one nonendpoint deletion must have 51 edges since 8·50+2·54<7·73. At each step restore a new vertex while keeping the pair uncovered. A new link contains no triangle indexed by an old ordinary triple, and the pair of old distinguished vertices cannot be in that link. The fixed-size link search enforces precisely these two conditions.

The primary search partitions on the first omission in an unhit triangle. At n=9 it finds 7 labelled lifts, giving three E51 types in 1,357 nodes. At n=10 it finds no lift in 3,288 nodes. The independent search fixes a total ordering of all pair variables and branches on a single possible link edge, adding it only when no old-triple triangle closes. It takes 101,366 and 474,556 nodes and agrees label-for-label in the counts and exactly on the three intermediate isomorphism types. This excludes E73, and the deletion bound excludes every larger size.

`node coverage.js --full` reconstructs every unmarked input from the single isomorphism type on four vertices with three ordinary edges. Its intermediate unmarked census always restores a minimum-degree vertex. The endpoint and nonendpoint marked searches impose no minimum-degree condition. Triples in the JSON receipt are increasing integer *bit masks*, each with three set bits. The tagged graphs in each positive marked layer are stored with complete ordinary edges, and every uncovered pair of each stored representative is reconsidered before the next lift. Canonicalization refines vertex colors by incident triple and pair degrees, individualizes unresolved colors, and omits branches only for interchangeable vertices (a certified transposition automorphism). The independent link algorithms use the same ordinary canonicalization only for their positive outputs. The empty terminal has no reliance on isomorphism rejection among terminal graphs.

## Application to the surviving H10 profile

The following is a marked terminal **after** the previously established thirteen-vertex profile reductions. The base data are five regular light vertices of hole degree 2, six regular heavy vertices of hole degree 3, and two exceptional vertices A,B of hole degree 1. The exceptional vertices share their sole hole, the signed codegree of AB is −1, and hence its ordinary codegree is zero. There is no hole containing two regular lights. The exceptional hole contains precisely one regular light, leaving regular light/heavy pairs on other holes. Choose such a hole with light i and heavy j. Its third vertex k is another heavy: it cannot be light by the light-pair exclusion, and neither exceptional vertex can occur away from the exceptional hole. A light and heavy in this configuration share only their one selected hole, as given by the attained T10/T11 degree reductions in the H10 profile. Deleting i,j yields E99/H6 with signed score 93. For any remaining vertex v its signed degree is 25−s(v)+w(ijv), where w is +1 on an ordinary triple, 0 on a fork, and −1 on a hole. Since k is regular and ijk is the hole, its signed degree here is 24 and the ten-point restriction obtained on deleting k has signed score 69.

Each of i,j,k is incident to 2,3,3 of the original ten holes and all three share the selected hole. At most 1+(2−1)+(3−1)+(3−1)=6 distinct holes disappear across these three deletions. Thus at least four remain, so at least 73 ordinary edges remain. Both A,B remain, and their ordinary codegree stays zero by restriction. The unrestricted coverage proposition supplies the contradiction.

The Lean source supplies typed statements for the three-incidence union bound, the restriction of an uncovered pair, the contradiction from universal pair coverage, and the integral deletion chain. It treats the finite E22/E73 negatives and coverage theorem as premises where they are used; the exhaustive search above is supplied as reproducible JavaScript.

## Independent directed-roster cross-check

`node minimum.js` validates four raw incidence-word blob identities, verifies every ordinary tetrahedron condition, and counts the minimum ordinary pair codegree on each canonical representative. On ten vertices each bit word lists triples in lexicographic order of their sorted vertex triples. The complete marginal counts by minimum codegree are:

| Cohort | Number | Minimum 1 | Minimum 2 | Minimum 3 |
| --- | ---: | ---: | ---: | ---: |
| E72/H≤3 | 1,454 | 232 | 695 | 527 |
| E73/H≤4 | 1,137 | 0 | 607 | 530 |
| E74/H≤4 | 186 | 0 | 50 | 136 |
| E75 unrestricted | 20 | 0 | 0 | 20 |

The E72/H≤3 input is the decompressed member `checkpoints/10-72-h3.txt.gz` of the E132/H7 ordinary reconstruction (tree `dde17c7cd763c192d97118730c13bcab88fa74ce`, gzip `c8c2f29af3e9104388d24b1cf1158f35def4653d`). The exact E73/H4 cohort is the threshold-filtered subset of the 10,953 E73/H≤5 ordinary words (`736a801c4f3f8fb93dc4547461c1a479d54a1675`, the same reconstruction's `checkpoints/10-73-h5.txt.gz`). The high-pair finite replay tree `697dcf30cc12321b235522d5fb8804e5f31123c4` records the exact E73/H4 and E74/H4 cohorts, the E73 restoration replay `63ddbe17d62de77eed12a4cb9caa57ade2949f64` also rechecks its full list of 14,264 E73/H4 directions. The E75 unrestricted input follows directly from the ordinary-from-four reconstruction in tree `47e1147f42392a1e5e1cbb9e5e9c9a50bcd3d7bc`, with a second filter in `8de6eeac58d3cdf3eeae31eca0aedd8bae57ae45`.

In the H10 application F10=69 and H10≥4. The unconditional E10≤75 and E74/H5 exclusion leave the E73/H4 and E75/H6 cases. Both independent directed rosters already exclude a zero-codegree pair. The unrestricted ordinary proof also covers E74 without an orientation or hole bound.

This proof concerns the finite marked template reduction for W67 #712. It does not certify the full upstream statement about ordinary Turán density.
