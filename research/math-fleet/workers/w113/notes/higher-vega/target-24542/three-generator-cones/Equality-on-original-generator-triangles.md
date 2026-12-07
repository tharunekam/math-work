# Sparse halves and exact equality on 3,996,248,946 original generator triangles

Let G be the induced physical graph on Vega16 mask 24542. Let w be any nonzero real, nonnegative combination of at most three extreme rays of any one of its original 94 signed price regions. With S=∑w, the minimum unordered edge mass of a half is at most S²/50. Equality holds precisely when the occupied graph is a complete blow-up of a five-cycle and all five class masses are S/5.

The quantifier includes every point of each triangle, its three sides and its vertices. It includes triples that do not span faces of the original polytope. For 91 complete regions the [whole-region theorem](../zero-fibre/Equality-on-91-original-price-cones.md) proves the stronger statement for all their weightings. For each of the three other regions the table exhausts the three-element subsets. The [two-generator theorem](../two-generator-cones/All-two-generator-cones.md) supplies the original edges, degenerate combinations and repeated generators.

| Original region | Extreme rays | Common list or balanced hull | Additional affine half | Split along an edge | Template map | All triples |
|---|---:|---:|---:|---:|---:|---:|
| 7 | 1,765 | 914,720,262 | 87,691 | 30,377 | 0 | 914,838,330 |
| 85 | 1,618 | 704,494,100 | 111,935 | 52,380 | 1 | 704,658,416 |
| 87 | 2,426 | 2,375,772,924 | 730,141 | 249,130 | 5 | 2,376,752,200 |

## Feasible physical halves

For a primitive ray vᵢ put Sᵢ=∑vᵢ. A stored selection yᵢ satisfies 0≤yᵢ≤2vᵢ, ∑yᵢ=Sᵢ. Thus for w=∑aᵢvᵢ, each choice of these endpoint selections gives a half h=∑aᵢyᵢ/2. With A the original symmetric adjacency matrix, set Qᵢⱼ=4SᵢSⱼ−25yᵢᵀAyⱼ. Then aᵀQa equals four times (S²−50E(h)), with E taken over unordered edges. The independent verifier recomputes the actual physical graph, masses, boxes and entries from integer data.

## Positivity in the open triangle

Write u,v,w for the three diagonal entries and l,m,n for the three mixed entries. First check the three binary inequalities. Each diagonal is nonnegative, and any negative mixed entry g satisfies g²≤de for its corresponding diagonals d,e. If at most one mixed entry is negative these tests suffice to prove copositivity. Otherwise choose a pivot incident to two negative entries l,m. Its diagonal u is positive. After completing one square the remaining binary matrix has entries uv−l², un−lm, uw−m². When its mixed term is negative the remaining comparison reduces to det(Q)≥0 because its determinant is u det(Q).

For strictness in the relative interior the test also excludes a strictly positive vector in the kernel. If a copositive matrix vanishes at a vector a with all entries positive, a small perturbation in either direction of any coordinate stays inside the orthant. The linear term at a must vanish in every such direction, so Qa=0. Conversely Qa=0 gives aᵀQa=0. A nonsingular matrix passes immediately. At rank two a nonzero row of the symmetric adjugate spans the kernel and its signs decide the test. At rank one a strictly positive null vector exists precisely when a nonzero row contains both a positive and a negative entry. The zero matrix has a positive null vector. Nonnegative-entry and one-negative cases with an immediate strictly positive term use the equivalent shortcut.

For each generator, the common list supplies 64 physical half selections. A list column can select different physical halves at different generators. The verifier tests every triple. Where necessary it tries an independent choice at the third vertex or uses the provided exceptional physical selections. A split certificate picks a specified point in the interior of an original edge at a positive rational ratio. It gives separate choices on each subtriangle. The common internal segment is checked separately with its own two-variable strict inequality, or by the balanced-hull theorem when both its endpoints are balanced. The original edges are covered by the two-generator theorem.

The [balanced-corner hull theorem](../Balanced-hull-equality-on-24542.md) classifies mixtures supported on balanced corners, including balanced inserted points of the same signed region. For the indicated template cases, the verifier reads an explicit map on the union of the three physical supports and verifies every source edge in the target. The established [Vega13 theorem](../../../../release/all-weightings/Vega13-equality.md) applies to any graph mapping to that target. The analogous Andrásfai result is proved in the [original deletion and rigidity theorem](../../target-22526/Andrasfai-rigidity-and-eleven-site-deletions.md). Each template theorem gives the same equality criterion on the physical source graph.

## Reproduction

Run `python3 replay.py` in this directory. Node reconstructs the full signed regions and their primitive rays independently of the triangle search. The script authenticates the compressed physical choices and compiles a standalone C++ verifier. It rejects missing or extra triangle records, invalid half assignments, cuts outside the original edges, unproved internal edges and failed signed tests. Original ray masses are at most 1,000, and at most one inserted ray of mass less than 1,000,000 occurs in an individual subtriangle. The determinant and cofactor tests use signed 128-bit integer arithmetic. The machine totals in the table count complete triangles.
