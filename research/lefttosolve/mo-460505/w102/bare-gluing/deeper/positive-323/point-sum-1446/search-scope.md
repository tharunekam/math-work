# Third points of the pair {0, 1446} in bare specimen 323

Use ternary coordinates on the translation group of size 2,187. For a line with points 0, d and z, write t = d + z. Translation preserves this sum because the characteristic is three. Thus a choice of t and a fixed d determine z = t − d and assign that same sum to every signed difference between 0, d and z. A repeated point or an incompatible prescribed difference excludes the choice immediately. The two repeated-point sums are d and −d. The other 2,185 sums exhaust the distinct third points of this pair.

The geometric certificate at `d42e31c1fb3e546d58d097bb1735dc4cd51351e9` excludes the short choice t = 0 on direction d = 1446. Its two initially generated fragments have six and seven points. An additional seven-point fragment makes their conditional joint hull reach 28, forcing their common three points to be collinear. With that forced sum, the triangle on 0, 16 and 28 generates 28 actual points.

## Evidence and ownership

Each `sums-LLLL-HHHH.json` records the half-open interval [LLLL, HHHH), its original signed order and every canonical outcome. A nonzero sum passing the canonical checker has a second, physically independent assessment in the matching `conditional/geometry-LLLL-HHHH.json`. A positive conditional contradiction contains an explicit, replayed certificate. A bounded search with no such proof remains unresolved.

| Sum labels | Owner | Checkpoint |
| --- | --- | --- |
| 0–511 | Early canonical and physical search on W102 | Eight intervals of 64 |
| 512–2186 | Hosted run 47515112398 | Nine disjoint stripes, up to four simultaneous working jobs. Each stripe saves the canonical and geometric evidence after every group of at most 64 labels. |

The exact hosted domain is pinned at `b5110f967938d2869a9ea7077e679cb63a931cdc`. The range files and the CAS-protected worker ref let a rerun resume without recomputing completed scientific tasks. The jobs use the source-pinned C++ checker at `b64214ec2bc8459016e98b38bdd3a4be5cb333ce`, the conditional plane geometry at `43632892ae860022331c6357198d9d4972ce89c4`, and the sparse proof bank at `a59a3288ec8931a93ea0fbeabf2e2d16be932da9`.

The first interval produced 12 canonical survivors. Sum 12 gives the third point 1815. A conditional intersection forces a line whose addition makes the triangle on 0, 15 and 64 grow to 28 points. This removes one of the twelve. Eleven sums in that interval remained unresolved by this geometric pass. The complete interval and its physical proofs are at `aab6673ffe47e09e29a87ed51a0e1e4c19bf2b4a`.

This is a third-point restriction on one partially prescribed specimen; `mo-460505` remains open.
