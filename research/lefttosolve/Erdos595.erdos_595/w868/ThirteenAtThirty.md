# Thirteen vertices and at most thirty edges

**Finite theorem.** Every simple, K4-free graph G on thirteen vertices with at most thirty edges and minimum degree at least four is four-colourable. The proof uses an elementary independent-set argument and a finite computation against the frozen nine-vertex catalogue. The minimum-degree hypothesis is used on both sides of the independent set.

## An independent set of four

There is a vertex v of degree exactly four, since 2|E| ≤ 60 < 65. Put A = N(v), B = V(G) ∖ (A ∪ {v}); these sets have sizes four and eight. Suppose for contradiction that G has no independent four-set. B has no independent triple, since v could be added. For every b in B, its non-neighbours in B other than b therefore form a clique. K4-freeness bounds their number by three. The complement of G[B] thus has at most twelve edges, so G[B] has at least sixteen.

Write a for the number of edges within A and c for the edges between A and B. Counting v's four incident edges gives a+c ≤ 10. If i,j form a nonedge of A, their common non-neighbours in B form a clique: a nonadjacent pair among them would complete an independent four-set. Thus at least five vertices of B touch i or j, and d_B(i)+d_B(j) ≥ 5. A perfect matching of nonedges in A would give c ≥ 10 and hence a=0, making A itself independent.

Otherwise A contains at least one edge from each of the three perfect matchings of the complete graph on A. Choose one per matching. Any two chosen edges meet, since disjoint edges on four vertices belong to the same matching. Three distinct pairwise intersecting edges form a triangle or a three-edge star. G[A] cannot contain a triangle, since v sees all of A; hence A is exactly the star (any extra edge would complete a triangle). Its three leaf pairs are nonedges. Summing their three inequalities gives twice the total leaf-to-B degree at least fifteen, so c ≥ 8. But a=3 implies c ≤ 7. This contradiction proves the assertion.

## Four independent attachments

Fix an independent four-set I. At least sixteen distinct edges touch I, so the base H = G−I has nine vertices and at most fourteen edges. If H is three-colourable, give I a fresh fourth colour. Otherwise H occurs up to isomorphism in the 14,664-entry frozen table of K4-free non-three-colourable nine-vertex graphs, `cover-nine/cover-nine-packet.tar.gz`, member `tables/cores-9.json` (possibly under an enclosing directory). This uses the catalogue coverage verified by the separate `replay_nine_cover.py` extension-table computation. It does not assume any of its positive-cost or 28-edge conclusions. Through order seven the catalogue has also been replayed in stock Lean 4.33.1; a pinned kernel proof through order nine is not part of this certificate.

Writing e = |E(H)|, the numbers of base classes at e = 10,11,12,13,14 are respectively 1,4,20,84,304, totaling 413; there are none below ten. For each representative enumerate the proper four-colour partitions by introducing colours in first-occurrence order. This removes precisely the freedom to permute the colour names. Each of the four vertices in I has a neighbourhood N in H satisfying:

1. N is triangle-free, since its vertex would complete any triangle to K4.
2. Its size is at least four, contains every isolated base vertex, and is at most 18−e after reserving four edges for each of the other three outsiders.
3. Over the four choices, total size is at most 30−e, and each i in H must be selected at least 4−deg_H(i) times.

A partition extends if and only if every N misses a colour: the four outsiders are independent, so their colours can then be chosen separately. Call a partition blocked by N when N meets all four colours. A counterexample would give four neighbourhoods jointly blocking all partitions.

Start with every partition open. At each step select an open partition having the fewest affordable blocking neighbourhoods, and branch on each. A neighbourhood is affordable when it leaves four edges for each remaining slot. The branch is discarded if any base vertex's current degree plus the number of slots left is below four. This test is essential: checking only the total budget and triangle-freeness can give spurious covers. The algorithm allows repeated neighbourhoods. Any obstructing choice can be reordered to select a blocker of the pivot next. If no partitions remain open, the branch is counted even if it uses fewer than four neighbourhoods, so this relaxation cannot cause a false zero.

Across all 413 representatives, 726,501 recursive calls found **zero** covering branches. Thus every allowed graph has a base partition that extends over I. This finishes the finite theorem.

## Reproduction and scope

Extract the frozen member, then run

```sh
node thirteen_sparse_30.cjs /path/to/tables/cores-9.json > replay.json
cmp replay.json thirteen-sparse-30-receipt.json
```

The program uses only Node standard libraries and rejects input whose raw SHA-256 differs from `a094c28ddb94931121ca6c6d98e81a22c6e84c12eb29817b1b447dbdc4cba3a9`. The exact search and report functions were executed in V8 against those bytes. The committed report (SHA-256 `261480c035358245c6c230cbea103c9b25e346c127d7507188ffd6c5ac276ed0`) includes the word, edge count, number of partitions, number of possible neighbourhoods, recursive calls, and covers for every base. This is an external exhaustive result, not an end-to-end Lean theorem. It rules out the 13-vertex 30-edge critical host in the minimum-face analysis; it does not solve infinite Erdős 595.
