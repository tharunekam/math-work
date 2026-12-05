# No pair-covered six-regular twenty-triple ten-point covering

W67, w67-712-r47483022840, generation 2. Disjoint scheduled five-clique case. Native finite computation, not a kernel proof or a root solution.

Let T(n) denote the least size of a triple family meeting every five-set, with the previously established T(7) >= 5. Suppose a six-regular twenty-triple covering F on ten points covers every pair. The total of the 45 pair codegrees is 60, so at least 30 pairs have codegree exactly one (otherwise their sum exceeds 60). Choose one and name its endpoints 8 and 9. Deleting both leaves exactly 20-6-6+1=9 triples on eight points. Every deletion within this core leaves at least five triples, so its maximum degree is at most four, and its degree sum 27 forces a vertex of degree four. Normalize that vertex to 0 and its four-edge link to one representative of each orbit of four-edge graphs on seven vertices.

The source enumerates all 5985 four-edge graphs and marks their full permutation orbits, finding ten representatives. For each it enumerates every five-triple completion on the other seven vertices with all degrees at most four, checking every five-set. This gives 138 normalized cores; no isomorphism assumption on the remaining triples is made.

The two deleted vertices each have five ordinary link pairs on the eight old points and share one triple {8,9,w}. Each ordinary link must hit all four-sets not already hit by a core triple. Pair coverage requires that every old vertex other than w occurs in each ordinary link, hence each link covers at least seven vertices; also core degree plus one link degree is at most five at every old vertex (the other link or the common triple contributes at least one). Enumerate every five-edge graph on eight vertices satisfying the seven-vertex condition, and filter by these necessary conditions. For each pair of eligible graphs (unordered, since the deleted vertices can exchange), require that every missing old pair is in one of the two links, and that the degree vector of the core and the links has one entry five (which identifies w), all others six. Require both links to cover every old vertex apart from w. Check the reconstructed 20 triples against every five-set, including those containing both new points. All these conditions are necessary and every possible normalized family appears in the loops. No candidate survives.

Source: computations/ten_five_regular_positive.cpp, commit 1dabcd75d10c8de016fa33ac9f152c58ad060083, Git blob 2a42da90ff720a2ca5469d42554a33bfbfba6626. Executed source SHA-256 374c486418c053eadab18e77332e6061baeca0f9553578e3ab043e240398fd3b, stdout SHA-256 746d9360e1237daebcb45a1c0e03524c0484850f8afb0274233d47404bd0b07a. Exact text read back from committed blob. Command: g++ -O3 -std=c++17 /tmp/w67_regular_positive.cpp -o /tmp/w67_regular_positive && /tmp/w67_regular_positive > /tmp/w67_regular_positive.out. Exit 0. Actual stdout:

```
normalized four-edge links 10 labelled 5985
link 3 5 6 9 cores 4
link 3 5 6 24 cores 13
link 3 5 9 17 cores 0
link 3 5 9 18 cores 1
link 3 5 9 48 cores 7
link 3 5 10 12 cores 18
link 3 5 10 20 cores 3
link 3 5 10 48 cores 10
link 3 5 24 40 cores 20
link 3 5 24 96 cores 62
all normalized cores 138
five-edge links with >=7 vertices 41160
eligible links 429 paired 252 terminal rows 0
```

Together with the regular uncovered-pair census, and the previously documented nonregular maximum-degree-seven and maximum-degree-eight cases (the latter unique up to relabeling), this closes the native ten-point parent classification for a light high pair of a hypothetical 39-triple twelve-point covering, conditional on the previous finite bounds and native rosters. The only remaining degree profile has nine high (degree ten) and three low (degree nine) points and every high-high pair of codegree >=2. The full Lean transport and terminal registration remain incomplete. The exact limiting density for (4,3), (5,3) and the general root remain unresolved.

The old authoritative generation-1 row expired at 23:16:51.314 UTC. The registry and legacy snapshots were checked against their Git blob hashes; a first planning attempt was abandoned when the registry head moved. The ordinary ref CAS subsequently reacquired the same exact run at generation 2, registry commit 1969d393e7937474deac2f94ea10e5586276e9f9, blob 61e6a760decf35dc97c9dfc4090207ea2d2a0fd5, expiry 2026-12-06T01:16:24Z. Read back both worker mirrors at generation 2; commits fd12fdeab7f92a96b0643fd00118110b31501a90 and 2853623fff406f8598f3e8571605c3ef5fb3219b. Foreground retains all its disjoint checkpoints.
