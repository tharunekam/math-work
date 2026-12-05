# Resuming the 25-tetrahedron search

The first seven fixed minimum-vertex-link cases at the 25-cell cap are complete. `completed-first-seven.json` contains counts, SHA-256 digests and lossless gzip/base64-encoded terminal streams for every case. Together they cover 1,550 terminal presentations, including 1,028 presentations of size 25. Canonicalizing those 1,028 currently gives 147 isomorphism types: 79 have calculated physical unit minors and 68 have nonzero mod-3 kernels. These are partial census counts. Full coverage at size 25 remains open.

The local process relinquished its next case after these seven completed results were archived. The next bounded run handles only the fixed degree-eight rooted triangle link with masks 14,22,26,28,97,161,193,224 on at most twelve total vertices, under a cap of 25 tetrahedra. The sixteen pieces partition the canonical search history at its fourth coface decision beyond the prescribed star; every terminal belongs to exactly one piece. Early terminals, when present in another input, belong only to piece 0. A regression replay compared the union of four pieces to an ordinary complete terminal stream, byte for byte after sorting.

`minimum_star.cpp` still accepts the original single-argument invocation. To reproduce one piece, compile it with a C++20 compiler and run

```sh
printf '%s\n' '8 14 22 26 28 97 161 193 224' | ./minimum_star 25 PIECE 16
```

The workflow `.github/workflows/w112-search25-link08.yml` runs at most two finite jobs concurrently and has no recurring timer. Each job handles at most two pieces, with a 15-minute job limit. Each complete piece immediately writes its exact literal presentation stream, digest, command, compiler version and exit-zero verification under `search25/receipts/link08-piece-NN/`. The verifier rebuilds the binary boundary rank, ridge degrees and apex link of every emitted presentation. Retrying a job skips every piece with an existing receipt. Both start and publication check the live, exact W112 generation-two owner in the canonical registry. Publication uses a fresh, non-forced fast-forward on the worker branch; losing a branch race preserves all prior receipts.

In particular, a complete claim for this one fixed link requires all sixteen distinct receipt directories and their verified total. The other minimum-link cases and the primitive census at unrestricted size are independent outstanding work. Kernel candidates at size 25 also require correct treatment of any smaller closed subfamilies that a first-closure search stops on.
