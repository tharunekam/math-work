# Direct graph certificate for orders 3 through 21

Run `node replay.mjs` in this directory. The verifier reconstructs all 132,600 nodes, checks 60,254 explicit embeddings and 44,096 individual longest orders, and queries 904,920 candidate edges against forbidden cycle lengths. It does not compute a colored graph canonical form or enumerate rotations. It compares every edge of each supplied embedding and every edge of each simple path against the current graph. The two pivots outside the initial path are included.

The instruction streams separate opcode bytes, backward distances, embedding indices and endpoint indices. A permutation is ranked either directly or by its maximal monotone consecutive intervals. The replay checks both codecs by exact reconstruction. Across all orders the instructions take 252,099 bytes and the literal witnesses take 67,285 bytes. The packaged JSON/base64 files occupy 426,520 bytes in total. This is the measured data footprint. A registered single-file Lean replay must also fit its proof code and the official running time.

The independent registered candidate and earlier full Lean theorem remain separately tracked. These compact data and their standalone arithmetic checker are finite evidence until formally interpreted.
