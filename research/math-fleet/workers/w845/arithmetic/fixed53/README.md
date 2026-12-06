# Fixed degree-53 neighborhood of the nine signing rows

The known signing through unshifted degree 131 supplies the first 53 degrees. This search asks whether any continuation in that neighborhood is flat through 132.

The direct recursion generates 14,106 raw degree-66 stems. Of these, 290 share the already closed degree-60 prefix. A 40,000-visit budget per stem closes 13,502 additional stems and leaves 314. Splitting those 314 at degree 73 gives 53,116 candidates. Independent execution reproduced all eight split receipts byte-for-byte after JSON decoding. A 9,000-visit search per candidate closes 49,743 and leaves 3,373. The root audit reconciled all 16 trial receipts and checked the remaining identifiers for disjointness and membership in their input shards.

Use `node investigate53.js finite131.json request.json` in this directory. The three manifests specify the request, the ordered input IDs, and the exact result blobs for each shard. In trial 73, `g` selects `receipts/split73-g.json`, `ids` is that file's `generated` array, and `h` is the two-way shard index. Each `unresolved` entry is a complete restart point. The 3,373 remaining cases have unknown feasibility at this checkpoint.
