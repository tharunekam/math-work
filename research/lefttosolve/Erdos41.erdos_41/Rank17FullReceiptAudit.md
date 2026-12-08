# Rank 17 inclusive seven-tenths: completed native coverage audit (Dec 8 UTC)

The four successor jobs of [47744252024](https://github.com/tharunekam/math-work/actions/runs/47744252024) completed successfully. Their receipts share the same epoch, pool fingerprint, generated C++ fingerprint, binary fingerprint and source commit. Their contiguous ranges are [0,10869), [10869,21739), [21739,32608), [32608,43478); each next_seed equals the endpoint, complete=true, and row=null. Node counts are 23816181475, 23719798552, 23825089113, and 23584972570, totaling 94946041710. These are cumulative complementary-shard visits, not a count of all delegated visits. The final tally job 147206051930 is still queued; the aggregate tally file returned 404 on the Dec 8 recheck. The conclusion here is separate native receipt reconciliation, not an official tally or a Lean kernel verdict.

## Independent reconciliation

The checker audit_rank17_completed_receipts.js at cc9fdae4d171e4a0af098152ad3824ac3fa31976 was fetched by immutable commit and executed against its ten pinned receipt blobs, with in-memory filesystem/hash adapters. It returned the results below. An independent Python combination-with-replacement enumeration also reproduced the exact five-root pool SHA256.

The full triple-sum enumeration through rank five produced layer sizes 1, 5, 63, 1429, 43513. Exactly 34 start with (0,3,8,26); exactly one is (0,3,18,26,43). The remaining 43478 roots, permuted with stride 7919, have SHA256 0617225326e67d78c909989479a95ad84fc3fd1f5547ed374303d04706637907, agreeing with all four completed shard receipts. The delegated receipt audit matched 1181 legal sixths (45099 strict seventh-entry counts) in the four-prefix branch; 48 inherited sixths and 35 inherited sevenths in its fifth-43 branch; and 2355 strict seventh roots in the second delegated five-prefix branch, with all 18 inherited seventh receipts checked against their original initial and final prices. The delegated initial strict price 73/96 exceeds 7/10. A terminal row with price <=7/10 would have been strictly below each such search cutoff. The inherited execution logs themselves are not a formal proof of exhaustive traversal; this check audits coverage metadata and low-rank root completeness, not the entire deep DFS.

The sentinel 700001/1000000 has the same integral cubic caps as inclusive 7/10 at every positive rank through 17: floor((700001*i^3-1)/1000000)=floor(7*i^3/10). The smallest attainable rank-grid price strictly above 7/10 is 1538/2197, at i=13. The native result therefore excludes d17 <= 7/10, subject to correctness of the recorded exhaustive searches, and gives d17 >= 1538/2197. It is not the exact optimum and it does not prove unboundedness of d_n.

## Source audit

An increasing B3 prefix can be extended by x iff no x+old_pair or 2x+old_site is an old triple sum. Three x's cannot equal an old triple or a lower-x new triple; two new sums with the same number of x's reduce to an old shorter-sum equality. A two-x versus one-x collision would imply x+a=b+c, which after padding by any old site yields an already excluded one-x versus old triple equality. This establishes completeness of the two old-triple rejection classes in the pinned source (independently of performance of the bitset implementation). Search caps are computed with exact integer arithmetic. The bitset has sufficient limbs for all triples at the generated maximum value 3500. No deep traversal repeated.

## Immutable inputs

- source commit 2fff58c4effeef24e55f3da8d79b60d717aa66a2
- generated C++ SHA256 9bbea1fea3005118355597abb4ed30035b8055a4f8f3556ec63df44dadcac001
- executable SHA256 995212ca85590473109553421c9a4ebbb04ab21968e1a1995334ff2b5f6baf60
- checker blob 96230740fa8d4e75144ed1de40262256414d0de8
- receipt Git blobs (all as read at checker commit):
  - depth17-four-prefix-03826.json 58157e169430df5f7386daf9965837296e446873
  - depth17-optimal16-five-prefix.json 3026b3556dbc198ea8df148cc04a5387c756c417
  - depth17-five-prefix-0382643.json 6c89eeffbdba41a97e168872c3b8b8ca139c62c8
  - depth17-six-prefix-0382643107.json 81fa4168da6bd8751900319eaeb19da46107c98d
  - depth17-seven-prefix-neighbors.json 8f3647cf81bd27be81be232d7e1f46ff32f6c740
  - depth17-refined-seven-prefixes.json 9ceb495f1cc5f9eb10cded44e9614f1d5c5025ea
  - rank17-global-seven-tenths-shard-0.json 3219c77e79f17a7f21f26dd4d0441914875d2f27
  - rank17-global-seven-tenths-shard-1.json 1e33da5e77979928a4ae435e04a528c46479a267
  - rank17-global-seven-tenths-shard-2.json 7af13783878090ade5a7edfafb5a9dee6f7dc2a9
  - rank17-global-seven-tenths-shard-3.json 84e77e99c7fea5cf53f281cca1b87ad4d5e93783

The exact unrestricted root is still open. No full proof, disproof or upstream filing. Pending original-signature Schur and rounded-graft kernel jobs returned no allocated jobs. Do not restart the completed rank17 complementary shards or delegated searches.
