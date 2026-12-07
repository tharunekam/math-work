# Three additional original kernel cancellations

Part 14 ([original job 146304888216](https://github.com/tharunekam/math-work/actions/runs/47705347330/job/146304888216)), part 30 ([146304888204](https://github.com/tharunekam/math-work/actions/runs/47705347330/job/146304888204)), and part 51 ([146304888220](https://github.com/tharunekam/math-work/actions/runs/47705347330/job/146304888220)) each downloaded the original accepted base, stopped at the actual kernel compilation, and skipped both certificate uploads. Their cancellation times were 11:48:24, 11:48:52 and 12:06:45 UTC respectively on December 7. This brings the recorded inventory to 22 original cancelled lanes. The prior nineteen retain their original plans and ownership.

| Lane | Original half-open key interval | Nonempty keys | Physical words | Front nodes | Source portions | Oversized single keys |
|---:|---:|---:|---:|---:|---:|---:|
|14|[625,668)|31|83486|4412263|9|3|
|30|[1134,1208)|41|72662|4040052|10|1|
|51|[1850,1863)|9|97645|1929885|3|2|

The 22 source portions contain 253,793 words and 10,382,200 front nodes. Each portion has at most 12,000 words and 600,000 front nodes, except the 6 individually oversized keys, which require the original proof-declaration splitter. The JSON records the complete slice boundaries. The attached standard-library script checks the union, population and node counts against the original immutable snapshot, without compiling any replacement proof.

This is source-only. An interval or source plan is not a kernel receipt. Use the established accepted base artifact 16016791668 and its SHA-256 from the ledger, preserve completed subpages, and reassess actual coverage and the original owner's alternate whole-interval and partial proofs before any subsequent run. No new workflow or dispatch was created.
