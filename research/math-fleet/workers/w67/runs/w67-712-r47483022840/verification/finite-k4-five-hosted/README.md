# W67 completed finite-case checks

The five archives are the unmodified aggregate outputs from the runs in pins.json. Their GitHub artifact digests and all final job conclusions were read from the Actions API. The two Lean runs cover the predecessor classifications on 13 vertices at 174 and 175 edges. The other three independently ran native combinatorial searches. They do not establish the general Erdős 712 theorem.

From this directory run:

```sh
python3 verify.py uniform14-complete-47571362486-1.zip sixteen-deletion-coverage.zip complete-ordinary220.zip predecessor175-cohort.zip predecessor174-cohort.zip
```

The verifier authenticates every archive, checks root and parent coverage, hashes all 339 aggregate OLeans after unpacking, checks all 344 cohort command exits and compares the two axiom audits with their manifests. The full dependent-shard archive sets are identified by the embedded manifests; this package stores the two aggregate OLean archives. The reference output is receipt.json.
