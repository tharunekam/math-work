# Independent native replay of bounded residue intervals and uniform 626 band

Independent support evidence; the root worker's exclusive branch is untouched. This is computational and mathematical audit work, not a Lean acceptance, public filing, or novelty claim.

## Exact sources

* [Local intervals proof, executable and data](https://github.com/tharunekam/math-work/tree/3e853cf8afc39112c80ddd535c373c00e86e4f72/research/math-fleet/workers/w842/paired/large-target-sieve/affine-strip): executable blob `3b7f3db0ffd71cfc69042ed494eefd2632aedce7`, data blob `0e7519a300c51c5be133ff232785eb700438afc4`, expected JSON blob `2004cd22ccbdd46a105c6ed30effa41c79fa8865`. Reconstructed input CSV has all 252,532 bytes, SHA256 `83ce2f931fe82d8ce1733631bd87537621ab106e0dcea6397924391fbad1acb7`, and the same Git blob as the remote read. Generate in native Node, verify the input digests, then run the unmodified command `node local-intervals.mjs`.
* [Uniform 626 proof and verifier](https://github.com/tharunekam/math-work/tree/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle): `uniform-626.mjs` blob `540431378897ac65b39e70eddd297747c782e2aa`, expected JSON blob `4882ab9b8b2a972e3a7a514db509505421ad37b9`.

Native environment: Node v22.16.0; Python 3.13.5; g++ Debian 14.2.0-19 with GMP. The exact original local-interval entrypoint exited zero in 14.83 s; stdout is byte-identical to the expected JSON blob. Regeneration of the input took 4.88 s. The full 626 band has 3,570 slabs and 11,459,700 canonical residue witnesses, down to m=56,063,259. The 800 band has 4,361 slabs and 17,819,046 witnesses, down to m=83,354,349. Both internal witness-stream digests reproduced. The endpoint composition, prime product and exact residue witness conditions are verified by both original independent implementations.

## Uniform far-range verification

The full original monolithic Node entrypoint reached the process limit and did not produce a completed verdict. Two contiguous shards of its unchanged exported denseUpper function completed, S=58..2077 (2,020 cases). Two higher shards were stopped by the time limit; no completed shard verdict is claimed for them. Separate 203-case sample included S=4095.

The separately implemented C++/GMP audit uses an integer binary search for q, a rolling eight-entry coefficient recurrence, and six independent binomial-mixture coefficient comparisons. It checks every one of the 4,038 finite inequalities, the q margins and positive rational bounds, and reproduces the maximum ceiling of 64,848 millionths at S=58. Compile and run:
```sh
g++ -O3 -fopenmp uniform-626-independent.cpp -lgmpxx -lgmp -o uniform-626-independent
OMP_NUM_THREADS=4 ./uniform-626-independent
python3 -I uniform-tail-check.py
```
Both complete: C++ exit 0 in 9.46 s, Python exact rational tail constants pass. This is independent full finite arithmetic evidence for the 626 proof, not a claim that the full original Node CLI completed. The native arithmetic check does not independently formalize the occupancy construction, previous finite low-m graph families, or the infinite probabilistic argument in Lean.

Source data and stdout copies are referenced by exact Git blobs or stored byte-for-byte; no duplicate Actions run. The owner retains credit and integration control. Mathematical proof prerequisites and source credit remain those in the pinned papers, including Ranđelović and the prior coloring families.
