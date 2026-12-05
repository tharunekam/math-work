# Erdős 107 H4 publication

All three reductions and eight leaf proofs passed the canonical checker. Their source signatures form the complete finite H4 case at worker commit `972e28278d2d3ea4901aebf883cb00fbfd44b9dc`. The proof of the original Erdős 107 conjecture remains open.

The first delivery contains one reduction. The preserved Git pack restores the one-file commit `c59cbe1b5170a2d4cfdbdebbcd2b5991d538916b` on base `ecd11c4acf562aceeae4a14a0a8af77ff66e0ecb`. In an upstream clone containing the base, run `git index-pack --stdin --fix-thin < phase1.pack` and inspect the diff between these two commits. The original stock receipts are in the worker's checker directory. The clean check independently restores that same branch, compares the complete Git diff, verifies the SHA-256 and runs the unchanged upstream checker. [Clean checker run](https://github.com/tharunekam/math-work/actions/runs/47509561165)

The intake uses the accepted raw clean verdict and the source on the immutable worker commit. `dependent-batch.json` records the next ten files and their upstream prerequisite. The two child reductions can travel with their eight proofs under the upstream batch rules after the exact top reduction lands. The batch title and text accompany this packet for a CLI publisher.
